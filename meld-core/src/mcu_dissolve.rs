//! MCU-dissolve fixups for the `--memory shared` path (#334, SR-49).
//!
//! `meld fuse --memory shared` flattens a wac-composed multi-provider
//! Component-Model node into one shared-memory core module. Two artifacts
//! survive that flattening and block the downstream
//! `synth --native-pointer-abi --shadow-stack-size` MCU dissolve. gale
//! hand-patches both via WAT surgery today; this pass emits them fused so
//! the dissolve proceeds without manual intervention.
//!
//! ## Part 1 — coalesce the per-provider `__stack_pointer` globals
//!
//! `--memory shared` merges the N linear memories into one but leaves one
//! mutable-`i32` `__stack_pointer` global PER fused provider, all descending
//! from the same shared shadow-stack top (`sp_init`). A shared memory has ONE
//! shadow stack; keeping N of them is UNSOUND (two providers on a
//! cross-component call clobber each other's frames) and blocks synth's
//! shadow-stack rebasing ("could not uniquely identify the shadow-stack
//! global", synth#707). We keep one survivor and remap every reference to the
//! coalesced duplicates onto it, then drop the extras from the global section.
//!
//! ## Part 2 — DCE the dead lowered-import shim trampoline
//!
//! The pre-meld wac composite carries a lowered-import shim: an `$imports`
//! table plus a `call_indirect` trampoline populated at instantiation. After
//! meld flattens cross-component calls to DIRECT calls, a vestigial
//! trampoline survives — unreachable, mis-typed, kept alive only by its
//! numeric-named export. synth's closed-world check (synth#642/#676) declines
//! it. Dropping the keep-alive export makes the function DCE-eligible, which
//! is the minimal correct fix (#334); synth then DCEs the body.
//!
//! ## Part 3 — devirtualize a LIVE trampoline to a residual import (#729)
//!
//! When the lowered import is not wired to another component (the host
//! provides it, e.g. `gust:hal/log` `write-bytes`), the trampoline stays live:
//! the guest calls it, and it `call_indirect`s through a constant slot of the
//! shim table to the import. When that slot provably always holds the same
//! function, every direct call to the trampoline is retargeted to that
//! function, and the trampoline becomes dead (Part 2 then drops its export).
//! See [`devirtualize_import_trampolines`] for the conditions.
//!
//! All fixups are `--memory shared`-only. The non-shared / multi-memory
//! paths never call into this module, so their output is byte-for-byte
//! unchanged.

use std::collections::{HashMap, HashSet};

use wasm_encoder::{ConstExpr, ExportKind as EncoderExportKind, Function, ValType};
use wasmparser::{BinaryReader, CodeSectionReader, Operator};

use crate::merger::{MergedModule, SyntheticKind};
use crate::parser::{ExportKind as ParserExportKind, ImportKind, ParsedComponent};
use crate::rewriter::{IndexMaps, rewrite_function_body};
use crate::segments::{ElementSegmentMode, ParsedConstExpr, ReindexedElementItems};
use crate::{Error, Result};

/// Outcome of an MCU-dissolve pass, for logging and test assertions.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DissolveStats {
    /// Number of duplicate `__stack_pointer`-class globals coalesced away
    /// (i.e. dropped from the global section; the survivor is not counted).
    pub stack_pointers_coalesced: usize,
    /// Number of dead lowered-import trampoline keep-alive exports dropped.
    pub trampoline_exports_dropped: usize,
    /// Number of live import trampolines whose callers now call the target
    /// directly (#729).
    pub trampolines_devirtualized: usize,
}

/// Apply both MCU-dissolve fixups in place. Caller gates this on
/// `MemoryStrategy::SharedMemory`.
pub fn dissolve_fixups(
    merged: &mut MergedModule,
    components: &[ParsedComponent],
) -> Result<DissolveStats> {
    let stack_pointers_coalesced = coalesce_stack_pointers(merged, components)?;
    let mut trampoline_exports_dropped = drop_dead_import_trampolines(merged)?;
    let trampolines_devirtualized = devirtualize_import_trampolines(merged)?;
    if trampolines_devirtualized > 0 {
        trampoline_exports_dropped += drop_dead_import_trampolines(merged)?;
    }
    let stats = DissolveStats {
        stack_pointers_coalesced,
        trampoline_exports_dropped,
        trampolines_devirtualized,
    };
    if stats != DissolveStats::default() {
        log::info!(
            "#334 MCU-dissolve: coalesced {} duplicate __stack_pointer global(s), \
             dropped {} dead lowered-import trampoline export(s), \
             devirtualized {} live import trampoline(s)",
            stats.stack_pointers_coalesced,
            stats.trampoline_exports_dropped,
            stats.trampolines_devirtualized,
        );
    }
    Ok(stats)
}

// ---------------------------------------------------------------------------
// Part 1 — __stack_pointer coalescing
// ---------------------------------------------------------------------------

/// A `__stack_pointer`-class defined global, resolved into the fused module's
/// absolute global-index space.
struct SpCandidate {
    /// Absolute global index in the fused module.
    merged_idx: u32,
    /// The `i32.const` shadow-stack top the global initialises to.
    init: i32,
    /// Whether the `name` section's global-name subsection named this global
    /// exactly `__stack_pointer` (the authoritative signal).
    named: bool,
}

/// Coalesce the per-provider `__stack_pointer` globals into one survivor.
/// Returns the number of duplicates dropped.
fn coalesce_stack_pointers(
    merged: &mut MergedModule,
    components: &[ParsedComponent],
) -> Result<usize> {
    let import_base = merged.import_counts.global;
    // SR-66 / #380: under `--share-stack` the merger sized ONE shared stack
    // region and recorded its top here. When set, we coalesce EVERY
    // `__stack_pointer` onto one survivor (regardless of init) and rewrite the
    // survivor's init to this top. When `None`, the conservative equal-init
    // grouping below is unchanged (#334 behaviour).
    let share_top = merged.shared_stack_top;

    // Gather candidates from the ORIGINAL parsed globals — the merged
    // `ConstExpr` init is opaque, but the source `init_expr_bytes` is
    // readable and the `global_index_map` translates its index into the
    // fused space. `__stack_pointer` is always a DEFINED (not imported)
    // global, and cross-module SP sharing via a global import is already
    // unified by the merger, so iterating defined globals visits each
    // genuinely-separate SP exactly once.
    let mut candidates: Vec<SpCandidate> = Vec::new();
    let mut seen: HashSet<u32> = HashSet::new();
    // Count rebased modules carrying a memory — the plan (`share_stack_entry`)
    // hard-failed unless EACH has an SP, so under `--share-stack` the coalescer
    // must find one per such module; fewer means a plan/dissolve signal drift
    // that would leave ≥2 SPs over the single shared region (unsound).
    let mut memory_module_count: usize = 0;
    for (comp_idx, comp) in components.iter().enumerate() {
        for (mod_idx, module) in comp.core_modules.iter().enumerate() {
            let has_memory = !module.memories.is_empty()
                || module
                    .imports
                    .iter()
                    .any(|i| matches!(i.kind, ImportKind::Memory(_)));
            if has_memory {
                memory_module_count += 1;
            }
            let import_global_count = module
                .imports
                .iter()
                .filter(|i| matches!(i.kind, ImportKind::Global(_)))
                .count() as u32;
            let names = parse_global_names(module);
            for (old_idx, g) in module.globals.iter().enumerate() {
                // Only mutable i32 globals with a single `i32.const` initialiser
                // can be a shadow-stack pointer.
                if !g.mutable || g.content_type != ValType::I32 {
                    continue;
                }
                let Some(init) = read_i32_const(&g.init_expr_bytes) else {
                    continue;
                };
                let abs_old = import_global_count + old_idx as u32;
                let Some(&merged_idx) = merged.global_index_map.get(&(comp_idx, mod_idx, abs_old))
                else {
                    continue;
                };
                // Guard: only consider globals that still live in the fused
                // global section (a defined slot), and dedup by fused index.
                if merged_idx < import_base || !seen.insert(merged_idx) {
                    continue;
                }
                // Authoritative signal: the `name` section OR the export table
                // named this global `__stack_pointer`. The export-table branch
                // MUST match `merger::memory::module_stack_pointer_marker` (which
                // the plan gate uses) — otherwise the plan could accept an
                // export-named SP the coalescer misses, leaving two SPs over the
                // shared region.
                let named = names
                    .get(&abs_old)
                    .map(|n| n == "__stack_pointer")
                    .unwrap_or(false)
                    || module.exports.iter().any(|e| {
                        matches!(e.kind, ParserExportKind::Global)
                            && e.index == abs_old
                            && e.name == "__stack_pointer"
                    });
                candidates.push(SpCandidate {
                    merged_idx,
                    init,
                    named,
                });
            }
        }
    }

    // Decide which sets to coalesce. Correctness over cleanup: only fuse
    // globals we are confident share one shadow stack.
    let groups = choose_coalesce_groups(&candidates, share_top.is_some());
    if groups.is_empty() {
        // Under `--share-stack` with ≥2 memory providers the plan guaranteed an
        // SP per provider, so finding no coalescible group is a drift — refuse
        // rather than silently leave the providers on the stacks the plan
        // already collapsed into one region.
        // #446: with only one stack-carrying provider there is nothing to
        // coalesce WITH, and that is not drift — it is a set where one module
        // owns the stack and the rest are stackless forwarders, which is
        // exactly gale's shape. The all-stackless case is refused in the plan.
        let stack_carrying = memory_module_count.saturating_sub(merged.stackless_providers);
        if share_top.is_some() && memory_module_count > 1 && stack_carrying > 1 {
            return Err(Error::EncodingError(format!(
                "--share-stack: no coalescible `__stack_pointer` group found across \
                 {memory_module_count} memory provider(s); plan/dissolve signal drift"
            )));
        }
        return Ok(0);
    }

    // SR-66 drift detector: the plan enforced one SP per memory provider, so the
    // coalescer must have seen at least that many `__stack_pointer`-named
    // candidates. Fewer means the two sides disagree on the SP signal — refuse.
    if share_top.is_some() {
        let named_count = candidates.iter().filter(|c| c.named).count();
        // #446: the plan guarantees an SP per STACK-CARRYING provider, not per
        // provider. A module with no `__stack_pointer` global at all is planned
        // stackless (`sp_i = 0`), so it contributes no candidate here and must
        // be subtracted — otherwise this detector reports the new contract as a
        // drift. It stays a real cross-check: a stack-carrying provider whose
        // SP the coalescer cannot see is still caught.
        let expected = memory_module_count.saturating_sub(merged.stackless_providers);
        if named_count < expected {
            return Err(Error::EncodingError(format!(
                "--share-stack: found {named_count} `__stack_pointer` global(s) but expected \
                 {expected} ({memory_module_count} rebased memory provider(s) minus {} planned \
                 stackless); the shared-stack layout requires one per stack-carrying provider \
                 (plan/dissolve drift)",
                merged.stackless_providers
            )));
        }
    }

    // SR-66: rewrite each surviving SP's init to the shared stack top. Done
    // BEFORE the drop, while `merged.globals[survivor - import_base]` still
    // addresses the survivor (the drop reshuffles the vector). The providers'
    // original inits (which may differ — a stack-first layout with per-provider
    // stack sizes) are replaced by the single region top the plan sized; the
    // value is an absolute fused-space address and the shared region sits at
    // base 0, so it is NOT rebased (globals are never reloc-covered, #339).
    if let Some(s_raw) = share_top {
        let s_raw_i32 = i32::try_from(s_raw).map_err(|_| {
            Error::EncodingError(format!(
                "--share-stack: shared stack top {s_raw} exceeds i32 address space"
            ))
        })?;
        for group in &groups {
            let survivor = *group.iter().min().expect("group is non-empty");
            let slot = (survivor - import_base) as usize;
            if let Some(g) = merged.globals.get_mut(slot) {
                g.init_expr = ConstExpr::i32_const(s_raw_i32);
                g.init_ref_func = None;
                g.init_ref_origin = None;
            }
        }
    }

    // Build the redirect (dropped -> survivor) and the drop set.
    let mut redirect: HashMap<u32, u32> = HashMap::new();
    let mut drop_set: Vec<u32> = Vec::new();
    for group in &groups {
        let survivor = *group.iter().min().expect("group is non-empty");
        for &idx in group {
            if idx != survivor {
                redirect.insert(idx, survivor);
                drop_set.push(idx);
            }
        }
    }
    drop_set.sort_unstable();
    drop_set.dedup();
    let coalesced = drop_set.len();

    // New absolute index after removing everything in `drop_set` below it.
    let shift = |old: u32| -> u32 {
        let removed_below = drop_set.iter().filter(|&&d| d < old).count() as u32;
        old - removed_below
    };

    // Full old -> new global-index remap: a coalesced duplicate routes to the
    // survivor's post-shift index; every surviving global slides down past the
    // holes left by the drops.
    let total = import_base + merged.globals.len() as u32;
    let mut gmap: HashMap<u32, u32> = HashMap::new();
    for old in 0..total {
        let new = match redirect.get(&old) {
            Some(&survivor) => shift(survivor),
            None => shift(old),
        };
        if new != old || redirect.contains_key(&old) {
            gmap.insert(old, new);
        }
    }

    // Rewrite every `global.get`/`global.set` in the fused code section
    // through the same remap the merger uses for its own renumbering.
    let maps = IndexMaps {
        globals: gmap.clone(),
        ..IndexMaps::new()
    };
    for f in merged.functions.iter_mut() {
        f.body = reparse_and_rewrite_body(&f.body, &maps)?;
    }

    // Remap global exports (the survivor may be re-exported).
    for e in merged.exports.iter_mut() {
        if matches!(e.kind, EncoderExportKind::Global)
            && let Some(&new) = gmap.get(&e.index)
        {
            e.index = new;
        }
    }

    // Drop the coalesced duplicates from the global section. (Defined globals
    // occupy `merged.globals[merged_idx - import_base]`.) Init expressions can
    // only reference IMPORTED globals, which we never drop, so surviving
    // initialisers need no rewrite.
    let drop_positions: HashSet<usize> = drop_set
        .iter()
        .map(|&d| (d - import_base) as usize)
        .collect();
    let kept: Vec<_> = std::mem::take(&mut merged.globals)
        .into_iter()
        .enumerate()
        .filter_map(|(j, g)| (!drop_positions.contains(&j)).then_some(g))
        .collect();
    merged.globals = kept;

    Ok(coalesced)
}

/// Group SP candidates into coalescible sets (each set shares one shadow
/// stack). Returns groups of fused global indices, each with ≥2 members.
///
/// ONLY the authoritative signal is used: a global the `name` section named
/// exactly `__stack_pointer`. An init-value heuristic was rejected (Mythos
/// #334 review): two unrelated mutable-i32 globals in different components that
/// merely share an init value (an errno/TLS/counter global at the same `K`)
/// would be fused, redirecting one component's `global.set` onto the other's
/// storage — silent cross-component corruption. A mis-coalesce is worse than a
/// no-op, so absent the name we do NOT guess (the fused module keeps its
/// several SP globals; synth surfaces the multi-SP condition rather than meld
/// corrupting it). The robust name-free signal, if ever needed, is the
/// `linking` symbol table — not the init value.
fn choose_coalesce_groups(candidates: &[SpCandidate], coalesce_all: bool) -> Vec<Vec<u32>> {
    // SR-66 / #380 (`--share-stack`): fuse ALL `__stack_pointer`-named
    // candidates into ONE group regardless of init. The merger sized a single
    // shared region of `max_i(sp_i)` and the survivor's init is rewritten to
    // that top, so differing provider inits are expected and correct — each
    // provider's stack simply descends from the shared top. (This is sound only
    // under the flag's stated envelope; the plan gate enforces the structural
    // preconditions, and the flag documents the non-verifiable ones.)
    if coalesce_all {
        let all: Vec<u32> = candidates
            .iter()
            .filter(|c| c.named)
            .map(|c| c.merged_idx)
            .collect();
        let mut single = HashMap::new();
        // Key is irrelevant (one group); `0` groups them all together.
        single.insert(0i32, all);
        return finalize_groups(single);
    }

    // Default (#334): group `__stack_pointer`-named candidates by init value (a
    // shared memory's SP top is the common `sp_init`); coalesce equal-init
    // groups only — differing inits would signal a pre-partitioned layout we
    // must not merge.
    let mut by_init: HashMap<i32, Vec<u32>> = HashMap::new();
    for c in candidates.iter().filter(|c| c.named) {
        by_init.entry(c.init).or_default().push(c.merged_idx);
    }
    finalize_groups(by_init)
}

/// Keep only multi-member groups; sort each for deterministic survivor choice.
fn finalize_groups(by_init: HashMap<i32, Vec<u32>>) -> Vec<Vec<u32>> {
    let mut groups: Vec<Vec<u32>> = by_init
        .into_values()
        .filter(|g| g.len() >= 2)
        .map(|mut g| {
            g.sort_unstable();
            g.dedup();
            g
        })
        .filter(|g| g.len() >= 2)
        .collect();
    groups.sort();
    groups
}

/// Parse a module's `name` section global-name subsection into
/// `absolute-global-index -> name`. Returns empty on absence or malformation
/// (never guess).
fn parse_global_names(module: &crate::parser::CoreModule) -> HashMap<u32, String> {
    let mut out = HashMap::new();
    let Some((_, data)) = module.custom_sections.iter().find(|(n, _)| n == "name") else {
        return out;
    };
    let reader = wasmparser::NameSectionReader::new(BinaryReader::new(data, 0));
    for subsection in reader {
        let Ok(subsection) = subsection else {
            return HashMap::new();
        };
        if let wasmparser::Name::Global(namemap) = subsection {
            for naming in namemap {
                let Ok(naming) = naming else { continue };
                out.insert(naming.index, naming.name.to_string());
            }
        }
    }
    out
}

/// Read a lone `i32.const K` constant-expression body (init-expr bytes, with
/// the trailing `end` already stripped by the parser). Returns `None` for any
/// other shape — we only coalesce globals whose initialiser is exactly a
/// shadow-stack-top constant.
fn read_i32_const(bytes: &[u8]) -> Option<i32> {
    // 0x41 = i32.const, followed by a signed LEB128 immediate.
    if bytes.first() != Some(&0x41) {
        return None;
    }
    let (val, consumed) = read_sleb128(&bytes[1..])?;
    if 1 + consumed != bytes.len() {
        return None;
    }
    i32::try_from(val).ok()
}

/// Minimal signed-LEB128 decoder. Returns `(value, bytes_consumed)`.
fn read_sleb128(bytes: &[u8]) -> Option<(i64, usize)> {
    let mut result: i64 = 0;
    let mut shift: u32 = 0;
    let mut i = 0;
    loop {
        let byte = *bytes.get(i)?;
        i += 1;
        result |= ((byte & 0x7f) as i64) << shift;
        shift += 7;
        if byte & 0x80 == 0 {
            if shift < 64 && (byte & 0x40) != 0 {
                result |= -1i64 << shift;
            }
            return Some((result, i));
        }
        if shift >= 64 {
            return None;
        }
    }
}

// ---------------------------------------------------------------------------
// Part 2 — dead lowered-import trampoline export drop
// ---------------------------------------------------------------------------

/// Drop the keep-alive export of any vestigial lowered-import trampoline so
/// synth can DCE the body. Returns the number of exports dropped.
fn drop_dead_import_trampolines(merged: &mut MergedModule) -> Result<usize> {
    let func_base = merged.import_counts.func;

    // Every function reachable by a real call (direct, tail, or ref.func) plus
    // the start function. A trampoline reached by any of these is live —
    // leave it alone.
    let mut reachable: HashSet<u32> = HashSet::new();
    if let Some(s) = merged.start_function {
        reachable.insert(s);
    }
    for f in &merged.functions {
        collect_reachable(&f.body, &mut reachable)?;
    }

    // #462: the trapping stubs the merger put in the slots of unmapped
    // lowered-import functions. A slot holding a stub is an IMPORT slot for
    // this analysis: it is the stand-in for the host-supplied function the
    // wit-component fixup module would have installed.
    let trap_stubs: HashSet<u32> = merged
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.synthetic_kind == Some(SyntheticKind::TrapStub))
        .map(|(i, _)| func_base + i as u32)
        .collect();
    // A slot is "real" when it holds a defined function that is not a stub.
    let is_real_fn = |fi: u32| fi >= func_base && !trap_stubs.contains(&fi);

    // Tables that hold at least one REAL defined function via a static element
    // segment are ordinary indirect-call tables, NOT the lowered-import table.
    // The `$imports` table holds only imported functions or trap stubs (or is
    // filled at instantiation with no static segment).
    let mut table_has_defined_fn: HashSet<u32> = HashSet::new();
    // Tables with at least one static Active segment, all of whose items so far
    // are imports or stubs (the dead `$imports` shape).
    let mut table_has_static_import_slots: HashSet<u32> = HashSet::new();
    for seg in &merged.elements {
        let ElementSegmentMode::Active { table_index, .. } = seg.mode else {
            continue;
        };
        let (any_real, any_item) = match &seg.items {
            ReindexedElementItems::Functions(fs) => {
                (fs.iter().any(|&fi| is_real_fn(fi)), !fs.is_empty())
            }
            ReindexedElementItems::Expressions(es) => (
                es.iter().any(|e| match e {
                    ParsedConstExpr::RefFunc(fi) => is_real_fn(*fi),
                    _ => false,
                }),
                !es.is_empty(),
            ),
        };
        if any_real {
            table_has_defined_fn.insert(table_index);
        }
        if any_item {
            table_has_static_import_slots.insert(table_index);
        }
    }

    // Collect the exports to drop: numeric-named function exports whose body
    // is a bare `local.get*; i32.const K; call_indirect` over an import table
    // and which nothing calls.
    let mut to_drop: Vec<(String, u32)> = Vec::new();
    for e in &merged.exports {
        if !matches!(e.kind, EncoderExportKind::Func) {
            continue;
        }
        // Keep-alive exports of the wac shim are numeric ("0", "1", …). A real
        // WIT export never uses a pure-integer core name — a strong,
        // conservative discriminator.
        if e.name.is_empty() || !e.name.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let fidx = e.index;
        if fidx < func_base || reachable.contains(&fidx) {
            continue;
        }
        let Some(mf) = merged.defined_func(fidx) else {
            continue;
        };
        let Some(table) = match_import_trampoline(&mf.body)? else {
            continue;
        };
        // The dispatch table must be an import table, not a normal vtable.
        if table_has_defined_fn.contains(&table) {
            continue;
        }
        to_drop.push((e.name.clone(), fidx));
    }

    // #462: the shim's `"$imports"` TABLE export is the same scaffolding as
    // its numeric trampolines. Drop it only when the table is statically
    // populated and every slot is an import or trap stub, i.e. nothing but the
    // fixup module's own lowered imports ever lived there. A table with no
    // static segment may be filled by the host through this very export, and a
    // table holding a real function is an ordinary vtable: both stay.
    let tables_to_drop: Vec<(String, u32)> = merged
        .exports
        .iter()
        .filter(|e| {
            matches!(e.kind, EncoderExportKind::Table)
                && e.name == "$imports"
                && table_has_static_import_slots.contains(&e.index)
                && !table_has_defined_fn.contains(&e.index)
        })
        .map(|e| (e.name.clone(), e.index))
        .collect();

    if to_drop.is_empty() && tables_to_drop.is_empty() {
        return Ok(0);
    }
    let before = merged.exports.len();
    merged.exports.retain(|e| {
        let victims = match e.kind {
            EncoderExportKind::Func => &to_drop,
            EncoderExportKind::Table => &tables_to_drop,
            _ => return true,
        };
        !victims.iter().any(|(n, i)| *n == e.name && *i == e.index)
    });
    Ok(before - merged.exports.len())
}

/// Structural match for a lowered-import trampoline body:
/// `(local.get …)* i32.const K  call_indirect <table> (type T)  end`.
/// Returns the dispatch table index on a match, `None` otherwise.
fn match_import_trampoline(body: &Function) -> Result<Option<u32>> {
    let section = one_func_code_section(body);
    let reader = CodeSectionReader::new(BinaryReader::new(&section, 0))?;
    if let Some(b) = reader.into_iter().next() {
        let b = b?;
        let mut table = None;
        let mut seen_call_indirect = false;
        let mut seen_const = false;
        let mut ok = true;
        for op in b.get_operators_reader()? {
            match op? {
                Operator::LocalGet { .. } => {
                    if seen_call_indirect {
                        ok = false;
                    }
                }
                Operator::I32Const { .. } => {
                    if seen_call_indirect {
                        ok = false;
                    }
                    seen_const = true;
                }
                Operator::CallIndirect { table_index, .. } => {
                    if seen_call_indirect {
                        ok = false; // more than one call_indirect — not a bare trampoline
                    }
                    table = Some(table_index);
                    seen_call_indirect = true;
                }
                Operator::End => {}
                _ => ok = false,
            }
        }
        return Ok((ok && seen_call_indirect && seen_const)
            .then_some(table)
            .flatten());
    }
    Ok(None)
}

/// Collect direct/tail-call and `ref.func` targets from a function body.
fn collect_reachable(body: &Function, out: &mut HashSet<u32>) -> Result<()> {
    let section = one_func_code_section(body);
    let reader = CodeSectionReader::new(BinaryReader::new(&section, 0))?;
    for b in reader {
        let b = b?;
        for op in b.get_operators_reader()? {
            match op? {
                Operator::Call { function_index }
                | Operator::ReturnCall { function_index }
                | Operator::RefFunc { function_index } => {
                    out.insert(function_index);
                }
                _ => {}
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Part 3 — devirtualize live trampolines to residual imports (#729)
// ---------------------------------------------------------------------------

/// Retarget every direct call (`call`, `return_call`) of a live trampoline
/// `T` to the function `F` that `T` reaches through `call_indirect`, when that
/// is provably the same call. Returns the number of trampolines retargeted.
///
/// `T` qualifies when all of these hold:
/// - its body is exactly `local.get 0 … local.get n-1; i32.const K;
///   call_indirect (type X) t`, with no declared locals, forwarding its `n`
///   params in order;
/// - table `t` is defined here (not imported), is not exported, and no body
///   contains `table.set`, `table.grow`, `table.fill`, `table.copy` into it,
///   or `table.init` into it, so its contents after instantiation are exactly
///   its active segments;
/// - exactly one active segment with a constant offset writes slot `K`, with
///   a function `F` (not `T`, not a trap stub);
/// - `T`'s type, `F`'s type and type `X` are equal, so the indirect call never
///   traps on its signature check and `call F` takes and returns the same
///   values.
///
/// `ref.func T` and element items naming `T` are left alone (a funcref's
/// identity is observable), so such a `T` stays reachable and keeps its export.
fn devirtualize_import_trampolines(merged: &mut MergedModule) -> Result<usize> {
    let func_base = merged.import_counts.func;
    let import_func_types: Vec<u32> = merged
        .imports
        .iter()
        .filter_map(|i| match i.entity_type {
            wasm_encoder::EntityType::Function(t) => Some(t),
            _ => None,
        })
        .collect();
    let func_type = |fi: u32| -> Option<u32> {
        if fi < func_base {
            import_func_types.get(fi as usize).copied()
        } else {
            merged.defined_func(fi).map(|f| f.type_idx)
        }
    };
    let same_type = |a: u32, b: u32| -> bool {
        match (merged.types.get(a as usize), merged.types.get(b as usize)) {
            (Some(x), Some(y)) => x.params == y.params && x.results == y.results,
            _ => false,
        }
    };

    // Tables whose contents may change after instantiation.
    let mut unstable: HashSet<u32> = (0..merged.import_counts.table).collect();
    for e in &merged.exports {
        if matches!(e.kind, EncoderExportKind::Table) {
            unstable.insert(e.index);
        }
    }
    for f in &merged.functions {
        let section = one_func_code_section(&f.body);
        let reader = CodeSectionReader::new(BinaryReader::new(&section, 0))?;
        for b in reader {
            for op in b?.get_operators_reader()? {
                match op? {
                    Operator::TableSet { table }
                    | Operator::TableGrow { table }
                    | Operator::TableFill { table }
                    | Operator::TableInit { table, .. } => {
                        unstable.insert(table);
                    }
                    Operator::TableCopy { dst_table, .. } => {
                        unstable.insert(dst_table);
                    }
                    _ => {}
                }
            }
        }
    }

    // Slot -> the one function an active segment writes there; `None` when
    // two segments write it or the item is not a plain function reference.
    let mut slots: HashMap<(u32, u32), Option<u32>> = HashMap::new();
    for seg in &merged.elements {
        let ElementSegmentMode::Active {
            table_index,
            offset,
        } = &seg.mode
        else {
            continue;
        };
        let mut enc = Vec::new();
        wasm_encoder::Encode::encode(offset, &mut enc);
        // ConstExpr encodes with its trailing `end`.
        let base = enc
            .strip_suffix(&[0x0b])
            .and_then(read_i32_const)
            .and_then(|v| u32::try_from(v).ok());
        let items: Vec<Option<u32>> = match &seg.items {
            ReindexedElementItems::Functions(fs) => fs.iter().map(|&f| Some(f)).collect(),
            ReindexedElementItems::Expressions(es) => es
                .iter()
                .map(|e| match e {
                    ParsedConstExpr::RefFunc(f) => Some(*f),
                    _ => None,
                })
                .collect(),
        };
        let Some(base) = base else {
            // A non-constant offset may write any slot of this table.
            unstable.insert(*table_index);
            continue;
        };
        for (j, item) in items.into_iter().enumerate() {
            let key = (*table_index, base + j as u32);
            slots.entry(key).and_modify(|v| *v = None).or_insert(item);
        }
    }

    let trap_stubs: HashSet<u32> = merged
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.synthetic_kind == Some(SyntheticKind::TrapStub))
        .map(|(i, _)| func_base + i as u32)
        .collect();

    let mut retarget: HashMap<u32, u32> = HashMap::new();
    for (i, f) in merged.functions.iter().enumerate() {
        let tramp = func_base + i as u32;
        let Some(nparams) = merged
            .types
            .get(f.type_idx as usize)
            .map(|t| t.params.len())
        else {
            continue;
        };
        let Some((k, ty, table)) = match_forwarding_trampoline(&f.body, nparams)? else {
            continue;
        };
        if unstable.contains(&table) {
            continue;
        }
        let Some(Some(target)) = slots.get(&(table, k)).copied() else {
            continue;
        };
        if target == tramp || trap_stubs.contains(&target) {
            continue;
        }
        let Some(target_ty) = func_type(target) else {
            continue;
        };
        if same_type(f.type_idx, target_ty) && same_type(f.type_idx, ty) {
            retarget.insert(tramp, target);
        }
    }
    if retarget.is_empty() {
        return Ok(0);
    }

    for (i, f) in merged.functions.iter_mut().enumerate() {
        if retarget.contains_key(&(func_base + i as u32)) {
            continue;
        }
        if let Some(body) = retarget_calls(&f.body, &retarget)? {
            f.body = body;
        }
    }
    if let Some(s) = merged.start_function
        && let Some(&t) = retarget.get(&s)
    {
        merged.start_function = Some(t);
    }
    Ok(retarget.len())
}

/// Match `local.get 0 … local.get n-1; i32.const K; call_indirect (type X) t;
/// end` with no declared locals. Returns `(K, X, t)`.
fn match_forwarding_trampoline(body: &Function, nparams: usize) -> Result<Option<(u32, u32, u32)>> {
    let section = one_func_code_section(body);
    let reader = CodeSectionReader::new(BinaryReader::new(&section, 0))?;
    let Some(b) = reader.into_iter().next() else {
        return Ok(None);
    };
    let b = b?;
    if b.get_locals_reader()?.get_count() != 0 {
        return Ok(None);
    }
    let ops: Vec<Operator> = b
        .get_operators_reader()?
        .into_iter()
        .collect::<std::result::Result<_, _>>()?;
    if ops.len() != nparams + 3 {
        return Ok(None);
    }
    for (i, op) in ops[..nparams].iter().enumerate() {
        if !matches!(op, Operator::LocalGet { local_index } if *local_index as usize == i) {
            return Ok(None);
        }
    }
    match (&ops[nparams], &ops[nparams + 1], &ops[nparams + 2]) {
        (
            Operator::I32Const { value },
            Operator::CallIndirect {
                type_index,
                table_index,
            },
            Operator::End,
        ) if *value >= 0 => Ok(Some((*value as u32, *type_index, *table_index))),
        _ => Ok(None),
    }
}

/// Copy `body`, replacing the target of every `call` / `return_call` found
/// in `map`. `None` when nothing changed.
fn retarget_calls(body: &Function, map: &HashMap<u32, u32>) -> Result<Option<Function>> {
    let raw = body.clone().into_raw_body();
    let fb = wasmparser::FunctionBody::new(BinaryReader::new(&raw, 0));
    let mut locals = Vec::new();
    let mut reader = fb.get_locals_reader()?;
    for _ in 0..reader.get_count() {
        let (count, ty) = reader.read()?;
        let ty = match ty {
            wasmparser::ValType::I32 => ValType::I32,
            wasmparser::ValType::I64 => ValType::I64,
            wasmparser::ValType::F32 => ValType::F32,
            wasmparser::ValType::F64 => ValType::F64,
            wasmparser::ValType::V128 => ValType::V128,
            other => {
                return Err(Error::EncodingError(format!(
                    "mcu_dissolve: unexpected local type {other:?}"
                )));
            }
        };
        locals.push((count, ty));
    }
    let mut ops = fb.get_operators_reader()?;
    let mut out = Function::new(locals);
    let mut last = ops.original_position() as usize;
    let mut changed = false;
    while !ops.eof() {
        let start = ops.original_position() as usize;
        let op = ops.read()?;
        let end = ops.original_position() as usize;
        let new = match op {
            Operator::Call { function_index } => map
                .get(&function_index)
                .map(|&t| wasm_encoder::Instruction::Call(t)),
            Operator::ReturnCall { function_index } => map
                .get(&function_index)
                .map(|&t| wasm_encoder::Instruction::ReturnCall(t)),
            _ => None,
        };
        if let Some(ins) = new {
            out.raw(raw[last..start].iter().copied());
            out.instruction(&ins);
            last = end;
            changed = true;
        }
    }
    out.raw(raw[last..].iter().copied());
    Ok(changed.then_some(out))
}

// ---------------------------------------------------------------------------
// Shared body-reparse helper
// ---------------------------------------------------------------------------

/// Wrap one already-encoded function body as a single-entry code section so
/// `wasmparser` can re-read it. `into_raw_body` yields the body bytes
/// (`locals + code`) WITHOUT a size prefix, so a valid single-entry code
/// section is `[count=1][body-size][body]`.
fn one_func_code_section(body: &Function) -> Vec<u8> {
    let raw = body.clone().into_raw_body();
    let mut section = vec![0x01u8]; // one function entry
    write_uleb128(raw.len() as u64, &mut section);
    section.extend_from_slice(&raw);
    section
}

/// Append a u32/u64 as unsigned LEB128.
fn write_uleb128(mut v: u64, out: &mut Vec<u8>) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}

/// Re-parse an encoded body and rewrite its index references through `maps`
/// (only `globals` is populated by this module; everything else is identity).
fn reparse_and_rewrite_body(body: &Function, maps: &IndexMaps) -> Result<Function> {
    let section = one_func_code_section(body);
    let reader = CodeSectionReader::new(BinaryReader::new(&section, 0))?;
    if let Some(b) = reader.into_iter().next() {
        let b = b?;
        // `param_count` only matters under address rebasing (off here), so 0.
        return rewrite_function_body(&b, 0, maps);
    }
    Err(Error::EncodingError(
        "mcu_dissolve: empty single-function code section".to_string(),
    ))
}
