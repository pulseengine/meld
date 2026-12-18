//! Signature manifest (#400, SR-174) — what a host needs to invoke a fused
//! export, and to serve each import the fused module leaves to it.
//!
//! Fusing a component to a core module drops the WIT type information, so a
//! runtime that does not know the component's shape at build time cannot
//! invoke its exports. bytecodealliance/rfcs#46 names that case ("the shape of
//! the component is not known ahead of time") and leaves it open; its primary
//! path, `host-wit-bindgen`, generates bindings from the WIT world at host
//! build time and does not serve a generic invoker like kiln. This manifest
//! fills that gap: the dynamic-case complement, not meld's type story in
//! general.
//!
//! The same holds in the other direction (SR-174): a residual function import
//! — one the guest lowered from a host interface such as
//! `kapsel:shell/host@0.1.0` and fusion did not resolve — reaches the host as
//! a bare core signature. [`SignatureManifest::imports`] states, per such
//! import, the interface and function it came from, its WIT signature, the
//! flattened counts, whether results come back through a return pointer, and
//! the lower's canonical options. Those options (memory, string encoding,
//! allocator) are taken from [`crate::import_map::build_import_map`] for the
//! same import, so this section and the `--emit-import-map` sidecar cannot
//! disagree. Imports that are not a lowered component function (resource
//! intrinsics, canonical and thread built-ins) are not listed; a lowered one
//! meld cannot describe is listed in [`SignatureManifest::omitted_imports`]
//! with the reason. `imports` and `omitted_imports` are always serialized,
//! even empty, under [`VERSION`] 1: released kiln readers refuse any other
//! version and ignore keys they do not know.
//!
//! ## The property that makes it worth carrying
//!
//! Each entry states the WIT signature **and** the core signature meld
//! actually emitted, so a consumer can cross-check its own lowering instead of
//! trusting ours. That only holds if the two come from different places:
//!
//! - [`ExportSignature::wit`] / [`ImportSignature::wit`] are computed from the
//!   component's WIT types.
//! - [`ExportSignature::core`] / [`ImportSignature::core`] are **read back
//!   from the emitted module bytes** (its export and import sections).
//!
//! If `core` were derived from the same WIT tree, the two would agree by
//! construction, the cross-check would always pass, and the field would be
//! decoration. kiln fails loud on disagreement rather than preferring one.
//!
//! ## Why the shape cannot be read from `core` alone
//!
//! `f(x: u32) -> u32` and a function taking 18 flattened `f32` both lower to
//! `(i32) -> i32`: in the first the `i32` is a value, in the second a pointer
//! to an argument area. Only the WIT says which. That is why
//! [`ExportSignature::flat_param_count`] and [`ExportSignature::needs`] are
//! here — without them a host cannot tell the two apart, and the Canonical ABI
//! passes garbage rather than erroring (kiln 0.5.0 accepted an arbitrary
//! integer for a pointer parameter and reported success).
//!
//! Field names follow component-model#378 (`BuildTargets.md`), which defines
//! an export's core type as `flatten_functype(ft, 'lift')` and derives
//! `needs.memory` / `needs.realloc` — it has no "calling shape" vocabulary, so
//! this manifest invents none.
//!
//! ## Never guess
//!
//! An export whose WIT types do not fully resolve is **omitted**, with the
//! reason recorded in [`SignatureManifest::omitted`]. A sized-by-fallback
//! entry is what #393 shipped as "4 bytes" and got wrong answers from; an
//! absent entry makes a host refuse rather than invoke on a guess.

use crate::merger::MergedModule;
use crate::parser::{ComponentTypeKind, ComponentValType, ParsedComponent, PrimitiveValType};
use serde::{Deserialize, Serialize};

/// Custom-section name carrying the JSON manifest.
pub const SECTION_NAME: &str = "meld.signature-manifest";

/// Manifest format version. A consumer that does not know this major version
/// refuses the manifest rather than best-effort parsing it (kiln's stated
/// reader behaviour).
pub const VERSION: u32 = 1;

/// `MAX_FLAT_PARAMS` from the Canonical ABI: above this, arguments are passed
/// through a pointer to an area the **callee's** `realloc` allocates.
pub const MAX_FLAT_PARAMS: u32 = 16;

/// `MAX_FLAT_RESULTS` from the Canonical ABI: above this, a lowered import's
/// results come back through a pointer the guest passes as its last parameter.
pub const MAX_FLAT_RESULTS: u32 = 1;

/// `MAX_FLAT_ASYNC_PARAMS` from the Canonical ABI: the parameter limit of an
/// `async` lower.
pub const MAX_FLAT_ASYNC_PARAMS: u32 = 4;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SignatureManifest {
    pub version: u32,
    pub exports: Vec<ExportSignature>,
    /// Exports deliberately left out, with the reason. Never silently dropped:
    /// a host that finds its export here knows meld could not describe it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub omitted: Vec<OmittedExport>,
    /// SR-174: per residual function import the guest lowered, how a host
    /// serves it. Always serialized, even empty, so a reader can tell "this
    /// meld describes imports and there are none" from an older manifest.
    #[serde(default)]
    pub imports: Vec<ImportSignature>,
    /// SR-174: residual function imports meld could not describe, with the
    /// reason. Always serialized, like `imports`.
    #[serde(default)]
    pub omitted_imports: Vec<OmittedImport>,
}

/// SR-174: a residual function import meld left undescribed, and why.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OmittedImport {
    pub module: String,
    pub field: String,
    pub reason: String,
}

/// SR-174: how a host serves one residual function import of the fused
/// module. Key names are agreed with kiln (seam meld-kiln/import-types).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImportSignature {
    /// The core import's module name, exactly as emitted.
    pub module: String,
    /// The core import's field name, exactly as emitted.
    pub field: String,
    /// The component import the guest lowered from, as the guest named it
    /// (`package:ns/interface@version`), without any `$N` suffix meld adds to
    /// core names. `None` when the guest imported a bare function rather than
    /// an interface instance; `function` is then that import's name.
    pub interface: Option<String>,
    /// The function's name within `interface`.
    pub function: String,
    /// Every named type resolved inline; a handle is `own<R>` / `borrow<R>`
    /// with `R` the resource's name as the interface exports it.
    pub wit: WitSignature,
    /// Read back from the emitted import section — never derived from `wit`.
    pub core: CoreSignature,
    /// Flattened parameter count per the Canonical ABI, before the
    /// `MAX_FLAT_PARAMS` limit (above it the guest passes one pointer).
    pub flat_param_count: u32,
    /// Flattened result count per the Canonical ABI, before the
    /// `MAX_FLAT_RESULTS` limit.
    pub flat_result_count: u32,
    /// Results come back through a pointer the guest passes as the LAST core
    /// parameter: the host writes them there, in the layout of the result
    /// type. True when the flattened results exceed `MAX_FLAT_RESULTS` (1),
    /// or, for an async lower, whenever there is a result.
    pub retptr: bool,
    /// Exported name of the memory the lower names: the host reads pointer
    /// arguments from it and writes results into it. `None`: the lower names
    /// none.
    pub memory: Option<String>,
    /// `utf8`, `utf16` or `latin1+utf16`.
    pub string_encoding: Option<String>,
    /// Exported name of the allocator the lower names: the host calls it to
    /// place returned strings and lists in guest memory. `None`: the lower
    /// names none.
    pub realloc: Option<String>,
    /// The lower is `async` (P3).
    #[serde(rename = "async")]
    pub async_: bool,
    /// Exported name of the lower's callback, when it names one.
    pub callback: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OmittedExport {
    pub export: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExportSignature {
    /// The name the fused module exports, exactly as emitted.
    pub export: String,
    pub wit: WitSignature,
    /// Read back from the emitted function type — never derived from `wit`.
    pub core: CoreSignature,
    /// Flattened parameter count per the Canonical ABI. Above
    /// [`MAX_FLAT_PARAMS`] the single core `i32` parameter is a pointer.
    pub flat_param_count: u32,
    pub needs: Needs,
    /// Exported name of the memory the lift uses, when one is needed.
    pub memory: Option<String>,
    /// Exported name of the allocator **this export's lift names**, resolved
    /// through fusion rather than matched by name. `None` when that function
    /// is not exported by the fused module: with `needs.realloc = true` that
    /// pair states a contradiction a host must refuse rather than paper over
    /// by calling some other exported allocator.
    pub realloc: Option<String>,
    pub post_return: Option<String>,
    pub return_area: Option<ReturnArea>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct WitSignature {
    /// `(name, rendered type)` per parameter, in order.
    pub params: Vec<(String, String)>,
    pub result: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CoreSignature {
    pub params: Vec<String>,
    pub results: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Needs {
    pub memory: bool,
    pub realloc: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ReturnArea {
    pub size: u32,
    pub align: u32,
    /// Top-level layout only. Nested layouts are deliberately absent rather
    /// than emitted from the spec alone: a consumer refuses to decode below
    /// the level described instead of inferring it.
    pub layout: Vec<LayoutEntry>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LayoutEntry {
    pub offset: u32,
    pub field: String,
    pub size: u32,
    /// What the field holds (#469): the WIT primitive name for a scalar
    /// (`u32`, `f32`, `char`, …), otherwise the kind of the type (`record`,
    /// `list`, `string`, `variant`, …). Size alone cannot tell a `u32` from an
    /// `f32`, and without this a reader had to recover it by parsing the
    /// rendered WIT text in `wit.result`. A compound field names only its
    /// kind; its own layout is not described yet, and a reader should refuse
    /// to decode below it rather than infer one.
    #[serde(rename = "type")]
    pub ty: String,
}

/// Render a WIT type structurally. `None` when a type reference does not
/// resolve — the caller omits the export rather than guessing (#393).
///
/// Handles render as `own<resource>` / `borrow<resource>`, as they always
/// have for export entries (pinned by SR-174's
/// `export_entries_are_unchanged`); import entries name the resource (see
/// [`render_wit_in`]).
pub fn render_wit(component: &ParsedComponent, ty: &ComponentValType) -> Option<String> {
    render_wit_in(ty, &|idx| component.resolve_defined_val_type(idx), &|_| {
        Some("resource".to_string())
    })
}

/// Render a WIT type structurally within one type scope (SR-174).
///
/// `resolve` answers a `Type(idx)` reference and `resource` names the
/// resource of an `own` / `borrow` handle, both in the scope the type was
/// declared in: the component's own index space, or an imported instance
/// type's local one. `None` from either makes the whole rendering `None`, so
/// the caller lists the import as undescribed rather than guessing.
pub fn render_wit_in(
    ty: &ComponentValType,
    resolve: &dyn Fn(u32) -> Option<ComponentValType>,
    resource: &dyn Fn(u32) -> Option<String>,
) -> Option<String> {
    let r = |t: &ComponentValType| render_wit_in(t, resolve, resource);
    Some(match ty {
        ComponentValType::Primitive(p) => render_primitive(p).to_string(),
        ComponentValType::String => "string".to_string(),
        ComponentValType::List(inner) => format!("list<{}>", r(inner)?),
        ComponentValType::FixedSizeList(inner, n) => {
            format!("list<{}, {n}>", r(inner)?)
        }
        ComponentValType::Record(fields) => {
            let mut out = Vec::with_capacity(fields.len());
            for (name, ty) in fields {
                out.push(format!("{name}: {}", r(ty)?));
            }
            format!("record {{ {} }}", out.join(", "))
        }
        ComponentValType::Flags(names) => format!("flags {{ {} }}", names.join(", ")),
        ComponentValType::Variant(cases) => {
            let mut out = Vec::with_capacity(cases.len());
            for (name, payload) in cases {
                out.push(match payload {
                    Some(ty) => format!("{name}({})", r(ty)?),
                    None => name.clone(),
                });
            }
            format!("variant {{ {} }}", out.join(", "))
        }
        ComponentValType::Tuple(types) => {
            let mut out = Vec::with_capacity(types.len());
            for ty in types {
                out.push(r(ty)?);
            }
            format!("tuple<{}>", out.join(", "))
        }
        ComponentValType::Option(inner) => format!("option<{}>", r(inner)?),
        ComponentValType::Result { ok, err } => {
            let ok = match ok {
                Some(t) => r(t)?,
                None => "_".to_string(),
            };
            let err = match err {
                Some(t) => r(t)?,
                None => "_".to_string(),
            };
            format!("result<{ok}, {err}>")
        }
        ComponentValType::Own(idx) => format!("own<{}>", resource(*idx)?),
        ComponentValType::Borrow(idx) => format!("borrow<{}>", resource(*idx)?),
        ComponentValType::Type(idx) => {
            // The #393 seam: a `use`d type that does not resolve was silently
            // sized at 4 bytes and produced wrong answers. Here it produces no
            // entry at all.
            // #393's resolver: follows ExportAlias AND InstanceExportAlias
            // hops, which is what a WIT `use types.{torque}` compiles to. Its
            // contract is that `None` means unknown, never a default size.
            let inner = resolve(*idx)?;
            r(&inner)?
        }
    })
}

fn render_primitive(p: &PrimitiveValType) -> &'static str {
    match p {
        PrimitiveValType::Bool => "bool",
        PrimitiveValType::S8 => "s8",
        PrimitiveValType::U8 => "u8",
        PrimitiveValType::S16 => "s16",
        PrimitiveValType::U16 => "u16",
        PrimitiveValType::S32 => "s32",
        PrimitiveValType::U32 => "u32",
        PrimitiveValType::S64 => "s64",
        PrimitiveValType::U64 => "u64",
        PrimitiveValType::F32 => "f32",
        PrimitiveValType::F64 => "f64",
        PrimitiveValType::Char => "char",
    }
}

/// Does lowering a value of this type into the guest require the guest's
/// allocator? Strings and lists do, wherever they appear (component-model#378
/// sets `needs.realloc` for them on the lift side).
pub fn needs_guest_allocation(component: &ParsedComponent, ty: &ComponentValType) -> bool {
    match ty {
        ComponentValType::String => true,
        ComponentValType::List(_) => true,
        ComponentValType::FixedSizeList(inner, _) => needs_guest_allocation(component, inner),
        ComponentValType::Record(fields) => fields
            .iter()
            .any(|(_, t)| needs_guest_allocation(component, t)),
        ComponentValType::Tuple(types) => {
            types.iter().any(|t| needs_guest_allocation(component, t))
        }
        ComponentValType::Variant(cases) => cases.iter().any(|(_, t)| {
            t.as_ref()
                .is_some_and(|t| needs_guest_allocation(component, t))
        }),
        ComponentValType::Option(inner) => needs_guest_allocation(component, inner),
        ComponentValType::Result { ok, err } => {
            ok.as_ref()
                .is_some_and(|t| needs_guest_allocation(component, t))
                || err
                    .as_ref()
                    .is_some_and(|t| needs_guest_allocation(component, t))
        }
        ComponentValType::Type(idx) => component
            .resolve_defined_val_type(*idx)
            .map(|inner| needs_guest_allocation(component, &inner))
            // Unresolvable: the export is omitted before this matters.
            .unwrap_or(false),
        _ => false,
    }
}

/// The exported names and core signatures of a fused module, read from its
/// bytes. This is the half of the manifest that must not come from the WIT.
#[derive(Debug, Default)]
pub struct EmittedExports {
    /// export name -> core signature
    pub funcs: std::collections::BTreeMap<String, CoreSignature>,
    /// export name -> function index
    pub func_indices: std::collections::BTreeMap<String, u32>,
    /// exported memory name -> memory index
    pub memories: std::collections::BTreeMap<String, u32>,
    /// SR-174: every function import, in order: `(module, field, core type)`.
    /// `None` when the type index is outside the type section (malformed).
    pub func_imports: Vec<(String, String, Option<CoreSignature>)>,
}

/// Read every exported function's emitted type out of a core module.
pub fn emitted_exports(module_bytes: &[u8]) -> EmittedExports {
    use wasmparser::{Parser, Payload, TypeRef};

    let mut sigs: Vec<CoreSignature> = Vec::new();
    let mut func_type_idx: Vec<u32> = Vec::new();
    let mut imported_func_types: Vec<u32> = Vec::new();
    let mut import_names: Vec<(String, String)> = Vec::new();
    let mut out = EmittedExports::default();

    for payload in Parser::new(0).parse_all(module_bytes) {
        match payload {
            Ok(Payload::TypeSection(reader)) => {
                for rec_group in reader.into_iter().flatten() {
                    for sub_type in rec_group.into_types() {
                        if let wasmparser::CompositeInnerType::Func(ft) =
                            &sub_type.composite_type.inner
                        {
                            sigs.push(CoreSignature {
                                params: ft.params().iter().map(val_type_name).collect(),
                                results: ft.results().iter().map(val_type_name).collect(),
                            });
                        } else {
                            sigs.push(CoreSignature {
                                params: Vec::new(),
                                results: Vec::new(),
                            });
                        }
                    }
                }
            }
            Ok(Payload::ImportSection(reader)) => {
                for import in reader.into_imports().flatten() {
                    match import.ty {
                        TypeRef::Func(ti) | TypeRef::FuncExact(ti) => {
                            imported_func_types.push(ti);
                            import_names.push((import.module.to_string(), import.name.to_string()));
                        }
                        _ => {}
                    }
                }
            }
            Ok(Payload::FunctionSection(reader)) => {
                func_type_idx.extend(reader.into_iter().flatten());
            }
            Ok(Payload::ExportSection(reader)) => {
                for export in reader.into_iter().flatten() {
                    match export.kind {
                        wasmparser::ExternalKind::Func => {
                            out.func_indices
                                .insert(export.name.to_string(), export.index);
                        }
                        wasmparser::ExternalKind::Memory => {
                            out.memories.insert(export.name.to_string(), export.index);
                        }
                        _ => {}
                    }
                }
            }
            Ok(_) => {}
            Err(_) => break,
        }
    }

    out.func_imports = import_names
        .into_iter()
        .zip(&imported_func_types)
        .map(|((module, field), ti)| (module, field, sigs.get(*ti as usize).cloned()))
        .collect();
    let imported = imported_func_types.len();
    for (name, index) in &out.func_indices {
        let type_idx = if (*index as usize) < imported {
            imported_func_types.get(*index as usize).copied()
        } else {
            func_type_idx.get(*index as usize - imported).copied()
        };
        if let Some(sig) = type_idx.and_then(|t| sigs.get(t as usize)) {
            out.funcs.insert(name.clone(), sig.clone());
        }
    }
    out
}

fn val_type_name(t: &wasmparser::ValType) -> String {
    match t {
        wasmparser::ValType::I32 => "i32",
        wasmparser::ValType::I64 => "i64",
        wasmparser::ValType::F32 => "f32",
        wasmparser::ValType::F64 => "f64",
        wasmparser::ValType::V128 => "v128",
        wasmparser::ValType::Ref(_) => "ref",
    }
    .to_string()
}

/// Which fused function index a component-local function ended up at, or
/// `None` when it was not merged into the output.
pub(crate) fn fused_index_of(merged: &MergedModule, origin: (usize, usize, u32)) -> Option<u32> {
    merged
        .functions
        .iter()
        .position(|f| f.origin == origin)
        .map(|defined_idx| merged.import_counts.func + defined_idx as u32)
}

/// Allocator exports meld must add so the manifest can name them (SR-81, #400).
///
/// A lift's `realloc` is usually internal to the fused module: components keep
/// their own allocators, and only one of them tends to survive as an export.
/// An entry that says `needs.realloc: true` with `realloc: null` is honest but
/// uninvocable, so when the manifest is emitted each such allocator is exported
/// under a deterministic name.
///
/// Deliberately NOT one module-level allocator: the falcon cascade carries five
/// separate 8 KB arenas, so a single name would assert a unification that does
/// not exist, and arguments written into an arena its owner does not manage are
/// passed as garbage rather than refused.
///
/// Returns `(export name, fused function index)`, sorted, with allocators that
/// are already exported left alone.
///
/// `world` (#463): under `--exports world`, the lifts that implement the outer
/// world. Only their allocators are added, so the manifest does not re-export
/// an allocator that belongs to a removed export.
///
/// SR-174: also the allocator each residual import's `canon lower` names, so
/// the manifest's import entry (and the `--emit-import-map` entry it is taken
/// from) can name the function a host calls to return strings and lists.
pub fn allocator_exports(
    components: &[ParsedComponent],
    merged: &MergedModule,
    world: Option<&crate::world_exports::WorldPlan>,
) -> Vec<(String, u32)> {
    let already_exported: std::collections::HashSet<u32> = merged
        .exports
        .iter()
        .filter(|e| matches!(e.kind, wasm_encoder::ExportKind::Func))
        .map(|e| e.index)
        .collect();
    let taken: std::collections::HashSet<&str> =
        merged.exports.iter().map(|e| e.name.as_str()).collect();

    let mut wanted: std::collections::BTreeMap<u32, usize> = std::collections::BTreeMap::new();
    for (comp_idx, component) in components.iter().enumerate() {
        for (lift_func, (_, options)) in component.lift_info_by_core_func() {
            if let Some(plan) = world
                && !plan.lifts.contains_key(&(comp_idx, lift_func))
            {
                continue;
            }
            let Some(realloc) = options.realloc else {
                continue;
            };
            let Some((_, mod_idx, local_idx)) = locate_core_func(component, realloc) else {
                continue;
            };
            let Some(fused) = fused_index_of(merged, (comp_idx, mod_idx, local_idx)) else {
                continue;
            };
            if already_exported.contains(&fused) {
                continue;
            }
            // Lowest component index wins the name, so it does not depend on
            // the lift map's iteration order.
            wanted
                .entry(fused)
                .and_modify(|c| *c = (*c).min(comp_idx))
                .or_insert(comp_idx);
        }
    }

    let mut out = Vec::with_capacity(wanted.len());
    let name_all = |wanted: std::collections::BTreeMap<u32, usize>,
                    out: &mut Vec<(String, u32)>| {
        for (fused, comp_idx) in wanted {
            // NOT `cabi_realloc$<n>`: that is exactly the shape #298 prunes as
            // a vestigial allocator export so loom can DCE `memory.grow`, and
            // an allocator the manifest names must stay reachable. A distinct
            // name also says who added it and why.
            let mut name = format!("meld:realloc/{comp_idx}");
            let mut n = 0;
            while taken.contains(name.as_str()) || out.iter().any(|(existing, _)| *existing == name)
            {
                n += 1;
                name = format!("meld:realloc/{comp_idx}_{n}");
            }
            out.push((name, fused));
        }
    };
    name_all(wanted, &mut out);

    // SR-174: the allocator each residual import's lower names, so the import
    // entry can name it: the host calls it to place returned strings and
    // lists in guest memory. Named AFTER the lifts' allocators, so a module
    // whose lifts already had allocator exports keeps exactly those names.
    let mut lowered: std::collections::BTreeMap<u32, usize> = std::collections::BTreeMap::new();
    for slot in &merged.import_lower_sites {
        for &(comp_idx, core_func) in &slot.sites {
            let Some(component) = components.get(comp_idx) else {
                continue;
            };
            let Some(realloc) = crate::resolver::core_lower_options(component)
                .remove(&core_func)
                .and_then(|o| o.realloc)
            else {
                continue;
            };
            let Ok(fused) =
                crate::component_wrap::resolve_source_realloc(component, comp_idx, merged, realloc)
            else {
                continue;
            };
            if already_exported.contains(&fused) || out.iter().any(|(_, f)| *f == fused) {
                continue;
            }
            lowered
                .entry(fused)
                .and_modify(|c| *c = (*c).min(comp_idx))
                .or_insert(comp_idx);
        }
    }
    name_all(lowered, &mut out);
    out
}

/// Build the manifest for a fused module.
///
/// `components` is the flattened component list (the one the merger worked
/// from), `merged` gives origin → fused index, and `output_bytes` is the
/// module as emitted — the only source for `core`.
pub fn build(
    components: &[ParsedComponent],
    merged: &MergedModule,
    output_bytes: &[u8],
    world: Option<&crate::world_exports::WorldPlan>,
) -> SignatureManifest {
    let emitted = emitted_exports(output_bytes);
    let mut exports = Vec::new();
    let mut omitted = Vec::new();

    for (comp_idx, component) in components.iter().enumerate() {
        let lifts = component.lift_info_by_core_func();
        for (core_func_index, (type_index, options)) in lifts {
            let Some((mut export_name, mod_idx, local_idx)) =
                locate_core_func(component, core_func_index)
            else {
                continue;
            };
            // Under `--exports world` only the lifts that implement the world
            // are described, and under the WORLD name: the fused module may
            // carry that function under another one, and another function
            // under this lift's core name.
            if let Some(plan) = world {
                match plan.lifts.get(&(comp_idx, core_func_index)) {
                    Some(world_name) => export_name = world_name.clone(),
                    None => continue,
                }
            }
            // The fused module keeps the lifted export's name.
            let Some(core) = emitted.funcs.get(&export_name).cloned() else {
                continue;
            };
            let Some(def) = component.get_type_definition(type_index) else {
                omitted.push(OmittedExport {
                    export: export_name,
                    reason: "the lift's function type does not resolve".to_string(),
                });
                continue;
            };
            let ComponentTypeKind::Function { params, results } = &def.kind else {
                continue;
            };

            let mut wit_params = Vec::with_capacity(params.len());
            let mut unresolved = None;
            for (name, ty) in params {
                match render_wit(component, ty) {
                    Some(rendered) => wit_params.push((name.clone(), rendered)),
                    None => {
                        unresolved = Some(format!("parameter `{name}` has an unresolvable type"));
                        break;
                    }
                }
            }
            if let Some(reason) = unresolved {
                omitted.push(OmittedExport {
                    export: export_name,
                    reason,
                });
                continue;
            }

            let result_ty = results.first().map(|(_, ty)| ty.clone());
            let wit_result = match &result_ty {
                Some(ty) => match render_wit(component, ty) {
                    Some(rendered) => Some(rendered),
                    None => {
                        omitted.push(OmittedExport {
                            export: export_name,
                            reason: "the result type does not resolve".to_string(),
                        });
                        continue;
                    }
                },
                None => None,
            };

            let flat_param_count = component.total_flat_params(params);
            let return_area = result_ty.as_ref().and_then(|ty| {
                // One flat result is returned directly; more go through the
                // return area the callee owns.
                (component.flat_count(ty) > 1).then(|| {
                    top_level_layout(component, ty).map(|layout| ReturnArea {
                        size: component.canonical_abi_element_size(ty),
                        align: component.canonical_abi_align(ty),
                        layout,
                    })
                })
            });
            // `Some(None)`: a return area exists but a field's type does not
            // resolve. Omit the export rather than describe it with a guessed
            // type, as for an unresolvable parameter or result (#393).
            let return_area = match return_area {
                Some(None) => {
                    omitted.push(OmittedExport {
                        export: export_name,
                        reason: "a return-area field type does not resolve".to_string(),
                    });
                    continue;
                }
                Some(Some(area)) => Some(area),
                None => None,
            };

            let needs = Needs {
                realloc: flat_param_count > MAX_FLAT_PARAMS
                    || params
                        .iter()
                        .any(|(_, ty)| needs_guest_allocation(component, ty)),
                memory: return_area.is_some()
                    || flat_param_count > MAX_FLAT_PARAMS
                    || params
                        .iter()
                        .any(|(_, ty)| needs_guest_allocation(component, ty)),
            };

            let realloc = options
                .realloc
                .and_then(|r| exported_name_of_core_func(component, comp_idx, merged, &emitted, r));
            let post_return = options
                .post_return
                .and_then(|p| exported_name_of_core_func(component, comp_idx, merged, &emitted, p));

            let _ = (mod_idx, local_idx);
            exports.push(ExportSignature {
                export: export_name,
                wit: WitSignature {
                    params: wit_params,
                    result: wit_result,
                },
                core,
                flat_param_count,
                needs,
                memory: needs
                    .memory
                    .then(|| {
                        options.memory.and_then(|m| {
                            exported_memory_name(component, comp_idx, merged, &emitted, m)
                        })
                    })
                    .flatten(),
                realloc,
                post_return,
                return_area,
            });
        }
    }

    exports.sort_by(|a, b| a.export.cmp(&b.export));
    omitted.sort_by(|a, b| a.export.cmp(&b.export));
    let (imports, omitted_imports) = build_imports(components, merged, output_bytes, &emitted);
    SignatureManifest {
        version: VERSION,
        exports,
        omitted,
        imports,
        omitted_imports,
    }
}

/// The type scope a lowered function's signature was declared in (SR-174).
#[derive(Debug, Clone, Copy)]
enum Scope {
    /// The component's own type index space (a bare `Func` import).
    Component,
    /// An imported instance type's local index space, keyed by the instance
    /// type's component type index. Its types were substituted when parsed;
    /// only handles keep a local index.
    Instance(u32),
}

/// What one `canon lower` site says about a fused import (SR-174). Every
/// site merged into one fused import must say exactly the same.
#[derive(Debug, Clone, PartialEq)]
struct LowerSite {
    interface: Option<String>,
    function: String,
    wit: WitSignature,
    flat_param_count: u32,
    flat_result_count: u32,
    retptr: bool,
    needs_memory: bool,
    needs_realloc: bool,
    async_: bool,
    callback: Option<String>,
}

/// The function a `canon lower` lowers: `(interface, function, params,
/// result, scope)`. `Err` says why meld cannot name or type it.
type LoweredFunction = (
    Option<String>,
    String,
    Vec<(String, ComponentValType)>,
    Option<ComponentValType>,
    Scope,
);

fn lowered_function(
    component: &ParsedComponent,
    func_index: u32,
) -> Result<LoweredFunction, String> {
    use crate::parser::{ComponentAliasEntry, ComponentFuncDef, ComponentInstanceDef};
    match component.component_func_defs.get(func_index as usize) {
        Some(ComponentFuncDef::Import(i)) => {
            let import = component
                .imports
                .get(*i)
                .ok_or_else(|| format!("component import {i} does not exist"))?;
            let wasmparser::ComponentTypeRef::Func(t) = import.ty else {
                return Err(format!("import `{}` is not a function", import.name));
            };
            let def = component.get_type_definition(t).ok_or_else(|| {
                format!(
                    "the function type of import `{}` does not resolve",
                    import.name
                )
            })?;
            let ComponentTypeKind::Function { params, results } = &def.kind else {
                return Err(format!("import `{}` has no function type", import.name));
            };
            if results.len() > 1 {
                return Err("the function has more than one result".to_string());
            }
            Ok((
                None,
                import.name.clone(),
                params.clone(),
                results.first().map(|(_, t)| t.clone()),
                Scope::Component,
            ))
        }
        Some(ComponentFuncDef::InstanceExportAlias(a)) => {
            let Some(ComponentAliasEntry::InstanceExport {
                instance_index,
                name,
                ..
            }) = component.component_aliases.get(*a)
            else {
                return Err("the lowered function's alias is not an instance export".to_string());
            };
            let Some(ComponentInstanceDef::Import(j)) =
                component.component_instance_def(*instance_index)
            else {
                return Err(format!(
                    "`{name}` belongs to an instance meld does not trace to an import \
                     (an instantiated or nested instance)"
                ));
            };
            let import = component
                .imports
                .get(*j)
                .ok_or_else(|| format!("component import {j} does not exist"))?;
            let wasmparser::ComponentTypeRef::Instance(ty_idx) = import.ty else {
                return Err(format!("import `{}` is not an instance", import.name));
            };
            match component.instance_type_funcs.get(&(ty_idx, name.clone())) {
                Some(Ok(f)) => Ok((
                    Some(import.name.clone()),
                    name.clone(),
                    f.params.clone(),
                    f.result.clone(),
                    Scope::Instance(ty_idx),
                )),
                Some(Err(why)) => Err(format!("`{name}` of `{}`: {why}", import.name)),
                None => Err(format!(
                    "the instance type of `{}` is not declared in this component, so the type \
                     of `{name}` is unknown",
                    import.name
                )),
            }
        }
        _ => Err("the lower does not lower an imported function".to_string()),
    }
}

/// The name of the resource a component-scope handle refers to: an imported
/// `(sub resource)` type, or one aliased out of an imported instance.
fn component_resource_name(component: &ParsedComponent, type_idx: u32) -> Option<String> {
    use crate::parser::{ComponentAliasEntry, ComponentTypeDef};
    let mut idx = type_idx;
    for _ in 0..=component.component_type_defs.len() {
        match component.component_type_defs.get(idx as usize)? {
            ComponentTypeDef::ExportAlias(t) if *t != idx => idx = *t,
            ComponentTypeDef::Import(i) => {
                let import = component.imports.get(*i)?;
                match import.ty {
                    wasmparser::ComponentTypeRef::Type(wasmparser::TypeBounds::SubResource) => {
                        return Some(import.name.clone());
                    }
                    wasmparser::ComponentTypeRef::Type(wasmparser::TypeBounds::Eq(t)) => idx = t,
                    _ => return None,
                }
            }
            ComponentTypeDef::InstanceExportAlias(a) => {
                return match component.component_aliases.get(*a)? {
                    ComponentAliasEntry::InstanceExport { name, .. } => Some(name.clone()),
                    _ => None,
                };
            }
            _ => return None,
        }
    }
    None
}

/// Canonical ABI flattened length of `ty` (`len(flatten_type(ty))`). `None`
/// when a type reference does not resolve or the count overflows.
fn flat_len(
    ty: &ComponentValType,
    resolve: &dyn Fn(u32) -> Option<ComponentValType>,
) -> Option<u32> {
    use ComponentValType as V;
    let sum = |ts: &mut dyn Iterator<Item = &ComponentValType>| -> Option<u32> {
        let mut acc = 0u32;
        for t in ts {
            acc = acc.checked_add(flat_len(t, resolve)?)?;
        }
        Some(acc)
    };
    let max = |ts: &mut dyn Iterator<Item = &ComponentValType>| -> Option<u32> {
        let mut acc = 0u32;
        for t in ts {
            acc = acc.max(flat_len(t, resolve)?);
        }
        Some(acc)
    };
    Some(match ty {
        V::Primitive(_) | V::Own(_) | V::Borrow(_) => 1,
        V::String | V::List(_) => 2,
        V::FixedSizeList(e, n) => flat_len(e, resolve)?.checked_mul(*n)?,
        V::Record(fields) => sum(&mut fields.iter().map(|(_, t)| t))?,
        V::Tuple(ts) => sum(&mut ts.iter())?,
        V::Flags(names) => (names.len() as u32).div_ceil(32),
        V::Variant(cases) => 1 + max(&mut cases.iter().filter_map(|(_, t)| t.as_ref()))?,
        V::Option(inner) => 1 + flat_len(inner, resolve)?,
        V::Result { ok, err } => 1 + max(&mut [ok, err].into_iter().filter_map(|t| t.as_deref()))?,
        V::Type(idx) => flat_len(&resolve(*idx)?, resolve)?,
    })
}

/// Does a value of `ty` hold a pointer into linear memory (a string or list
/// anywhere inside)? `None` when a type reference does not resolve.
fn carries_pointer(
    ty: &ComponentValType,
    resolve: &dyn Fn(u32) -> Option<ComponentValType>,
) -> Option<bool> {
    use ComponentValType as V;
    let any = |ts: &mut dyn Iterator<Item = &ComponentValType>| -> Option<bool> {
        let mut acc = false;
        for t in ts {
            acc |= carries_pointer(t, resolve)?;
        }
        Some(acc)
    };
    Some(match ty {
        V::String | V::List(_) => true,
        V::Primitive(_) | V::Own(_) | V::Borrow(_) | V::Flags(_) => false,
        V::FixedSizeList(e, _) | V::Option(e) => carries_pointer(e, resolve)?,
        V::Record(fields) => any(&mut fields.iter().map(|(_, t)| t))?,
        V::Tuple(ts) => any(&mut ts.iter())?,
        V::Variant(cases) => any(&mut cases.iter().filter_map(|(_, t)| t.as_ref()))?,
        V::Result { ok, err } => any(&mut [ok, err].into_iter().filter_map(|t| t.as_deref()))?,
        V::Type(idx) => carries_pointer(&resolve(*idx)?, resolve)?,
    })
}

/// Describe one `canon lower` site of a residual import (SR-174).
fn describe_lower_site(
    components: &[ParsedComponent],
    merged: &MergedModule,
    emitted: &EmittedExports,
    comp_idx: usize,
    core_func: u32,
) -> Result<LowerSite, String> {
    let component = components
        .get(comp_idx)
        .ok_or_else(|| format!("names unknown component {comp_idx}"))?;
    let (func_index, options) = crate::resolver::core_lower_entries(component)
        .remove(&core_func)
        .ok_or_else(|| format!("core function {core_func} is not a canon lower"))?;
    if !options.unmodeled.is_empty() {
        return Err(format!(
            "the lower uses canonical options meld does not model: {}",
            options.unmodeled.join(", ")
        ));
    }
    if options.post_return.is_some() {
        return Err("the lower names a post-return, which meld does not model".to_string());
    }
    let (interface, function, params, result, scope) = lowered_function(component, func_index)?;

    // A handle's resource is named in the scope the signature was declared
    // in; an instance type's value types were substituted when parsed, so a
    // `Type` reference left in one would be a local index and must not be
    // resolved against the component.
    let resolve = |idx: u32| match scope {
        Scope::Component => component.resolve_defined_val_type(idx),
        Scope::Instance(_) => None,
    };
    let resource = |idx: u32| match scope {
        Scope::Component => component_resource_name(component, idx),
        Scope::Instance(ty_idx) => component
            .instance_type_resources
            .get(&(ty_idx, idx))
            .cloned(),
    };

    let mut wit_params = Vec::with_capacity(params.len());
    for (name, ty) in &params {
        let rendered = render_wit_in(ty, &resolve, &resource).ok_or_else(|| {
            format!("parameter `{name}` has a type or handle that does not resolve")
        })?;
        wit_params.push((name.clone(), rendered));
    }
    let wit_result = match &result {
        Some(ty) => Some(
            render_wit_in(ty, &resolve, &resource)
                .ok_or("the result has a type or handle that does not resolve")?,
        ),
        None => None,
    };

    let unresolved = || "a type does not resolve, so the flattened shape is unknown".to_string();
    let mut flat_param_count = 0u32;
    let mut params_carry = false;
    for (_, ty) in &params {
        flat_param_count = flat_param_count
            .checked_add(flat_len(ty, &resolve).ok_or_else(unresolved)?)
            .ok_or_else(unresolved)?;
        params_carry |= carries_pointer(ty, &resolve).ok_or_else(unresolved)?;
    }
    let (flat_result_count, result_carries) = match &result {
        Some(ty) => (
            flat_len(ty, &resolve).ok_or_else(unresolved)?,
            carries_pointer(ty, &resolve).ok_or_else(unresolved)?,
        ),
        None => (0, false),
    };

    // `flatten_functype(ft, 'lower')`.
    let (params_via_pointer, retptr) = if options.async_ {
        (
            flat_param_count > MAX_FLAT_ASYNC_PARAMS,
            flat_result_count > 0,
        )
    } else {
        (
            flat_param_count > MAX_FLAT_PARAMS,
            flat_result_count > MAX_FLAT_RESULTS,
        )
    };

    let callback = match options.callback {
        Some(cb) => Some(
            exported_name_of_core_func(component, comp_idx, merged, emitted, cb)
                .ok_or("the lower's callback is not exported by the fused module")?,
        ),
        None => None,
    };

    Ok(LowerSite {
        interface,
        function,
        wit: WitSignature {
            params: wit_params,
            result: wit_result,
        },
        flat_param_count,
        flat_result_count,
        retptr,
        needs_memory: params_via_pointer || retptr || params_carry || result_carries,
        needs_realloc: result_carries,
        async_: options.async_,
        callback,
    })
}

/// Describe one residual function import, or say why not (SR-174).
fn describe_import(
    components: &[ParsedComponent],
    merged: &MergedModule,
    emitted: &EmittedExports,
    entry: &crate::import_map::ImportMapEntry,
    slot: &crate::merger::LowerSlot,
) -> Result<ImportSignature, String> {
    use crate::import_map::LowerOption;
    // One resolution: the `--emit-import-map` entry for this very import.
    let memory = match &entry.memory {
        LowerOption::Present(m) => Some(m.export.clone().ok_or_else(|| {
            format!(
                "the lower's memory (fused memory {}) is not exported by the fused module",
                m.index
            )
        })?),
        LowerOption::Absent => None,
        LowerOption::Unknown(why) => return Err(format!("its memory is unknown: {why}")),
    };
    let realloc = match &entry.realloc {
        LowerOption::Present(r) => Some(r.export.clone().ok_or_else(|| {
            format!(
                "the lower's allocator (fused function {}) is not exported by the fused module",
                r.func
            )
        })?),
        LowerOption::Absent => None,
        LowerOption::Unknown(why) => return Err(format!("its allocator is unknown: {why}")),
    };
    let string_encoding = match &entry.encoding {
        LowerOption::Present(e) => Some(e.to_string()),
        LowerOption::Absent => None,
        LowerOption::Unknown(why) => return Err(format!("its string encoding is unknown: {why}")),
    };

    let mut agreed: Option<LowerSite> = None;
    for &(comp_idx, core_func) in &slot.sites {
        let site = describe_lower_site(components, merged, emitted, comp_idx, core_func)
            .map_err(|why| format!("the lower in component {comp_idx}: {why}"))?;
        match &agreed {
            None => agreed = Some(site),
            Some(prev) if *prev == site => {}
            Some(prev) => {
                return Err(format!(
                    "the lowers merged into this import disagree ({}::{} vs {}::{}, or their \
                     signatures or options differ)",
                    prev.interface.as_deref().unwrap_or("-"),
                    prev.function,
                    site.interface.as_deref().unwrap_or("-"),
                    site.function
                ));
            }
        }
    }
    let site = agreed.ok_or("no canon lower was traced for this import")?;
    if site.needs_memory && memory.is_none() {
        return Err("its signature needs a memory and the lower names none".to_string());
    }
    if site.needs_realloc && realloc.is_none() {
        return Err(
            "it returns a string or list and the lower names no allocator to place it with"
                .to_string(),
        );
    }

    let (module, field, core) = emitted
        .func_imports
        .get(entry.index as usize)
        .ok_or("the emitted import section has no such function import")?;
    if *module != entry.module || *field != entry.name {
        return Err("the emitted import section does not line up with the import map".to_string());
    }
    let core = core
        .clone()
        .ok_or("its type index is outside the emitted type section")?;

    Ok(ImportSignature {
        module: module.clone(),
        field: field.clone(),
        interface: site.interface,
        function: site.function,
        wit: site.wit,
        core,
        flat_param_count: site.flat_param_count,
        flat_result_count: site.flat_result_count,
        retptr: site.retptr,
        memory,
        string_encoding,
        realloc,
        async_: site.async_,
        callback: site.callback,
    })
}

/// SR-174: the `imports` and `omitted_imports` of the manifest, in the
/// emitted import section's order.
///
/// Not listed at all: imports that are not a component function lower —
/// resource intrinsics, canonical built-ins, cooperative-thread built-ins, and
/// imports meld synthesized with no lower behind them.
fn build_imports(
    components: &[ParsedComponent],
    merged: &MergedModule,
    output_bytes: &[u8],
    emitted: &EmittedExports,
) -> (Vec<ImportSignature>, Vec<OmittedImport>) {
    let map = crate::import_map::build_import_map(components, merged, output_bytes, None);
    let mut imports = Vec::new();
    let mut omitted = Vec::new();
    for entry in &map {
        if crate::thread_builtins::is_builtin_import(&entry.module, &entry.name)
            || entry.resource.is_some()
            || entry.builtin.is_some()
        {
            continue;
        }
        let slot = merged.import_lower_sites.get(entry.index as usize);
        let described = match slot {
            // A synthesized import: no lower was ever involved.
            Some(s) if s.sites.is_empty() && s.untraced.is_empty() => continue,
            Some(s) => describe_import(components, merged, emitted, entry, s),
            None => Err("no lower was recorded for this import".to_string()),
        };
        match described {
            Ok(sig) => imports.push(sig),
            Err(reason) => omitted.push(OmittedImport {
                module: entry.module.clone(),
                field: entry.name.clone(),
                reason,
            }),
        }
    }
    (imports, omitted)
}

/// The module export name, module index and module-local index of a
/// component-level core function.
pub(crate) fn locate_core_func(
    component: &ParsedComponent,
    core_func_index: u32,
) -> Option<(String, usize, u32)> {
    let sources = crate::resolver::core_func_sources(component);
    let (mod_idx, export_name) = sources.get(&core_func_index)?.clone();
    let local_idx = component
        .core_modules
        .get(mod_idx)?
        .exports
        .iter()
        .find(|e| e.name == export_name)
        .map(|e| e.index)?;
    Some((export_name, mod_idx, local_idx))
}

/// Resolve a component-level core function to the name the fused module
/// exports it under, **through fusion** — never by matching a likely name.
fn exported_name_of_core_func(
    component: &ParsedComponent,
    comp_idx: usize,
    merged: &MergedModule,
    emitted: &EmittedExports,
    core_func_index: u32,
) -> Option<String> {
    let (_, mod_idx, local_idx) = locate_core_func(component, core_func_index)?;
    let _ = component;
    let fused_idx = fused_index_of(merged, (comp_idx, mod_idx, local_idx))?;
    emitted
        .func_indices
        .iter()
        .find(|(_, idx)| **idx == fused_idx)
        .map(|(name, _)| name.clone())
}

/// Resolve the memory an export's lift names to the name the fused module
/// exports it under. A multi-memory fusion exports one per input component, so
/// naming the first would send a host's arguments into another component's
/// memory — the guess this manifest exists to remove. `None` when it cannot be
/// resolved.
fn exported_memory_name(
    component: &ParsedComponent,
    comp_idx: usize,
    merged: &MergedModule,
    emitted: &EmittedExports,
    core_memory_index: u32,
) -> Option<String> {
    let sources = crate::resolver::core_memory_sources(component);
    let (mod_idx, export_name) = sources.get(&core_memory_index)?.clone();
    let local_idx = component
        .core_modules
        .get(mod_idx)?
        .exports
        .iter()
        .find(|e| e.name == export_name)
        .map(|e| e.index)?;
    let fused_idx = *merged
        .memory_index_map
        .get(&(comp_idx, mod_idx, local_idx))?;
    emitted
        .memories
        .iter()
        .find(|(_, idx)| **idx == fused_idx)
        .map(|(name, _)| name.clone())
}

/// Top-level `(offset, field, size, type)` of a value stored in memory.
/// `None` when a field's type does not resolve.
fn top_level_layout(
    component: &ParsedComponent,
    ty: &ComponentValType,
) -> Option<Vec<LayoutEntry>> {
    let resolved = resolve_alias(component, ty);
    Some(match resolved.as_ref().unwrap_or(ty) {
        ComponentValType::Record(fields) => {
            let mut out = Vec::with_capacity(fields.len());
            let mut offset = 0u32;
            for (name, field_ty) in fields {
                let align = component.canonical_abi_align(field_ty);
                offset = align_to(offset, align);
                let size = component.canonical_abi_element_size(field_ty);
                out.push(LayoutEntry {
                    offset,
                    field: name.clone(),
                    size,
                    ty: layout_type_name(component, field_ty)?.to_string(),
                });
                offset = offset.saturating_add(size);
            }
            out
        }
        other => vec![LayoutEntry {
            offset: 0,
            field: "value".to_string(),
            size: component.canonical_abi_element_size(other),
            ty: layout_type_name(component, other)?.to_string(),
        }],
    })
}

/// The `type` of a layout entry: a scalar's WIT name, or a compound's kind,
/// looking through type aliases. `None` when an alias does not resolve.
///
/// An `enum` reaches meld as a payload-less `variant`, so it is named
/// `variant`: that is the layout it has (a discriminant), and naming it `enum`
/// would assert a distinction the parsed component does not record.
fn layout_type_name(component: &ParsedComponent, ty: &ComponentValType) -> Option<&'static str> {
    let resolved = resolve_alias(component, ty);
    Some(match resolved.as_ref().unwrap_or(ty) {
        ComponentValType::Primitive(p) => render_primitive(p),
        ComponentValType::String => "string",
        ComponentValType::List(_) => "list",
        ComponentValType::FixedSizeList(..) => "fixed-size-list",
        ComponentValType::Record(_) => "record",
        ComponentValType::Flags(_) => "flags",
        ComponentValType::Variant(_) => "variant",
        ComponentValType::Tuple(_) => "tuple",
        ComponentValType::Option(_) => "option",
        ComponentValType::Result { .. } => "result",
        ComponentValType::Own(_) => "own",
        ComponentValType::Borrow(_) => "borrow",
        ComponentValType::Type(_) => return None,
    })
}

fn resolve_alias(component: &ParsedComponent, ty: &ComponentValType) -> Option<ComponentValType> {
    match ty {
        ComponentValType::Type(idx) => {
            let inner = component.resolve_defined_val_type(*idx)?;
            Some(resolve_alias(component, &inner).unwrap_or(inner))
        }
        _ => None,
    }
}

fn align_to(offset: u32, align: u32) -> u32 {
    if align <= 1 {
        return offset;
    }
    offset.div_ceil(align) * align
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::PrimitiveValType as P;

    fn empty_component() -> ParsedComponent {
        ParsedComponent {
            name: None,
            core_modules: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
            types: Vec::new(),
            instances: Vec::new(),
            canonical_functions: Vec::new(),
            sub_components: Vec::new(),
            instance_type_exports: Default::default(),
            instance_type_p3: Default::default(),
            instance_type_funcs: Default::default(),
            instance_type_resources: Default::default(),
            component_aliases: Vec::new(),
            component_instances: Vec::new(),
            core_entity_order: Vec::new(),
            component_func_defs: Vec::new(),
            component_instance_defs: Vec::new(),
            instance_export_slots: Vec::new(),
            enum_types: Default::default(),
            component_type_defs: Vec::new(),
            original_size: 0,
            original_hash: String::new(),
            depth_0_sections: Vec::new(),
            p3_async_features: Vec::new(),
            p3_elements: Default::default(),
        }
    }

    /// #469: kiln's `observer#read-state` shape mixes a `u32` with `f32`s of
    /// the same size, so offset and size alone cannot say which is which.
    /// Each entry must carry its type, and a compound field its kind.
    // rivet: verifies SR-94
    #[test]
    fn each_layout_entry_carries_its_type() {
        let c = empty_component();
        let ty = ComponentValType::Record(vec![
            ("tick-head".to_string(), ComponentValType::Primitive(P::U32)),
            ("qw".to_string(), ComponentValType::Primitive(P::F32)),
            ("ok".to_string(), ComponentValType::Primitive(P::Bool)),
            ("label".to_string(), ComponentValType::String),
            (
                "pos".to_string(),
                ComponentValType::Record(vec![
                    ("x".to_string(), ComponentValType::Primitive(P::F64)),
                    ("y".to_string(), ComponentValType::Primitive(P::F64)),
                ]),
            ),
        ]);
        let layout = top_level_layout(&c, &ty).expect("every field resolves");
        let got: Vec<_> = layout
            .iter()
            .map(|l| (l.offset, l.field.as_str(), l.size, l.ty.as_str()))
            .collect();
        assert_eq!(
            got,
            vec![
                (0, "tick-head", 4, "u32"),
                (4, "qw", 4, "f32"),
                (8, "ok", 1, "bool"),
                (12, "label", 8, "string"),
                (24, "pos", 16, "record"),
            ]
        );
    }

    #[test]
    fn the_type_is_serialized_as_type() {
        let entry = LayoutEntry {
            offset: 4,
            field: "qw".to_string(),
            size: 4,
            ty: "f32".to_string(),
        };
        let json = serde_json::to_value(&entry).expect("serializes");
        assert_eq!(json["type"], "f32", "kiln reads the key `type`: {json}");
        assert!(
            json.get("ty").is_none(),
            "the Rust field name must not leak: {json}"
        );
    }

    /// A field whose type does not resolve yields no layout, so the caller
    /// omits the export rather than describing it with a guessed type.
    #[test]
    fn an_unresolvable_field_type_yields_no_layout() {
        let c = empty_component();
        let ty = ComponentValType::Record(vec![
            ("a".to_string(), ComponentValType::Primitive(P::U32)),
            ("b".to_string(), ComponentValType::Type(999)),
        ]);
        assert!(top_level_layout(&c, &ty).is_none());
    }
}
