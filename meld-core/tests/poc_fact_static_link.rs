//! ADR-11 proof of concept: can wasmtime's FACT adapters be fused statically?
//!
//! This does NOT use meld's parser, resolver, merger or adapters. It takes a
//! component, lets wasmtime-environ translate it (which makes FACT emit its
//! adapter modules), and links the source modules, the FACT modules and a few
//! small wasm helpers into ONE core module with no imports. The helpers stand
//! in for what FACT expects its host to provide: string transcoders, hostcall
//! fuel, traps and the per-instance `may_leave` flag.
//!
//! The `abi_diff` fixtures then compare three runs: unfused on wasmtime (the
//! reference), this link, and meld.
//!
//! Scope: synchronous calls, 32-bit memories, no resources, no host imports.
//! Anything else is an `Err` naming what is missing, never a guess.
//!
//! Test-only, as ADR-8 requires: nothing here reaches meld's output.

#[path = "support/abi_fixture.rs"]
mod abi_fixture;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

use abi_fixture::Run;
use meld_core::MemoryStrategy;
use wasm_encoder::reencode::{self, Reencode};
use wasmparser::{ExternalKind, Parser, Payload, TypeRef};
use wasmtime_environ::component::{
    ComponentTranslation, ComponentTypesBuilder, CoreDef, Export, ExportItem, FixedEncoding,
    GlobalInitializer, InstantiateModule, Trampoline, Transcode, Translator,
};
use wasmtime_environ::prelude::TryClone;
use wasmtime_environ::wasmparser::{Validator, WasmFeatures};
use wasmtime_environ::{
    EntityIndex, ModuleTranslation, PrimaryMap, ScopeVec, StaticModuleIndex, Tunables,
};

type Modules<'a> = PrimaryMap<StaticModuleIndex, ModuleTranslation<'a>>;

// ---------------------------------------------------------------------------
// A minimal static linker: instances in, one core module out.
// ---------------------------------------------------------------------------

/// Module-local index -> index in the linked module, for one instance.
#[derive(Default, Clone)]
struct Maps {
    types: Vec<u32>,
    funcs: Vec<u32>,
    tables: Vec<u32>,
    memories: Vec<u32>,
    globals: Vec<u32>,
    elems: u32,
    datas: u32,
}

impl Reencode for Maps {
    type Error = std::convert::Infallible;
    fn type_index(&mut self, i: u32) -> Result<u32, reencode::Error> {
        Ok(self.types[i as usize])
    }
    fn function_index(&mut self, i: u32) -> Result<u32, reencode::Error> {
        Ok(self.funcs[i as usize])
    }
    fn table_index(&mut self, i: u32) -> Result<u32, reencode::Error> {
        Ok(self.tables[i as usize])
    }
    fn memory_index(&mut self, i: u32) -> Result<u32, reencode::Error> {
        Ok(self.memories[i as usize])
    }
    fn global_index(&mut self, i: u32) -> Result<u32, reencode::Error> {
        Ok(self.globals[i as usize])
    }
    fn element_index(&mut self, i: u32) -> Result<u32, reencode::Error> {
        Ok(self.elems + i)
    }
    fn data_index(&mut self, i: u32) -> Result<u32, reencode::Error> {
        Ok(self.datas + i)
    }
}

#[derive(Default)]
struct Linker {
    types: wasm_encoder::TypeSection,
    funcs: wasm_encoder::FunctionSection,
    tables: wasm_encoder::TableSection,
    memories: wasm_encoder::MemorySection,
    globals: wasm_encoder::GlobalSection,
    elems: wasm_encoder::ElementSection,
    code: wasm_encoder::CodeSection,
    data: wasm_encoder::DataSection,
    n_types: u32,
}

impl Linker {
    /// Append one instance of `wasm`, its imports bound to `args` (indices in
    /// the linked module, in import order).
    fn add(&mut self, wasm: &[u8], args: &[u32]) -> Result<Maps, String> {
        let err = |e: &dyn std::fmt::Display| format!("link: {e}");
        let mut m = Maps {
            elems: self.elems.len(),
            datas: self.data.len(),
            ..Maps::default()
        };
        let payloads: Vec<Payload> = Parser::new(0)
            .parse_all(wasm)
            .collect::<Result<_, _>>()
            .map_err(|e| err(&e))?;

        // Number everything first: bodies and segments refer forwards.
        let mut args = args.iter();
        let extend = |v: &mut Vec<u32>, base: u32, n: u32| v.extend((0..n).map(|i| base + i));
        for p in &payloads {
            match p {
                Payload::TypeSection(r) => {
                    for group in r.clone() {
                        let n = group.map_err(|e| err(&e))?.types().count() as u32;
                        extend(&mut m.types, self.n_types, n);
                        self.n_types += n;
                    }
                }
                Payload::ImportSection(r) => {
                    for import in r.clone().into_imports() {
                        let to = *args.next().ok_or("link: fewer args than imports")?;
                        match import.map_err(|e| err(&e))?.ty {
                            TypeRef::Func(_) | TypeRef::FuncExact(_) => m.funcs.push(to),
                            TypeRef::Table(_) => m.tables.push(to),
                            TypeRef::Memory(_) => m.memories.push(to),
                            TypeRef::Global(_) => m.globals.push(to),
                            TypeRef::Tag(_) => return Err("unsupported: tags".into()),
                        }
                    }
                }
                Payload::FunctionSection(r) => {
                    extend(&mut m.funcs, self.funcs.len(), r.count());
                }
                Payload::TableSection(r) => extend(&mut m.tables, self.tables.len(), r.count()),
                Payload::MemorySection(r) => {
                    extend(&mut m.memories, self.memories.len(), r.count());
                }
                Payload::GlobalSection(r) => {
                    extend(&mut m.globals, self.globals.len(), r.count());
                }
                Payload::TagSection(_) => return Err("unsupported: tags".into()),
                Payload::StartSection { .. } => return Err("unsupported: start function".into()),
                _ => {}
            }
        }

        for p in payloads {
            match p {
                Payload::TypeSection(r) => m.parse_type_section(&mut self.types, r),
                Payload::FunctionSection(r) => m.parse_function_section(&mut self.funcs, r),
                Payload::TableSection(r) => m.parse_table_section(&mut self.tables, r),
                Payload::MemorySection(r) => m.parse_memory_section(&mut self.memories, r),
                Payload::GlobalSection(r) => m.parse_global_section(&mut self.globals, r),
                Payload::ElementSection(r) => m.parse_element_section(&mut self.elems, r),
                Payload::DataSection(r) => m.parse_data_section(&mut self.data, r),
                Payload::CodeSectionEntry(b) => m.parse_function_body(&mut self.code, b),
                _ => Ok(()),
            }
            .map_err(|e| err(&e))?;
        }
        Ok(m)
    }

    /// Append a helper written in WAT and return what it exports.
    fn add_helper(&mut self, wat: &str, args: &[u32]) -> Result<u32, String> {
        let wasm = wat::parse_str(wat).map_err(|e| format!("helper: {e}"))?;
        let maps = self.add(&wasm, args)?;
        for p in Parser::new(0).parse_all(&wasm) {
            if let Ok(Payload::ExportSection(r)) = p {
                let e = r.into_iter().next().unwrap().unwrap();
                return Ok(match e.kind {
                    ExternalKind::Global => maps.globals[e.index as usize],
                    _ => maps.funcs[e.index as usize],
                });
            }
        }
        Err("helper: no export".into())
    }

    fn finish(self, run: u32) -> Vec<u8> {
        let mut exports = wasm_encoder::ExportSection::new();
        exports.export("run", wasm_encoder::ExportKind::Func, run);
        let data_count = wasm_encoder::DataCountSection {
            count: self.data.len(),
        };
        let mut out = wasm_encoder::Module::new();
        out.section(&self.types)
            .section(&self.funcs)
            .section(&self.tables)
            .section(&self.memories)
            .section(&self.globals)
            .section(&exports)
            .section(&self.elems)
            .section(&data_count)
            .section(&self.code)
            .section(&self.data);
        out.finish()
    }
}

// ---------------------------------------------------------------------------
// The host side of FACT, as wasm.
// ---------------------------------------------------------------------------

/// `$s` is the source memory, `$d` the destination. Decoders trap on invalid
/// input, as wasmtime's host transcoders do.
const TRANSCODE_PRELUDE: &str = r#"
  (import "m" "from" (memory $s 0))
  (import "m" "to" (memory $d 0))
  ;; decode at $p: (code point, next address)
  (func $dec_latin1 (param $p i32) (param $end i32) (result i32 i32)
    (i32.load8_u $s (local.get $p)) (i32.add (local.get $p) (i32.const 1)))
  (func $dec_utf8 (param $p i32) (param $end i32) (result i32 i32)
    (local $b i32) (local $n i32) (local $cp i32) (local $min i32)
    (local.set $b (i32.load8_u $s (local.get $p)))
    (local.set $p (i32.add (local.get $p) (i32.const 1)))
    (if (i32.lt_u (local.get $b) (i32.const 0x80))
      (then (return (local.get $b) (local.get $p))))
    (if (i32.eq (i32.and (local.get $b) (i32.const 0xe0)) (i32.const 0xc0))
      (then (local.set $n (i32.const 1)) (local.set $min (i32.const 0x80))
            (local.set $cp (i32.and (local.get $b) (i32.const 0x1f))))
      (else (if (i32.eq (i32.and (local.get $b) (i32.const 0xf0)) (i32.const 0xe0))
        (then (local.set $n (i32.const 2)) (local.set $min (i32.const 0x800))
              (local.set $cp (i32.and (local.get $b) (i32.const 0x0f))))
        (else (if (i32.eq (i32.and (local.get $b) (i32.const 0xf8)) (i32.const 0xf0))
          (then (local.set $n (i32.const 3)) (local.set $min (i32.const 0x10000))
                (local.set $cp (i32.and (local.get $b) (i32.const 0x07))))
          (else unreachable))))))
    (loop $l
      (if (i32.ge_u (local.get $p) (local.get $end)) (then unreachable))
      (local.set $b (i32.load8_u $s (local.get $p)))
      (if (i32.ne (i32.and (local.get $b) (i32.const 0xc0)) (i32.const 0x80)) (then unreachable))
      (local.set $cp (i32.or (i32.shl (local.get $cp) (i32.const 6))
                             (i32.and (local.get $b) (i32.const 0x3f))))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (br_if $l (local.tee $n (i32.sub (local.get $n) (i32.const 1)))))
    (if (i32.or (i32.or (i32.lt_u (local.get $cp) (local.get $min))
                        (i32.gt_u (local.get $cp) (i32.const 0x10ffff)))
                (i32.eq (i32.and (local.get $cp) (i32.const 0xfffff800)) (i32.const 0xd800)))
      (then unreachable))
    (local.get $cp) (local.get $p))
  (func $dec_utf16 (param $p i32) (param $end i32) (result i32 i32)
    (local $u i32) (local $v i32)
    (local.set $u (i32.load16_u $s (local.get $p)))
    (local.set $p (i32.add (local.get $p) (i32.const 2)))
    (if (i32.ne (i32.and (local.get $u) (i32.const 0xf800)) (i32.const 0xd800))
      (then (return (local.get $u) (local.get $p))))
    (if (i32.or (i32.ge_u (local.get $u) (i32.const 0xdc00))
                (i32.ge_u (local.get $p) (local.get $end))) (then unreachable))
    (local.set $v (i32.load16_u $s (local.get $p)))
    (if (i32.ne (i32.and (local.get $v) (i32.const 0xfc00)) (i32.const 0xdc00)) (then unreachable))
    (i32.add (i32.const 0x10000)
      (i32.or (i32.shl (i32.and (local.get $u) (i32.const 0x3ff)) (i32.const 10))
              (i32.and (local.get $v) (i32.const 0x3ff))))
    (i32.add (local.get $p) (i32.const 2)))
  ;; encode at $p: next address
  (func $enc_latin1 (param $p i32) (param $cp i32) (result i32)
    (i32.store8 $d (local.get $p) (local.get $cp)) (i32.add (local.get $p) (i32.const 1)))
  (func $enc_utf16 (param $p i32) (param $cp i32) (result i32)
    (if (i32.lt_u (local.get $cp) (i32.const 0x10000))
      (then (i32.store16 $d (local.get $p) (local.get $cp))
            (return (i32.add (local.get $p) (i32.const 2)))))
    (local.set $cp (i32.sub (local.get $cp) (i32.const 0x10000)))
    (i32.store16 $d (local.get $p)
      (i32.or (i32.const 0xd800) (i32.shr_u (local.get $cp) (i32.const 10))))
    (i32.store16 $d offset=2 (local.get $p)
      (i32.or (i32.const 0xdc00) (i32.and (local.get $cp) (i32.const 0x3ff))))
    (i32.add (local.get $p) (i32.const 4)))
  (func $len_utf8 (param $cp i32) (result i32)
    (i32.add (i32.add (i32.const 1) (i32.ge_u (local.get $cp) (i32.const 0x80)))
             (i32.add (i32.ge_u (local.get $cp) (i32.const 0x800))
                      (i32.ge_u (local.get $cp) (i32.const 0x10000)))))
  (func $enc_utf8 (param $p i32) (param $cp i32) (result i32)
    (local $n i32) (local $i i32)
    (local.set $i (local.tee $n (call $len_utf8 (local.get $cp))))
    (if (i32.eq (local.get $n) (i32.const 1))
      (then (i32.store8 $d (local.get $p) (local.get $cp))
            (return (i32.add (local.get $p) (i32.const 1)))))
    (loop $l
      (local.set $i (i32.sub (local.get $i) (i32.const 1)))
      (i32.store8 $d (i32.add (local.get $p) (local.get $i))
        (i32.or (i32.const 0x80) (i32.and (local.get $cp) (i32.const 0x3f))))
      (local.set $cp (i32.shr_u (local.get $cp) (i32.const 6)))
      (br_if $l (i32.gt_u (local.get $i) (i32.const 1))))
    (i32.store8 $d (local.get $p)
      (i32.or (local.get $cp)
        (i32.and (i32.const 0xff) (i32.shr_u (i32.const 0xf00) (local.get $n)))))
    (i32.add (local.get $p) (local.get $n)))
"#;

/// The helper for one transcoding operation, with the signature
/// `fact/transcode.rs` gives it.
fn transcoder_wat(op: Transcode) -> String {
    // Transcode all of [src, src + len units) to dst; leaves the end of dst.
    let all = |dec: &str, enc: &str, shift: u32| {
        format!(
            r#"(func $all (param $p i32) (param $len i32) (param $q i32) (result i32)
                 (local $end i32) (local $cp i32)
                 (local.set $end (i32.add (local.get $p) (i32.shl (local.get $len) (i32.const {shift}))))
                 (block $done (loop $l
                   (br_if $done (i32.ge_u (local.get $p) (local.get $end)))
                   (call $dec_{dec} (local.get $p) (local.get $end))
                   (local.set $p) (local.set $cp)
                   (local.set $q (call $enc_{enc} (local.get $q) (local.get $cp)))
                   (br $l)))
                 (local.get $q))"#
        )
    };
    let copy = |dec: &str, enc: &str, shift| {
        all(dec, enc, shift)
            + r#"(func (export "f") (param i32 i32 i32)
                 (drop (call $all (local.get 0) (local.get 1) (local.get 2))))"#
    };
    // Stop at the first code point that does not fit latin1.
    let to_latin1 = |dec: &str, shift: u32| {
        format!(
            r#"(func (export "f") (param $src i32) (param $len i32) (param $dst i32) (result i32 i32)
                 (local $p i32) (local $q i32) (local $end i32) (local $next i32) (local $cp i32)
                 (local.set $p (local.get $src)) (local.set $q (local.get $dst))
                 (local.set $end (i32.add (local.get $p) (i32.shl (local.get $len) (i32.const {shift}))))
                 (block $done (loop $l
                   (br_if $done (i32.ge_u (local.get $p) (local.get $end)))
                   (call $dec_{dec} (local.get $p) (local.get $end))
                   (local.set $next) (local.set $cp)
                   (br_if $done (i32.gt_u (local.get $cp) (i32.const 0xff)))
                   (local.set $q (call $enc_latin1 (local.get $q) (local.get $cp)))
                   (local.set $p (local.get $next))
                   (br $l)))
                 (i32.shr_u (i32.sub (local.get $p) (local.get $src)) (i32.const {shift}))
                 (i32.sub (local.get $q) (local.get $dst)))"#
        )
    };
    // Stop when dst is full or, on the first pass, at the first non-ASCII.
    let to_utf8 = |dec: &str, shift: u32| {
        format!(
            r#"(func (export "f") (param $src i32) (param $len i32) (param $dst i32) (param $cap i32)
                   (param $first i32) (result i32 i32)
                 (local $p i32) (local $q i32) (local $end i32) (local $next i32) (local $cp i32)
                 (local.set $p (local.get $src)) (local.set $q (local.get $dst))
                 (local.set $end (i32.add (local.get $p) (i32.shl (local.get $len) (i32.const {shift}))))
                 (block $done (loop $l
                   (br_if $done (i32.ge_u (local.get $p) (local.get $end)))
                   (call $dec_{dec} (local.get $p) (local.get $end))
                   (local.set $next) (local.set $cp)
                   (br_if $done (i32.and (local.get $first) (i32.ge_u (local.get $cp) (i32.const 0x80))))
                   (br_if $done (i32.gt_u
                     (i32.add (i32.sub (local.get $q) (local.get $dst)) (call $len_utf8 (local.get $cp)))
                     (local.get $cap)))
                   (local.set $q (call $enc_utf8 (local.get $q) (local.get $cp)))
                   (local.set $p (local.get $next))
                   (br $l)))
                 (i32.shr_u (i32.sub (local.get $p) (local.get $src)) (i32.const {shift}))
                 (i32.sub (local.get $q) (local.get $dst)))"#
        )
    };
    // Widen the latin1 bytes already in dst, then append the rest as utf16.
    let to_compact = |dec: &str, shift: u32| {
        all(dec, "utf16", shift)
            + r#"(func (export "f") (param $src i32) (param $len i32) (param $dst i32) (param $cap i32)
                   (param $sofar i32) (result i32)
                 (local $i i32)
                 (local.set $i (local.get $sofar))
                 (block $done (loop $l
                   (br_if $done (i32.eqz (local.get $i)))
                   (local.set $i (i32.sub (local.get $i) (i32.const 1)))
                   (i32.store16 $d
                     (i32.add (local.get $dst) (i32.shl (local.get $i) (i32.const 1)))
                     (i32.load8_u $d (i32.add (local.get $dst) (local.get $i))))
                   (br $l)))
                 (i32.shr_u (i32.sub
                   (call $all (local.get $src) (local.get $len)
                     (i32.add (local.get $dst) (i32.shl (local.get $sofar) (i32.const 1))))
                   (local.get $dst)) (i32.const 1)))"#
    };
    let body = match op {
        Transcode::Copy(FixedEncoding::Utf8) => copy("utf8", "utf8", 0),
        Transcode::Copy(FixedEncoding::Utf16) => copy("utf16", "utf16", 1),
        Transcode::Copy(FixedEncoding::Latin1) => copy("latin1", "latin1", 0),
        Transcode::Latin1ToUtf16 => copy("latin1", "utf16", 0),
        Transcode::Utf8ToUtf16 => {
            all("utf8", "utf16", 0)
                + r#"(func (export "f") (param i32 i32 i32) (result i32)
                     (i32.shr_u (i32.sub (call $all (local.get 0) (local.get 1) (local.get 2))
                                         (local.get 2)) (i32.const 1)))"#
        }
        Transcode::Utf8ToLatin1 => to_latin1("utf8", 0),
        Transcode::Utf16ToLatin1 => to_latin1("utf16", 1),
        Transcode::Latin1ToUtf8 => to_utf8("latin1", 0),
        Transcode::Utf16ToUtf8 => to_utf8("utf16", 1),
        Transcode::Utf8ToCompactUtf16 => to_compact("utf8", 0),
        Transcode::Utf16ToCompactUtf16 => to_compact("utf16", 1),
        // Copy as utf16; if every unit fits latin1, narrow in place.
        Transcode::Utf16ToCompactProbablyUtf16 => {
            all("utf16", "utf16", 1)
                + r#"(func (export "f") (param $src i32) (param $len i32) (param $dst i32) (result i32)
                     (local $i i32) (local $or i32)
                     (drop (call $all (local.get $src) (local.get $len) (local.get $dst)))
                     (block $done (loop $l
                       (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
                       (local.set $or (i32.or (local.get $or) (i32.load16_u $d
                         (i32.add (local.get $dst) (i32.shl (local.get $i) (i32.const 1))))))
                       (local.set $i (i32.add (local.get $i) (i32.const 1)))
                       (br $l)))
                     (if (i32.gt_u (local.get $or) (i32.const 0xff))
                       (then (return (i32.or (local.get $len) (i32.const 0x80000000)))))
                     (local.set $i (i32.const 0))
                     (block $done (loop $l
                       (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
                       (i32.store8 $d (i32.add (local.get $dst) (local.get $i))
                         (i32.load8_u $d
                           (i32.add (local.get $dst) (i32.shl (local.get $i) (i32.const 1)))))
                       (local.set $i (i32.add (local.get $i) (i32.const 1)))
                       (br $l)))
                     (local.get $len))"#
        }
    };
    format!("(module {TRANSCODE_PRELUDE} {body})")
}

// ---------------------------------------------------------------------------
// wasmtime-environ's translation -> linker calls.
// ---------------------------------------------------------------------------

struct Link<'a, 'd> {
    t: &'a ComponentTranslation,
    modules: &'a Modules<'d>,
    linker: Linker,
    /// One entry per `RuntimeInstanceIndex`.
    instances: Vec<(StaticModuleIndex, Maps)>,
    memories: HashMap<u32, CoreDef>,
    helpers: HashMap<CoreDef, u32>,
}

impl Link<'_, '_> {
    fn resolve(&mut self, def: &CoreDef) -> Result<u32, String> {
        if let CoreDef::Export(e) = def {
            let (module, maps) = &self.instances[e.instance.as_u32() as usize];
            let module = &self.modules[*module].module;
            let entity = match &e.item {
                ExportItem::Index(i) => *i,
                ExportItem::Name(n) => {
                    module.exports[&module.strings.get_atom(n.as_str()).expect("interned")]
                }
            };
            return Ok(match entity {
                EntityIndex::Function(i) => maps.funcs[i.as_u32() as usize],
                EntityIndex::Table(i) => maps.tables[i.as_u32() as usize],
                EntityIndex::Memory(i) => maps.memories[i.as_u32() as usize],
                EntityIndex::Global(i) => maps.globals[i.as_u32() as usize],
                EntityIndex::Tag(_) => return Err("unsupported: tags".into()),
            });
        }
        if let Some(i) = self.helpers.get(def) {
            return Ok(*i);
        }
        let index = match def {
            CoreDef::InstanceFlags(_) => self.linker.add_helper(
                r#"(module (global (export "g") (mut i32) (i32.const 1)))"#,
                &[],
            )?,
            CoreDef::Trampoline(i) => match &self.t.trampolines[*i] {
                Trampoline::Trap(_) => self
                    .linker
                    .add_helper(r#"(module (func (export "f") unreachable))"#, &[])?,
                Trampoline::HostcallFuel => self.linker.add_helper(
                    r#"(module (func (export "f") (result i64) i64.const -1))"#,
                    &[],
                )?,
                Trampoline::Transcoder {
                    op,
                    from,
                    from64: false,
                    to,
                    to64: false,
                } => {
                    let from = self.memories[&from.as_u32()].clone_panic_on_oom();
                    let to = self.memories[&to.as_u32()].clone_panic_on_oom();
                    let args = [self.resolve(&from)?, self.resolve(&to)?];
                    self.linker.add_helper(&transcoder_wat(*op), &args)?
                }
                other => return Err(format!("unsupported: {}", variant(other))),
            },
            other => return Err(format!("unsupported: {}", variant(other))),
        };
        self.helpers.insert(def.clone_panic_on_oom(), index);
        Ok(index)
    }
}

/// The variant name of a `Debug` enum value.
fn variant(v: &impl std::fmt::Debug) -> String {
    let s = format!("{v:?}");
    s.chars().take_while(|c| c.is_alphanumeric()).collect()
}

fn translate<R>(
    bytes: &[u8],
    concurrency: bool,
    f: impl FnOnce(&ComponentTranslation, &Modules<'_>) -> Result<R, String>,
) -> Result<R, String> {
    let mut validator = Validator::new_with_features(WasmFeatures::all());
    let mut types = ComponentTypesBuilder::new(&validator);
    let mut tunables = Tunables::default_host();
    tunables.concurrency_support = concurrency;
    let scope = ScopeVec::new();
    let (t, modules) = Translator::new(&tunables, &mut validator, &mut types, &scope)
        .translate(bytes)
        .map_err(|e| format!("translate: {e:#}"))?;
    f(&t, &modules)
}

/// Fuse `bytes` into one import-free core module exporting `run`.
fn link(bytes: &[u8]) -> Result<Vec<u8>, String> {
    translate(bytes, false, |t, modules| {
        let mut l = Link {
            t,
            modules,
            linker: Linker::default(),
            instances: Vec::new(),
            memories: HashMap::new(),
            helpers: HashMap::new(),
        };
        for init in &t.component.initializers {
            match init {
                GlobalInitializer::InstantiateModule(InstantiateModule::Static(m, args), _) => {
                    let args = args
                        .iter()
                        .map(|a| l.resolve(a))
                        .collect::<Result<Vec<_>, _>>()?;
                    let maps = l.linker.add(modules[*m].wasm, &args)?;
                    l.instances.push((*m, maps));
                }
                GlobalInitializer::ExtractMemory(e) => {
                    let def = CoreDef::Export(
                        e.export.clone_panic_on_oom().map_index(EntityIndex::Memory),
                    );
                    l.memories.insert(e.index.as_u32(), def);
                }
                // Already core definitions: nothing to do at link time.
                GlobalInitializer::ExtractRealloc(_) | GlobalInitializer::ExtractPostReturn(_) => {}
                other => return Err(format!("unsupported: {}", variant(other))),
            }
        }
        let run = t
            .component
            .exports
            .raw_iter()
            .find(|(n, _)| n.as_str() == "run")
            .ok_or("no export `run`")?;
        let Export::LiftedFunction { func, .. } = &t.component.export_items[run.1.0] else {
            return Err("`run` is not a function".into());
        };
        let run = l.resolve(func)?;
        Ok(l.linker.finish(run))
    })
}

fn run_linked(module: &[u8]) -> Run {
    use wasmtime::{Config, Engine, Instance, Module, Store};
    let mut c = Config::new();
    c.wasm_multi_memory(true);
    let engine = Engine::new(&c).unwrap();
    let module = match Module::new(&engine, module) {
        Ok(m) => m,
        Err(e) => return Run::Invalid(format!("load: {e:#}")),
    };
    assert_eq!(module.imports().len(), 0, "the link is self-contained");
    let mut store = Store::new(&engine, ());
    let inst = match Instance::new(&mut store, &module, &[]) {
        Ok(i) => i,
        Err(e) => return Run::Invalid(format!("instantiate: {e:#}")),
    };
    let f = inst
        .get_typed_func::<(), u32>(&mut store, "run")
        .expect("run: func() -> u32");
    match f.call(&mut store, ()) {
        Ok(v) => Run::Ok(v),
        Err(_) => Run::Trap,
    }
}

// ---------------------------------------------------------------------------

/// Every `abi_diff` fixture that has a reference answer, linked with FACT's
/// adapters, gives that answer.
#[test]
fn fact_adapters_fuse_statically() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/abi_diff");
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .unwrap()
        .filter_map(|e| {
            let p = e.unwrap().path();
            (p.extension()? == "wat").then(|| p.file_stem().unwrap().to_str().unwrap().into())
        })
        .collect();
    names.sort();

    let mut tally: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    let (mut fact_bytes, mut meld_bytes, mut both) = (0, 0, 0);
    let mut failures = Vec::new();
    for name in &names {
        let bytes = abi_fixture::fixture(name);
        let want = reference(&bytes);
        let linked = link(&bytes);
        let got = match &linked {
            Ok(m) => run_linked(m),
            Err(e) => Run::Refused(e.clone()),
        };
        let meld = abi_fixture::fused(&bytes, MemoryStrategy::MultiMemory);
        for (who, run) in [("FACT link", &got), ("meld multi", &meld)] {
            let class = match (run, &want) {
                (_, None) => "no reference",
                (Run::Refused(_), _) => "refused",
                (r, Some(w)) if r == w => "same as unfused",
                _ => "DIFFERENT",
            };
            *tally.entry((who, class)).or_default() += 1;
        }
        if want.as_ref().is_some_and(|w| *w != got) {
            failures.push(format!("{name}: want {want:?}, got {got:?}"));
        }
        if let (Ok(f), Some(m)) = (&linked, meld_output(&bytes)) {
            fact_bytes += f.len();
            meld_bytes += m.len();
            both += 1;
        }
    }
    for ((who, class), n) in &tally {
        println!("{who:<11} {class:<16} {n}");
    }
    println!("size over the {both} fixtures both fuse: FACT {fact_bytes}, meld {meld_bytes}");
    assert!(names.len() > 300, "the corpus went missing");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The unfused run, or `None` when wasmtime cannot run the fixture.
/// (`abi_fixture::unfused` panics there, and lacks fixed-length lists.)
fn reference(bytes: &[u8]) -> Option<Run> {
    use wasmtime::component::{Component, Linker};
    let mut c = wasmtime::Config::new();
    c.wasm_component_model(true);
    c.wasm_multi_memory(true);
    c.wasm_component_model_fixed_length_lists(true);
    let engine = wasmtime::Engine::new(&c).unwrap();
    let comp = Component::new(&engine, bytes).ok()?;
    let mut store = wasmtime::Store::new(&engine, ());
    let inst = Linker::<()>::new(&engine)
        .instantiate(&mut store, &comp)
        .ok()?;
    let f = inst.get_typed_func::<(), (u32,)>(&mut store, "run").ok()?;
    Some(match f.call(&mut store, ()) {
        Ok((v,)) => Run::Ok(v),
        Err(_) => Run::Trap,
    })
}

fn meld_output(bytes: &[u8]) -> Option<Vec<u8>> {
    let mut fuser = meld_core::Fuser::new(meld_core::FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(bytes).ok()?;
    fuser.fuse().ok()
}

/// The intrinsics the FACT modules of one component import. The options FACT
/// takes from the component itself (memory, realloc, ...) are not listed.
fn fact_needs(modules: &Modules<'_>) -> BTreeSet<String> {
    let mut needs = BTreeSet::new();
    for m in modules.values() {
        let imports: Vec<_> = Parser::new(0)
            .parse_all(m.wasm)
            .filter_map(|p| match p {
                Ok(Payload::ImportSection(r)) => Some(r),
                _ => None,
            })
            .flat_map(|r| r.into_imports())
            .map(|i| i.unwrap())
            .collect();
        // Only FACT modules import instance flags.
        if !imports.iter().any(|i| i.module == "flags") {
            continue;
        }
        for i in imports {
            needs.insert(match i.module {
                "callee" => "(adapter)".into(),
                "flags" | "memory" | "realloc" | "post_return" | "callback" => continue,
                "transcode" => "transcode".into(),
                "runtime" if i.name.starts_with("trap") => "runtime/trap".into(),
                m => match i.name.split_once(']') {
                    Some((n, _)) => format!("{m}/{n}]"),
                    None => format!("{m}/{}", i.name),
                },
            });
        }
    }
    needs
}

/// What FACT would ask of its host on real (wit-bindgen) components: the
/// intrinsics its adapter modules import, with the number of components that
/// need each. FACT asserts `concurrency_support` when it meets an async
/// adapter, so only the components without one are translated with it off.
#[test]
fn census_of_fact_host_intrinsics() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/wit_bindgen/fixtures");
    let mut on = Vec::new();
    let mut off = Vec::new();
    for e in std::fs::read_dir(&dir).unwrap() {
        let p = e.unwrap().path();
        if p.extension().is_none_or(|x| x != "wasm") {
            continue;
        }
        let bytes = std::fs::read(&p).unwrap();
        let needs = translate(&bytes, true, |_, m| Ok(fact_needs(m))).unwrap();
        if needs.is_empty() {
            continue;
        }
        if !needs.contains("sync/[prepare-call]") {
            off.push(translate(&bytes, false, |_, m| Ok(fact_needs(m))).unwrap());
        }
        on.push(needs);
    }
    for (label, sets) in [
        ("concurrency on, all", &on),
        ("concurrency off, sync only", &off),
    ] {
        let mut census: BTreeMap<&str, usize> = BTreeMap::new();
        for n in sets.iter().flatten() {
            *census.entry(n).or_default() += 1;
        }
        // Exactly the host side this file implements.
        let covered = sets
            .iter()
            .filter(|s| {
                s.iter().all(|n| {
                    [
                        "(adapter)",
                        "transcode",
                        "runtime/trap",
                        "runtime/hostcall-fuel",
                    ]
                    .contains(&n.as_str())
                })
            })
            .count();
        println!(
            "{label}: {} components, {covered} covered by the helpers",
            sets.len()
        );
        for (n, c) in census {
            println!("  {c:>3}  {n}");
        }
    }
    assert!(on.len() > 50, "the corpus went missing");
}
