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
//! Scope of that link: synchronous calls, 32-bit memories, no resources, no
//! host imports. For async calls the same linker leaves FACT's async intrinsics
//! and the P3 built-ins as host imports, served here by `mini_rt`.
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
    /// Functions left to the host (async only); they precede all others.
    imports: wasm_encoder::ImportSection,
    exports: wasm_encoder::ExportSection,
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
                    extend(
                        &mut m.funcs,
                        self.imports.len() + self.funcs.len(),
                        r.count(),
                    );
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

        // An export declares its function for `ref.func`, which FACT's async
        // adapters use. The linked module drops the exports, so declare them.
        let mut exported = Vec::new();
        for p in &payloads {
            if let Payload::ExportSection(r) = p {
                for e in r.clone() {
                    let e = e.map_err(|e| err(&e))?;
                    if e.kind == ExternalKind::Func {
                        exported.push(m.funcs[e.index as usize]);
                    }
                }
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
        if !self.imports.is_empty() && !exported.is_empty() {
            self.elems
                .declared(wasm_encoder::Elements::Functions(exported.into()));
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

    fn finish(mut self, run: u32) -> Vec<u8> {
        self.exports
            .export("run", wasm_encoder::ExportKind::Func, run);
        let data_count = wasm_encoder::DataCountSection {
            count: self.data.len(),
        };
        let mut out = wasm_encoder::Module::new();
        out.section(&self.types);
        if !self.imports.is_empty() {
            out.section(&self.imports);
        }
        out.section(&self.funcs)
            .section(&self.tables)
            .section(&self.memories)
            .section(&self.globals)
            .section(&self.exports)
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
    callbacks: HashMap<u32, CoreDef>,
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
    f: impl FnOnce(&ComponentTranslation, &Modules<'_>, &ComponentTypesBuilder) -> Result<R, String>,
) -> Result<R, String> {
    let mut validator = Validator::new_with_features(WasmFeatures::all());
    let mut types = ComponentTypesBuilder::new(&validator);
    let mut tunables = Tunables::default_host();
    tunables.concurrency_support = concurrency;
    let scope = ScopeVec::new();
    let (t, modules) = Translator::new(&tunables, &mut validator, &mut types, &scope)
        .translate(bytes)
        .map_err(|e| format!("translate: {e:#}"))?;
    f(&t, &modules, &types)
}

/// What the host must know about one imported function besides its arguments.
#[derive(Debug, Clone, Default)]
struct HostImport {
    /// The trampoline's or intrinsic's variant name.
    kind: String,
    /// Linked memory the built-in reads or writes (exported as `mem<i>`).
    memory: Option<u32>,
    /// Stream or future element size.
    elem: usize,
    /// The callee's callback (exported as `cb<i>`).
    callback: Option<u32>,
}

/// Fuse `bytes` into one import-free core module exporting `run`.
fn link(bytes: &[u8]) -> Result<Vec<u8>, String> {
    link_with(bytes, false).map(|(m, _)| m)
}

/// With `host`, trampolines without a wasm helper become imports
/// `host.<i>`, described by the returned list.
fn link_with(bytes: &[u8], host: bool) -> Result<(Vec<u8>, Vec<HostImport>), String> {
    translate(bytes, host, |t, modules, types| {
        let mut l = Link {
            t,
            modules,
            linker: Linker::default(),
            instances: Vec::new(),
            memories: HashMap::new(),
            helpers: HashMap::new(),
            callbacks: HashMap::new(),
        };
        let mut host_defs = Vec::new();
        if host {
            host_imports(&mut l, &mut host_defs);
        }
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
                GlobalInitializer::ExtractCallback(e) if host => {
                    l.callbacks
                        .insert(e.index.as_u32(), e.def.clone_panic_on_oom());
                }
                GlobalInitializer::Resource(_) if host => {}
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
        let mut info = Vec::new();
        for (i, def) in host_defs.iter().enumerate() {
            info.push(describe(&mut l, types, def)?);
            if let Some(cb) = info[i].callback {
                let name = format!("cb{i}");
                l.linker
                    .exports
                    .export(&name, wasm_encoder::ExportKind::Func, cb);
            }
        }
        if host {
            for m in 0..l.linker.memories.len() {
                l.linker
                    .exports
                    .export(&format!("mem{m}"), wasm_encoder::ExportKind::Memory, m);
            }
        }
        Ok((l.linker.finish(run), info))
    })
}

/// Declare one import per trampoline that has no wasm helper. This runs
/// before anything is linked, because imports come first in the index space.
fn host_imports(l: &mut Link<'_, '_>, defs: &mut Vec<CoreDef>) {
    for init in &l.t.component.initializers {
        let GlobalInitializer::InstantiateModule(InstantiateModule::Static(m, args), _) = init
        else {
            continue;
        };
        let mut sigs: Vec<wasmparser::FuncType> = Vec::new();
        let mut args = args.iter();
        for p in Parser::new(0).parse_all(l.modules[*m].wasm) {
            match p.unwrap() {
                Payload::TypeSection(r) => {
                    sigs = r
                        .into_iter_err_on_gc_types()
                        .collect::<Result<_, _>>()
                        .unwrap()
                }
                Payload::ImportSection(r) => {
                    for import in r.into_imports() {
                        let (import, def) = (import.unwrap(), args.next().unwrap());
                        let wants_host = match def {
                            CoreDef::UnsafeIntrinsic(_) => true,
                            CoreDef::Trampoline(i) => !matches!(
                                l.t.trampolines[*i],
                                Trampoline::Trap(_)
                                    | Trampoline::HostcallFuel
                                    | Trampoline::Transcoder { .. }
                            ),
                            _ => false,
                        };
                        let TypeRef::Func(ty) = import.ty else {
                            continue;
                        };
                        if !wants_host || l.helpers.contains_key(def) {
                            continue;
                        }
                        let mut m = Maps::default();
                        let sig = m.func_type(sigs[ty as usize].clone()).unwrap();
                        l.linker.types.ty().func_type(&sig);
                        let index = l.linker.imports.len();
                        l.linker.imports.import(
                            "host",
                            &index.to_string(),
                            wasm_encoder::EntityType::Function(l.linker.n_types),
                        );
                        l.linker.n_types += 1;
                        l.helpers.insert(def.clone_panic_on_oom(), index);
                        defs.push(def.clone_panic_on_oom());
                    }
                }
                _ => {}
            }
        }
    }
}

fn describe(
    l: &mut Link<'_, '_>,
    types: &ComponentTypesBuilder,
    def: &CoreDef,
) -> Result<HostImport, String> {
    let t = match def {
        CoreDef::Trampoline(i) => &l.t.trampolines[*i],
        CoreDef::UnsafeIntrinsic(i) => {
            return Ok(HostImport {
                kind: format!("{i:?}"),
                ..HostImport::default()
            });
        }
        _ => unreachable!(),
    };
    let size = |payload: Option<wasmtime_environ::component::InterfaceType>| {
        payload.map_or(0, |p| types.canonical_abi(&p).size32 as usize)
    };
    let (options, elem) = match t {
        Trampoline::StreamRead { ty, options, .. }
        | Trampoline::StreamWrite { ty, options, .. } => {
            (Some(*options), size(types[types[*ty].ty].payload))
        }
        Trampoline::FutureRead { ty, options, .. }
        | Trampoline::FutureWrite { ty, options, .. } => {
            (Some(*options), size(types[types[*ty].ty].payload))
        }
        Trampoline::WaitableSetWait { options, .. }
        | Trampoline::WaitableSetPoll { options, .. } => (Some(*options), 0),
        _ => (None, 0),
    };
    let memory = match options.and_then(|o| l.t.component.options[o].memory()) {
        Some(m) => {
            let def = l.memories[&m.as_u32()].clone_panic_on_oom();
            Some(l.resolve(&def)?)
        }
        None => None,
    };
    let callback = match t {
        Trampoline::StartCall {
            callback: Some(c), ..
        } => {
            let def = l.callbacks[&c.as_u32()].clone_panic_on_oom();
            Some(l.resolve(&def)?)
        }
        _ => None,
    };
    Ok(HostImport {
        kind: variant(t),
        memory,
        elem,
        callback,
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
        let needs = translate(&bytes, true, |_, m, _| Ok(fact_needs(m))).unwrap();
        if needs.is_empty() {
            continue;
        }
        if !needs.contains("sync/[prepare-call]") {
            off.push(translate(&bytes, false, |_, m, _| Ok(fact_needs(m))).unwrap());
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

// ---------------------------------------------------------------------------
// Async: the same link, with a small task runtime as host imports.
// ---------------------------------------------------------------------------

/// A minimal single-threaded task runtime behind FACT's `prepare-call` and
/// `start-call` and the P3 built-ins, with ONE handle table for the module.
///
/// No fibers: a callee must use the callback ABI. A blocking wait runs other
/// tasks' callbacks on top of the waiter's stack, so two tasks that both block
/// synchronously and wait for each other report a deadlock. Cancellation,
/// backpressure and error contexts are not implemented and trap.
mod mini_rt {
    use super::HostImport;
    use std::collections::{BTreeMap, VecDeque};
    use wasmtime::{Caller, Extern, Func, Result, Val, bail, format_err};

    const BLOCKED: i32 = -1;
    const SUBTASK: i32 = 1;
    const STARTED: i32 = 1;
    const RETURNED: i32 = 2;
    const DROPPED: i32 = 1;

    #[derive(Default)]
    pub struct Rt {
        next: i32,
        tasks: Vec<Task>,
        current: Vec<usize>,
        /// `context.get`/`context.set` slots of the running task.
        context: [i32; 2],
        /// Waitable -> its set, and its undelivered events.
        joined: BTreeMap<i32, i32>,
        events: BTreeMap<i32, VecDeque<(i32, i32)>>,
        reps: BTreeMap<i32, i32>,
        pipes: Vec<Pipe>,
        /// Stream or future end -> (pipe, is the writable end).
        ends: BTreeMap<i32, (usize, bool)>,
        /// How often a task suspended: proves the async path really ran.
        pub suspensions: usize,
    }

    struct Task {
        start: Func,
        ret: Func,
        params: Vec<Val>,
        /// Appended to the results when they go back through memory.
        retptr: Option<Val>,
        callback: Option<Func>,
        state: State,
        subtask: Option<i32>,
        returned: bool,
        sync_result: Vec<Val>,
        /// The task's context slots (swapped with `Rt::context` while it runs).
        context: [i32; 2],
    }

    #[derive(Clone, Copy, PartialEq)]
    enum State {
        Running,
        Yielded,
        Waiting(i32),
        Done,
    }

    #[derive(Default)]
    struct Pipe {
        /// The end that is waiting: (is the writable end, memory, ptr, count).
        pending: Option<(bool, u32, usize, usize)>,
        handles: [i32; 2],
        closed: bool,
    }

    impl Rt {
        /// Make `task` current. Call again with `None` to go back.
        fn switch(&mut self, task: Option<usize>) {
            if let Some(t) = task {
                self.current.push(t);
            }
            let t = *self.current.last().unwrap();
            std::mem::swap(&mut self.context, &mut self.tasks[t].context);
            if task.is_none() {
                self.current.pop();
            }
        }
        fn handle(&mut self) -> i32 {
            self.next += 1;
            self.next
        }
        fn event_in(&mut self, set: i32) -> Option<(i32, i32, i32)> {
            let w = *self
                .joined
                .iter()
                .find(|(w, s)| **s == set && self.events.get(w).is_some_and(|q| !q.is_empty()))?
                .0;
            let (code, payload) = self.events.get_mut(&w)?.pop_front()?;
            Some((code, w, payload))
        }
        fn notify(&mut self, waitable: i32, code: i32, payload: i32) {
            self.events
                .entry(waitable)
                .or_default()
                .push_back((code, payload));
        }
    }

    type C<'a> = Caller<'a, Rt>;

    fn call(c: &mut C<'_>, f: Func, args: &[Val]) -> Result<Vec<Val>> {
        let mut out = vec![Val::I32(0); f.ty(&*c).results().len()];
        f.call(&mut *c, args, &mut out)?;
        Ok(out)
    }

    fn memory(c: &mut C<'_>, i: u32) -> wasmtime::Memory {
        match c.get_export(&format!("mem{i}")) {
            Some(Extern::Memory(m)) => m,
            _ => unreachable!(),
        }
    }

    /// Act on the packed code an async-lifted export or callback returned.
    fn suspend(c: &mut C<'_>, task: usize, code: i32) -> Result<()> {
        let rt = c.data_mut();
        rt.suspensions += usize::from(code != 0);
        rt.tasks[task].state = match code & 15 {
            0 => State::Done,
            1 => State::Yielded,
            2 => State::Waiting(code >> 4),
            other => bail!("callback code {other}"),
        };
        Ok(())
    }

    /// Run one ready task's callback. `false`: nothing can run.
    fn step(c: &mut C<'_>) -> Result<bool> {
        let rt = c.data_mut();
        for i in 0..rt.tasks.len() {
            let event = match rt.tasks[i].state {
                State::Yielded => Some((0, 0, 0)),
                State::Waiting(set) => rt.event_in(set),
                _ => None,
            };
            let Some((code, w, payload)) = event else {
                continue;
            };
            rt.tasks[i].state = State::Running;
            rt.switch(Some(i));
            let cb = rt.tasks[i].callback.unwrap();
            let r = call(c, cb, &[code, w, payload].map(Val::I32))?;
            c.data_mut().switch(None);
            suspend(c, i, r[0].unwrap_i32())?;
            return Ok(true);
        }
        Ok(false)
    }

    /// The callee produced its result: copy it to the caller now.
    fn task_return(c: &mut C<'_>, task: usize, results: &[Val]) -> Result<()> {
        let t = &mut c.data_mut().tasks[task];
        if std::mem::replace(&mut t.returned, true) {
            bail!("task returned twice");
        }
        let args: Vec<Val> = results.iter().copied().chain(t.retptr).collect();
        let ret = t.ret;
        let out = call(c, ret, &args)?;
        let rt = c.data_mut();
        rt.tasks[task].sync_result = out;
        if let Some(s) = rt.tasks[task].subtask {
            rt.notify(s, SUBTASK, RETURNED);
        }
        Ok(())
    }

    fn prepare(c: &mut C<'_>, a: &[Val]) -> Result<()> {
        let func = |v: &Val| *v.unwrap_funcref().unwrap();
        let (start, ret) = (func(&a[0]), func(&a[1]));
        // Some(n): a sync caller expecting n flat results.
        let sync_results = match a[7].unwrap_i32() as u32 {
            wasmtime_environ::component::PREPARE_ASYNC_NO_RESULT => None,
            wasmtime_environ::component::PREPARE_ASYNC_WITH_RESULT => Some(u32::MAX),
            n => Some(n),
        };
        let mut params = a[8..].to_vec();
        let retptr = sync_results
            .filter(|n| *n > 1)
            .map(|_| params.pop().unwrap());
        c.data_mut().tasks.push(Task {
            start,
            ret,
            params,
            retptr,
            callback: None,
            state: State::Running,
            subtask: None,
            returned: false,
            sync_result: vec![],
            context: [0; 2],
        });
        Ok(())
    }

    fn start(c: &mut C<'_>, a: &[Val], callback: Option<Func>, out: &mut [Val]) -> Result<()> {
        let flags = a[3].unwrap_i32();
        let callee = *a[0].unwrap_funcref().unwrap();
        let id = c.data().tasks.len() - 1;
        let t = &mut c.data_mut().tasks[id];
        t.callback = callback;
        let (copy_in, params) = (t.start, t.params.clone());
        c.data_mut().switch(Some(id));
        let args = call(c, copy_in, &params)?;
        let r = call(c, callee, &args)?;
        if flags & wasmtime_environ::component::START_FLAG_ASYNC_CALLEE != 0 {
            if callback.is_none() {
                bail!("a stackful callee needs fibers");
            }
            suspend(c, id, r[0].unwrap_i32())?;
        } else {
            task_return(c, id, &r)?;
            c.data_mut().tasks[id].state = State::Done;
        }
        c.data_mut().switch(None);
        if flags & wasmtime_environ::component::START_FLAG_ASYNC_CALLER != 0 {
            let rt = c.data_mut();
            out[0] = Val::I32(if rt.tasks[id].returned {
                RETURNED
            } else {
                let h = rt.handle();
                rt.tasks[id].subtask = Some(h);
                STARTED | h << 4
            });
        } else {
            while !c.data().tasks[id].returned {
                if !step(c)? {
                    bail!("deadlock: a sync caller waits and no task can run");
                }
            }
            out.copy_from_slice(&c.data().tasks[id].sync_result);
        }
        Ok(())
    }

    /// Streams and futures: a rendezvous that copies between two memories.
    fn transfer(c: &mut C<'_>, me: &HostImport, a: &[Val], write: bool) -> Result<i32> {
        let future = me.kind.starts_with("Future");
        let n = if future {
            1
        } else {
            a[2].unwrap_i32() as usize
        };
        let ptr = a[1].unwrap_i32() as u32 as usize;
        let mem = me.memory.unwrap_or(0);
        let (pipe, writable) = c.data().ends[&a[0].unwrap_i32()];
        assert_eq!(writable, write);
        let done = |n: usize| if future { 0 } else { (n as i32) << 4 };
        let p = &mut c.data_mut().pipes[pipe];
        let Some((_, peer_mem, peer_ptr, peer_n)) = p.pending else {
            if p.closed {
                return Ok(DROPPED);
            }
            p.pending = Some((write, mem, ptr, n));
            return Ok(BLOCKED);
        };
        p.pending = None;
        let peer = p.handles[usize::from(!write)];
        let count = n.min(peer_n);
        let (from, to) = match write {
            true => ((mem, ptr), (peer_mem, peer_ptr)),
            false => ((peer_mem, peer_ptr), (mem, ptr)),
        };
        let mut buf = vec![0; count * me.elem];
        memory(c, from.0).read(&*c, from.1, &mut buf)?;
        memory(c, to.0).write(&mut *c, to.1, &buf)?;
        let code = 2 + i32::from(!write) + 2 * i32::from(future);
        c.data_mut().notify(peer, code, done(count));
        Ok(done(count))
    }

    fn drop_end(rt: &mut Rt, h: i32, future: bool) -> Result<()> {
        let (pipe, writable) = rt.ends.remove(&h).ok_or(format_err!("no such end"))?;
        rt.joined.remove(&h);
        rt.events.remove(&h);
        let p = &mut rt.pipes[pipe];
        p.closed = true;
        let peer = p.handles[usize::from(!writable)];
        if p.pending.take().is_some() {
            rt.notify(
                peer,
                2 + i32::from(!writable) + 2 * i32::from(future),
                DROPPED,
            );
        }
        Ok(())
    }

    fn deliver(c: &mut C<'_>, me: &HostImport, ptr: i32, e: (i32, i32, i32)) -> Result<Val> {
        let m = memory(c, me.memory.unwrap());
        m.write(&mut *c, ptr as usize, &e.1.to_le_bytes())?;
        m.write(&mut *c, ptr as usize + 4, &e.2.to_le_bytes())?;
        Ok(Val::I32(e.0))
    }

    /// The host function behind import `index`.
    pub fn dispatch(
        mut c: C<'_>,
        index: usize,
        me: &HostImport,
        a: &[Val],
        out: &mut [Val],
    ) -> Result<()> {
        let c = &mut c;
        let i = |n: usize| a[n].unwrap_i32();
        match me.kind.as_str() {
            "PrepareCall" => prepare(c, a)?,
            "StartCall" => {
                let callback = match c.get_export(&format!("cb{index}")) {
                    Some(Extern::Func(f)) => Some(f),
                    _ => None,
                };
                start(c, a, callback, out)?
            }
            "TaskReturn" => {
                let task = *c.data().current.last().ok_or(format_err!("no task"))?;
                task_return(c, task, a)?
            }
            // One task's bookkeeping; this runtime keeps none for sync calls.
            "EnterSyncCall" | "ExitSyncCall" => {}

            "ContextGetI32_0" => out[0] = Val::I32(c.data().context[0]),
            "ContextGetI32_1" => out[0] = Val::I32(c.data().context[1]),
            "ContextSetI32_0" => c.data_mut().context[0] = i(0),
            "ContextSetI32_1" => c.data_mut().context[1] = i(0),

            "WaitableSetNew" => out[0] = Val::I32(c.data_mut().handle()),
            "WaitableSetWait" => loop {
                if let Some(e) = c.data_mut().event_in(i(0)) {
                    out[0] = deliver(c, me, i(1), e)?;
                    break;
                }
                if !step(c)? {
                    bail!("deadlock: waitable-set.wait and no task can run");
                }
            },
            "WaitableSetPoll" => {
                let e = c.data_mut().event_in(i(0)).unwrap_or_default();
                out[0] = deliver(c, me, i(1), e)?;
            }
            "WaitableSetDrop" => {}
            "WaitableJoin" => {
                c.data_mut().joined.insert(i(0), i(1));
            }
            "SubtaskDrop" => {
                c.data_mut().joined.remove(&i(0));
            }

            "StreamNew" | "FutureNew" => {
                let rt = c.data_mut();
                let (r, w) = (rt.handle(), rt.handle());
                let pipe = rt.pipes.len();
                rt.pipes.push(Pipe {
                    handles: [r, w],
                    ..Pipe::default()
                });
                rt.ends.insert(r, (pipe, false));
                rt.ends.insert(w, (pipe, true));
                out[0] = Val::I64(i64::from(w) << 32 | i64::from(r));
            }
            "StreamRead" | "FutureRead" => out[0] = Val::I32(transfer(c, me, a, false)?),
            "StreamWrite" | "FutureWrite" => out[0] = Val::I32(transfer(c, me, a, true)?),
            "StreamDropReadable" | "StreamDropWritable" => drop_end(c.data_mut(), i(0), false)?,
            "FutureDropReadable" | "FutureDropWritable" => drop_end(c.data_mut(), i(0), true)?,

            "ResourceNew" => {
                let rt = c.data_mut();
                let h = rt.handle();
                rt.reps.insert(h, i(0));
                out[0] = Val::I32(h);
            }
            "ResourceRep" | "ResourceTransferBorrowToOwner" => {
                out[0] = Val::I32(*c.data().reps.get(&i(0)).ok_or(format_err!("bad handle"))?)
            }
            "ResourceDrop" => {
                c.data_mut()
                    .reps
                    .remove(&i(0))
                    .ok_or(format_err!("bad handle"))?;
            }
            // One handle table: a handle means the same on both sides.
            "StreamTransfer"
            | "FutureTransfer"
            | "ResourceTransferOwn"
            | "ResourceTransferBorrow" => out[0] = a[0],

            other => bail!("mini runtime: {other} is not implemented"),
        }
        Ok(())
    }
}

/// An async resource method that takes an `option<string>` (utf8 caller,
/// utf16 callee) and returns a stream of records, fully asynchronous: the
/// callee yields before it returns, and then waits for the reader.
const ASYNC_METHOD_STREAM: &str = include_str!("fixtures/poc_fact/async_method_stream.wat");

/// FACT's async adapters work outside wasmtime's component runtime.
#[test]
fn fact_async_adapters_run_on_a_mini_runtime() {
    use wasmtime::{Config, Engine, Func, Instance, Module, Store};
    let bytes = wat::parse_str(ASYNC_METHOD_STREAM).expect("fixture parses");

    // The reference: unfused, on wasmtime's own async component runtime.
    let mut c = Config::new();
    c.wasm_component_model(true);
    c.wasm_component_model_async(true);
    let engine = Engine::new(&c).unwrap();
    let comp = wasmtime::component::Component::new(&engine, &bytes).expect("valid component");
    let mut store = Store::new(&engine, ());
    let linker = wasmtime::component::Linker::<()>::new(&engine);
    let want = block_on(async {
        let inst = linker.instantiate_async(&mut store, &comp).await.unwrap();
        let f = inst
            .get_typed_func::<(), (u32,)>(&mut store, "run")
            .unwrap();
        f.call_async(&mut store, ()).await.unwrap().0
    });

    let (core, imports) = link_with(&bytes, true).expect("links");
    let mut c = Config::new();
    c.wasm_multi_memory(true);
    let engine = Engine::new(&c).unwrap();
    let module = Module::new(&engine, &core).unwrap_or_else(|e| panic!("load: {e:#}"));
    let mut store = Store::new(&engine, mini_rt::Rt::default());
    let externs: Vec<_> = module
        .imports()
        .map(|i| {
            let index: usize = i.name().parse().unwrap();
            let me = imports[index].clone();
            let ty = i.ty().unwrap_func().clone();
            Func::new(&mut store, ty, move |c, a, r| {
                mini_rt::dispatch(c, index, &me, a, r)
            })
            .into()
        })
        .collect();
    let inst = Instance::new(&mut store, &module, &externs).expect("instantiates");
    let run = inst
        .get_typed_func::<(), u32>(&mut store, "run")
        .expect("run: func() -> u32");
    let got = run
        .call(&mut store, ())
        .unwrap_or_else(|e| panic!("run: {e:#}"));

    let mut kinds: Vec<_> = imports.iter().map(|i| i.kind.as_str()).collect();
    kinds.sort();
    kinds.dedup();
    println!("host functions: {}", kinds.join(", "));
    println!(
        "unfused {want}, fused {got}, suspensions {}",
        store.data().suspensions
    );
    assert_eq!(got, want);
    assert!(store.data().suspensions >= 2, "the callee never suspended");
}

fn block_on<F: std::future::Future>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f);
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    loop {
        if let std::task::Poll::Ready(v) = f.as_mut().poll(&mut cx) {
            return v;
        }
        std::thread::yield_now();
    }
}
