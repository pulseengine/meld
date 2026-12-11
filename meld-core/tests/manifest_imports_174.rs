//! SR-174 — the signature manifest describes the residual imports a host must
//! serve, not only the exports it may call.
//!
//! Every assertion is made against the REAL fused bytes:
//!
//! - `core` must equal the import's type read here by an independent parse of
//!   the emitted import section (not derived from the WIT);
//! - the flat counts and `retptr` must equal a Canonical ABI flattening this
//!   file performs itself from a hand-written WIT tree (not meld's helper);
//! - `memory` / `string_encoding` / `realloc` must equal the
//!   `--emit-import-map` entry for the same import and name real exports;
//! - a host built ONLY from the manifest entry must give the answer wasmtime's
//!   component model gives for the unfused component with the same host
//!   behaviour.

use meld_core::import_map::{ImportMapEntry, LowerOption};
use meld_core::signature_manifest::{self, ImportSignature, SignatureManifest};
use meld_core::{Fuser, FuserConfig, MemoryStrategy, OutputFormat};
use wasmparser::{Parser, Payload, TypeRef};

/// A component importing a kapsel-like host interface. `file` is a resource
/// the instance exports, `rec` a record with a string field.
const API: &str = r#"(component
  (import "test:host/api@0.1.0" (instance $h
    (export "file" (type (sub resource)))
    (type $rec (record (field "name" string) (field "n" u32)))
    (export "rec" (type (eq $rec)))
    (export "echo" (func (param "s" string) (result string)))
    (export "sum" (func (param "xs" (list u32)) (result u32)))
    (export "weigh" (func (param "r" 2) (result u32)))
    (export "check" (func (param "ok" bool) (result (result string (error u32)))))
    (export "pair" (func (param "a" u32) (result (tuple u32 u32))))
    (export "reopen" (func (param "f" (borrow 0)) (result (own 0))))))
  (core module $M
    (memory (export "mem") 1)
    (global $bump (mut i32) (i32.const 4096))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
      (local $p i32)
      global.get $bump
      local.get 2 i32.const 1 i32.sub i32.add
      local.get 2 i32.const 1 i32.sub i32.const -1 i32.xor i32.and
      local.tee $p local.get 3 i32.add global.set $bump
      local.get $p))
  (core module $A
    (import "env" "mem" (memory 1))
    (import "test:host/api@0.1.0" "echo" (func $echo (param i32 i32 i32)))
    (import "test:host/api@0.1.0" "sum" (func $sum (param i32 i32) (result i32)))
    (import "test:host/api@0.1.0" "weigh" (func $weigh (param i32 i32 i32) (result i32)))
    (import "test:host/api@0.1.0" "check" (func $check (param i32 i32)))
    (import "test:host/api@0.1.0" "pair" (func $pair (param i32 i32)))
    (import "test:host/api@0.1.0" "reopen" (func $reopen (param i32) (result i32)))
    (data (i32.const 16) "hello")
    (data (i32.const 32) "\01\00\00\00\02\00\00\00\03\00\00\00\28\00\00\00")
    ;; digest of a (ptr, len) string: len * 100000 + sum(byte * (i + 1))
    (func $digest (param $p i32) (param $n i32) (result i32)
      (local $i i32) (local $acc i32)
      local.get $n i32.const 100000 i32.mul local.set $acc
      block $done
        loop $l
          local.get $i local.get $n i32.ge_u br_if $done
          local.get $acc
          local.get $p local.get $i i32.add i32.load8_u
          local.get $i i32.const 1 i32.add i32.mul
          i32.add local.set $acc
          local.get $i i32.const 1 i32.add local.set $i
          br $l
        end
      end
      local.get $acc)
    (func (export "run-echo") (result i32)
      i32.const 16 i32.const 5 i32.const 64 call $echo
      i32.const 64 i32.load i32.const 68 i32.load call $digest)
    (func (export "run-sum") (result i32)
      i32.const 32 i32.const 4 call $sum)
    (func (export "run-pair") (result i32)
      i32.const 5 i32.const 128 call $pair
      i32.const 128 i32.load i32.const 1000 i32.mul i32.const 132 i32.load i32.add)
    (func (export "unused") (result i32)
      i32.const 0 i32.const 0 i32.const 0 call $weigh
      i32.const 1 i32.const 200 call $check
      i32.const 0 call $reopen
      i32.add))
  (core instance $m (instantiate $M))
  (alias export $h "echo" (func $f_echo))
  (alias export $h "sum" (func $f_sum))
  (alias export $h "weigh" (func $f_weigh))
  (alias export $h "check" (func $f_check))
  (alias export $h "pair" (func $f_pair))
  (alias export $h "reopen" (func $f_reopen))
  (core func $l_echo (canon lower (func $f_echo)
    (memory (core memory $m "mem")) (realloc (core func $m "cabi_realloc"))))
  (core func $l_sum (canon lower (func $f_sum)
    (memory (core memory $m "mem")) (realloc (core func $m "cabi_realloc"))))
  (core func $l_weigh (canon lower (func $f_weigh)
    (memory (core memory $m "mem")) (realloc (core func $m "cabi_realloc"))))
  (core func $l_check (canon lower (func $f_check)
    (memory (core memory $m "mem")) (realloc (core func $m "cabi_realloc"))))
  (core func $l_pair (canon lower (func $f_pair) (memory (core memory $m "mem"))))
  (core func $l_reopen (canon lower (func $f_reopen)))
  (core instance $host
    (export "echo" (func $l_echo)) (export "sum" (func $l_sum))
    (export "weigh" (func $l_weigh)) (export "check" (func $l_check))
    (export "pair" (func $l_pair)) (export "reopen" (func $l_reopen)))
  (core instance $envi (export "mem" (memory $m "mem")))
  (core instance $a (instantiate $A (with "env" (instance $envi))
      (with "test:host/api@0.1.0" (instance $host))))
  (func (export "run-echo") (result u32) (canon lift (core func $a "run-echo")))
  (func (export "run-sum") (result u32) (canon lift (core func $a "run-sum")))
  (func (export "run-pair") (result u32) (canon lift (core func $a "run-pair")))
  (func (export "unused") (result u32) (canon lift (core func $a "unused"))))"#;

/// `get` returns a record the interface `use`s from another interface: an
/// outer alias inside the instance type, which meld does not resolve. `plain`
/// is the control in the same interface.
const OUTER: &str = r#"(component
  (import "test:host/types@0.1.0" (instance $t
    (type $r (record (field "a" u32)))
    (export "t" (type (eq $r)))))
  (alias export $t "t" (type $tt))
  (import "test:host/other@0.1.0" (instance $o
    (alias outer 1 $tt (type))
    (export "t" (type (eq 0)))
    (export "get" (func (result 1)))
    (export "plain" (func (param "x" u32) (result u32)))))
  (core module $A
    (import "test:host/other@0.1.0" "get" (func $get (result i32)))
    (import "test:host/other@0.1.0" "plain" (func $plain (param i32) (result i32)))
    (func (export "run") (result i32) call $get i32.const 1 call $plain i32.add))
  (alias export $o "get" (func $f_get))
  (alias export $o "plain" (func $f_plain))
  (core func $l_get (canon lower (func $f_get)))
  (core func $l_plain (canon lower (func $f_plain)))
  (core instance $host (export "get" (func $l_get)) (export "plain" (func $l_plain)))
  (core instance $a (instantiate $A (with "test:host/other@0.1.0" (instance $host))))
  (func (export "run") (result u32) (canon lift (core func $a "run"))))"#;

const STRATEGIES: [MemoryStrategy; 2] = [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory];

fn fuse(bytes: &[u8], strategy: MemoryStrategy, manifest: bool) -> (Vec<u8>, Vec<ImportMapEntry>) {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: strategy,
        attestation: false,
        reproducible: true,
        signature_manifest: manifest,
        output_format: OutputFormat::CoreModule,
        ..Default::default()
    });
    fuser
        .add_component_named(bytes, Some("guest"))
        .expect("fixture parses");
    let (out, stats) = fuser.fuse_with_stats().expect("fusion succeeds");
    (out, stats.import_map)
}

fn manifest_json(fused: &[u8]) -> Option<Vec<u8>> {
    for payload in Parser::new(0).parse_all(fused) {
        if let Ok(Payload::CustomSection(reader)) = payload
            && reader.name() == signature_manifest::SECTION_NAME
        {
            return Some(reader.data().to_vec());
        }
    }
    None
}

fn read_manifest(fused: &[u8]) -> SignatureManifest {
    let json = manifest_json(fused).expect("the manifest section is present");
    serde_json::from_slice(&json).expect("manifest is valid JSON")
}

/// The fused module's function imports with their core types, read by this
/// test's own parse of the type and import sections.
fn emitted_func_imports(bytes: &[u8]) -> Vec<(String, String, Vec<String>, Vec<String>)> {
    let name = |t: &wasmparser::ValType| match t {
        wasmparser::ValType::I32 => "i32",
        wasmparser::ValType::I64 => "i64",
        wasmparser::ValType::F32 => "f32",
        wasmparser::ValType::F64 => "f64",
        _ => "other",
    };
    let mut types: Vec<(Vec<String>, Vec<String>)> = Vec::new();
    let mut out = Vec::new();
    for p in Parser::new(0).parse_all(bytes) {
        match p.unwrap() {
            Payload::TypeSection(r) => {
                for st in r.into_iter_err_on_gc_types() {
                    let ft = st.unwrap();
                    types.push((
                        ft.params().iter().map(|t| name(t).to_string()).collect(),
                        ft.results().iter().map(|t| name(t).to_string()).collect(),
                    ));
                }
            }
            Payload::ImportSection(r) => {
                for i in r.into_imports() {
                    let i = i.unwrap();
                    if let TypeRef::Func(t) | TypeRef::FuncExact(t) = i.ty {
                        let (p, r) = types[t as usize].clone();
                        out.push((i.module.to_string(), i.name.to_string(), p, r));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn exports_of(bytes: &[u8]) -> Vec<(String, wasmparser::ExternalKind)> {
    let mut out = Vec::new();
    for p in Parser::new(0).parse_all(bytes) {
        if let Payload::ExportSection(r) = p.unwrap() {
            for e in r {
                let e = e.unwrap();
                out.push((e.name.to_string(), e.kind));
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// An independent Canonical ABI flattening (CanonicalABI.md `flatten_type`),
// over a WIT tree written by hand below. It shares no code with meld.

#[derive(Clone)]
enum W {
    U32,
    Bool,
    Str,
    /// `list<T>`: flattens to (ptr, len) whatever T is.
    List,
    Record(Vec<W>),
    Tuple(Vec<W>),
    Result(Option<Box<W>>, Option<Box<W>>),
    Handle,
}

fn join(a: &'static str, b: &'static str) -> &'static str {
    if a == b {
        a
    } else if (a == "i32" && b == "f32") || (a == "f32" && b == "i32") {
        "i32"
    } else {
        "i64"
    }
}

fn flatten(t: &W) -> Vec<&'static str> {
    match t {
        W::U32 | W::Bool | W::Handle => vec!["i32"],
        W::Str | W::List => vec!["i32", "i32"],
        W::Record(fs) | W::Tuple(fs) => fs.iter().flat_map(flatten).collect(),
        W::Result(ok, err) => {
            let mut joined: Vec<&'static str> = Vec::new();
            for case in [ok, err].into_iter().flatten() {
                for (i, ft) in flatten(case).into_iter().enumerate() {
                    if i < joined.len() {
                        joined[i] = join(joined[i], ft);
                    } else {
                        joined.push(ft);
                    }
                }
            }
            let mut out = vec!["i32"];
            out.extend(joined);
            out
        }
    }
}

const MAX_FLAT_PARAMS: usize = 16;
const MAX_FLAT_RESULTS: usize = 1;

/// `flatten_functype(ft, 'lower')` for a synchronous lower: the core type the
/// guest calls, the flat counts before the limits apply, and whether results
/// come back through a pointer the guest passes last.
fn lower_functype(params: &[W], result: Option<&W>) -> (Vec<String>, Vec<String>, u32, u32, bool) {
    let flat_params: Vec<&str> = params.iter().flat_map(flatten).collect();
    let flat_results: Vec<&str> = result.map(flatten).unwrap_or_default();
    let (np, nr) = (flat_params.len() as u32, flat_results.len() as u32);
    let mut core_params: Vec<String> = if flat_params.len() > MAX_FLAT_PARAMS {
        vec!["i32".into()]
    } else {
        flat_params.iter().map(|s| s.to_string()).collect()
    };
    let retptr = flat_results.len() > MAX_FLAT_RESULTS;
    let core_results = if retptr {
        core_params.push("i32".into());
        Vec::new()
    } else {
        flat_results.iter().map(|s| s.to_string()).collect()
    };
    (core_params, core_results, np, nr, retptr)
}

struct Expect {
    function: &'static str,
    params: Vec<(&'static str, &'static str, W)>,
    result: Option<(&'static str, W)>,
    needs_realloc_named: bool,
    has_memory: bool,
}

fn expected_api() -> Vec<Expect> {
    let rec = W::Record(vec![W::Str, W::U32]);
    vec![
        Expect {
            function: "echo",
            params: vec![("s", "string", W::Str)],
            result: Some(("string", W::Str)),
            needs_realloc_named: true,
            has_memory: true,
        },
        Expect {
            function: "sum",
            params: vec![("xs", "list<u32>", W::List)],
            result: Some(("u32", W::U32)),
            needs_realloc_named: true,
            has_memory: true,
        },
        Expect {
            function: "weigh",
            params: vec![("r", "record { name: string, n: u32 }", rec)],
            result: Some(("u32", W::U32)),
            needs_realloc_named: true,
            has_memory: true,
        },
        Expect {
            function: "check",
            params: vec![("ok", "bool", W::Bool)],
            result: Some((
                "result<string, u32>",
                W::Result(Some(Box::new(W::Str)), Some(Box::new(W::U32))),
            )),
            needs_realloc_named: true,
            has_memory: true,
        },
        Expect {
            function: "pair",
            params: vec![("a", "u32", W::U32)],
            result: Some(("tuple<u32, u32>", W::Tuple(vec![W::U32, W::U32]))),
            needs_realloc_named: false,
            has_memory: true,
        },
        Expect {
            function: "reopen",
            params: vec![("f", "borrow<file>", W::Handle)],
            result: Some(("own<file>", W::Handle)),
            needs_realloc_named: false,
            has_memory: false,
        },
    ]
}

fn entry<'a>(m: &'a SignatureManifest, function: &str) -> &'a ImportSignature {
    m.imports
        .iter()
        .find(|i| i.function == function)
        .unwrap_or_else(|| {
            panic!(
                "no import entry for `{function}`: imports {:?}, omitted {:?}",
                m.imports, m.omitted_imports
            )
        })
}

/// Items 1, 2 and 4: names, WIT, core read back from the bytes, flat counts
/// and `retptr` against this file's own flattening.
// rivet: verifies SR-174
#[test]
fn each_residual_import_is_described_from_the_emitted_bytes() {
    let bytes = wat::parse_str(API).unwrap();
    for strategy in STRATEGIES {
        let (fused, _) = fuse(&bytes, strategy, true);
        let m = read_manifest(&fused);
        assert_eq!(m.version, 1, "{strategy:?}");
        assert!(
            m.omitted_imports.is_empty(),
            "{strategy:?}: nothing here is unresolvable: {:?}",
            m.omitted_imports
        );
        let emitted = emitted_func_imports(&fused);
        assert_eq!(
            m.imports.len(),
            6,
            "{strategy:?}: six lowered host functions, got {:?}",
            m.imports
        );

        for e in expected_api() {
            let got = entry(&m, e.function);
            // Item 4: the interface as the guest imported it, no `$N`.
            assert_eq!(got.interface.as_deref(), Some("test:host/api@0.1.0"));
            assert!(!got.interface.as_deref().unwrap().contains('$'));

            // The WIT, rendered structurally; handles name the resource.
            let wit_params: Vec<(String, String)> = e
                .params
                .iter()
                .map(|(n, r, _)| (n.to_string(), r.to_string()))
                .collect();
            assert_eq!(got.wit.params, wit_params, "{}", e.function);
            assert_eq!(
                got.wit.result.as_deref(),
                e.result.as_ref().map(|(r, _)| *r),
                "{}",
                e.function
            );

            // Item 1: core equals the emitted import's own type.
            let (_, _, p, r) = emitted
                .iter()
                .find(|(module, field, _, _)| *module == got.module && *field == got.field)
                .unwrap_or_else(|| {
                    panic!(
                        "{}::{} is not imported by the module",
                        got.module, got.field
                    )
                });
            assert_eq!(&got.core.params, p, "{} core params", e.function);
            assert_eq!(&got.core.results, r, "{} core results", e.function);

            // Item 2: an independent flattening of the WIT agrees.
            let params: Vec<W> = e.params.iter().map(|(_, _, w)| w.clone()).collect();
            let (cp, cr, np, nr, retptr) =
                lower_functype(&params, e.result.as_ref().map(|(_, w)| w));
            assert_eq!(got.flat_param_count, np, "{} flat params", e.function);
            assert_eq!(got.flat_result_count, nr, "{} flat results", e.function);
            assert_eq!(got.retptr, retptr, "{} retptr", e.function);
            assert_eq!((&cp, &cr), (p, r), "{}: reference vs emitted", e.function);

            assert!(!got.async_, "{}", e.function);
            assert_eq!(got.callback, None, "{}", e.function);
            assert_eq!(got.memory.is_some(), e.has_memory, "{}", e.function);
            assert_eq!(
                got.realloc.is_some(),
                e.needs_realloc_named,
                "{}",
                e.function
            );
        }
        // The retptr cases this fixture is built to carry.
        for f in ["echo", "check", "pair"] {
            assert!(entry(&m, f).retptr, "{f} returns through a pointer");
        }
    }
}

/// Item 3: memory, encoding and allocator are the `--emit-import-map` answer
/// for the same import, and name exports the fused module really has.
// rivet: verifies SR-174
#[test]
fn canonical_options_are_the_import_map_answer() {
    let bytes = wat::parse_str(API).unwrap();
    for strategy in STRATEGIES {
        let (fused, map) = fuse(&bytes, strategy, true);
        let m = read_manifest(&fused);
        let exports = exports_of(&fused);
        let has = |name: &str, kind: wasmparser::ExternalKind| {
            exports.iter().any(|(n, k)| n == name && *k == kind)
        };
        for got in &m.imports {
            let e = map
                .iter()
                .find(|e| e.module == got.module && e.name == got.field)
                .unwrap_or_else(|| panic!("no import-map entry for {}", got.field));
            let memory = match &e.memory {
                LowerOption::Present(r) => r.export.clone(),
                LowerOption::Absent => None,
                LowerOption::Unknown(why) => panic!("{}: map says unknown: {why}", got.field),
            };
            let realloc = match &e.realloc {
                LowerOption::Present(r) => r.export.clone(),
                LowerOption::Absent => None,
                LowerOption::Unknown(why) => panic!("{}: map says unknown: {why}", got.field),
            };
            let encoding = match &e.encoding {
                LowerOption::Present(s) => Some(s.to_string()),
                LowerOption::Absent => None,
                LowerOption::Unknown(why) => panic!("{}: map says unknown: {why}", got.field),
            };
            assert_eq!(got.memory, memory, "{strategy:?} {}", got.field);
            assert_eq!(got.realloc, realloc, "{strategy:?} {}", got.field);
            assert_eq!(got.string_encoding, encoding, "{strategy:?} {}", got.field);
            assert_eq!(got.string_encoding.as_deref(), Some("utf8"));
            if let Some(mem) = &got.memory {
                assert!(has(mem, wasmparser::ExternalKind::Memory), "{mem} exported");
            }
            if let Some(f) = &got.realloc {
                assert!(has(f, wasmparser::ExternalKind::Func), "{f} exported");
            }
        }
    }
}

/// Item 5: an import whose type goes through an outer alias (`use` across
/// interfaces) is listed with a reason, never described by a guess. The
/// control in the same interface is described.
// rivet: verifies SR-174
#[test]
fn an_unresolvable_import_type_is_omitted_with_a_reason() {
    let bytes = wat::parse_str(OUTER).unwrap();
    for strategy in STRATEGIES {
        let (fused, _) = fuse(&bytes, strategy, true);
        let m = read_manifest(&fused);
        assert!(
            m.imports.iter().all(|i| i.function != "get"),
            "{strategy:?}: `get` must not be described: {:?}",
            m.imports
        );
        let omitted = m
            .omitted_imports
            .iter()
            .find(|o| o.field.starts_with("get"))
            .unwrap_or_else(|| panic!("{strategy:?}: `get` is not listed: {m:?}"));
        assert!(!omitted.reason.is_empty());
        assert!(omitted.module.starts_with("test:host/other@0.1.0"));
        let plain = entry(&m, "plain");
        assert_eq!(plain.wit.params, vec![("x".to_string(), "u32".to_string())]);
        assert_eq!(plain.wit.result.as_deref(), Some("u32"));
        assert_eq!(plain.interface.as_deref(), Some("test:host/other@0.1.0"));
    }
}

/// Item 5: the new keys are always serialized, even empty, and the version
/// stays 1 (released kiln readers refuse any other).
// rivet: verifies SR-174
#[test]
fn imports_keys_are_always_serialized_under_version_1() {
    // No residual imports at all.
    let none = wat::parse_str(
        r#"(component
          (core module $A (func (export "run") (result i32) i32.const 7))
          (core instance $a (instantiate $A))
          (func (export "run") (result u32) (canon lift (core func $a "run"))))"#,
    )
    .unwrap();
    let (fused, _) = fuse(&none, MemoryStrategy::MultiMemory, true);
    let json = String::from_utf8(manifest_json(&fused).unwrap()).unwrap();
    assert!(json.contains("\"imports\":[]"), "{json}");
    assert!(json.contains("\"omitted_imports\":[]"), "{json}");
    assert!(json.contains("\"version\":1"), "{json}");

    // `async` is the wire key, not the Rust field name.
    let (fused, _) = fuse(
        &wat::parse_str(API).unwrap(),
        MemoryStrategy::MultiMemory,
        true,
    );
    let v: serde_json::Value = serde_json::from_slice(&manifest_json(&fused).unwrap()).unwrap();
    let first = &v["imports"][0];
    for key in [
        "module",
        "field",
        "interface",
        "function",
        "wit",
        "core",
        "flat_param_count",
        "flat_result_count",
        "retptr",
        "memory",
        "string_encoding",
        "realloc",
        "async",
        "callback",
    ] {
        assert!(first.get(key).is_some(), "key `{key}` missing: {first}");
    }
    assert!(first.get("async_").is_none(), "{first}");
    assert!(first.get("post_return").is_none(), "{first}");
}

/// Item 5: the export entries of an exports-only fixture are byte-identical to
/// what meld emitted before SR-174 (pinned from the parent commit's CLI).
// rivet: verifies SR-174
#[test]
fn export_entries_are_unchanged() {
    let path = format!(
        "{}/../tests/wit_bindgen/fixtures/compose_record_use_wide/composed_wide_use.wasm",
        env!("CARGO_MANIFEST_DIR")
    );
    let bytes = std::fs::read(&path).unwrap_or_else(|e| {
        panic!("{path}: {e} — every fixture a test reads is tracked in the repository (SR-85)")
    });
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        reproducible: true,
        signature_manifest: true,
        ..Default::default()
    });
    fuser
        .add_component_named(&bytes, Some("composed_wide_use"))
        .unwrap();
    let fused = fuser.fuse().unwrap();
    let json = String::from_utf8(manifest_json(&fused).unwrap()).unwrap();
    let prefix = format!("{{\"version\":1,\"exports\":{PINNED_EXPORTS},");
    assert!(
        json.starts_with(&prefix),
        "the exports array changed; pinned:\n{PINNED_EXPORTS}\ngot:\n{json}"
    );
}

const PINNED_EXPORTS: &str = r#"[{"export":"golden:wide/lib@0.1.0#tick","wit":{"params":[["s","record { f1: f32, f2: f32, f3: f32, f4: f32, f5: f32, f6: f32, f7: f32, f8: f32, f9: f32, f10: f32, f11: f32, f12: f32, f13: f32, f14: f32 }"],["sp","record { r1: f32, r2: f32, r3: f32, r4: f32 }"]],"result":"record { o1: f32, o2: f32, o3: f32, o4: f32 }"},"core":{"params":["i32"],"results":["i32"]},"flat_param_count":18,"needs":{"memory":true,"realloc":true},"memory":"memory","realloc":"cabi_realloc","post_return":null,"return_area":{"size":16,"align":4,"layout":[{"offset":0,"field":"o1","size":4,"type":"f32"},{"offset":4,"field":"o2","size":4,"type":"f32"},{"offset":8,"field":"o3","size":4,"type":"f32"},{"offset":12,"field":"o4","size":4,"type":"f32"}]}},{"export":"golden:wideapp/runner@0.1.0#run","wit":{"params":[],"result":"f32"},"core":{"params":[],"results":["f32"]},"flat_param_count":0,"needs":{"memory":false,"realloc":false},"memory":null,"realloc":null,"post_return":null,"return_area":null}]"#;

// ---------------------------------------------------------------------------
// Item 6: a host built only from the manifest entry, against wasmtime's
// component model running the unfused component.

fn echo_host(s: &str) -> String {
    format!("<{s}>")
}

fn pair_host(a: u32) -> (u32, u32) {
    (a + 1, a * 2)
}

fn run_unfused(bytes: &[u8], export: &str) -> u32 {
    use wasmtime::component::{Component, Linker};
    let engine = wasmtime::Engine::default();
    let component = Component::new(&engine, bytes).expect("component compiles");
    let mut linker = Linker::<()>::new(&engine);
    {
        let mut inst = linker.instance("test:host/api@0.1.0").unwrap();
        inst.func_wrap("echo", |_, (s,): (String,)| Ok((echo_host(&s),)))
            .unwrap();
        inst.func_wrap("sum", |_, (xs,): (Vec<u32>,)| Ok((xs.iter().sum::<u32>(),)))
            .unwrap();
        inst.func_wrap("pair", |_, (a,): (u32,)| Ok((pair_host(a),)))
            .unwrap();
    }
    linker.define_unknown_imports_as_traps(&component).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component).unwrap();
    let f = instance
        .get_typed_func::<(), (u32,)>(&mut store, export)
        .unwrap();
    f.call(&mut store, ()).unwrap().0
}

fn val_type(s: &str) -> wasmtime::ValType {
    match s {
        "i32" => wasmtime::ValType::I32,
        "i64" => wasmtime::ValType::I64,
        "f32" => wasmtime::ValType::F32,
        "f64" => wasmtime::ValType::F64,
        other => panic!("unexpected core type {other}"),
    }
}

/// Read a `(ptr, len)` utf8 string out of the memory the entry names.
fn read_string(
    caller: &mut wasmtime::Caller<'_, ()>,
    e: &ImportSignature,
    ptr: i32,
    len: i32,
) -> String {
    assert_eq!(e.string_encoding.as_deref(), Some("utf8"));
    let mem = caller
        .get_export(e.memory.as_deref().expect("entry names a memory"))
        .and_then(|x| x.into_memory())
        .expect("the named memory is exported");
    let mut buf = vec![0u8; len as usize];
    mem.read(&caller, ptr as usize, &mut buf).unwrap();
    String::from_utf8(buf).unwrap()
}

fn write_words(caller: &mut wasmtime::Caller<'_, ()>, e: &ImportSignature, at: i32, words: &[u32]) {
    let mem = caller
        .get_export(e.memory.as_deref().unwrap())
        .and_then(|x| x.into_memory())
        .unwrap();
    for (i, w) in words.iter().enumerate() {
        mem.write(&mut *caller, at as usize + 4 * i, &w.to_le_bytes())
            .unwrap();
    }
}

/// Place `bytes` in guest memory through the allocator the entry names.
fn alloc_bytes(caller: &mut wasmtime::Caller<'_, ()>, e: &ImportSignature, bytes: &[u8]) -> i32 {
    let realloc = caller
        .get_export(e.realloc.as_deref().expect("entry names an allocator"))
        .and_then(|x| x.into_func())
        .expect("the named allocator is exported")
        .typed::<(i32, i32, i32, i32), i32>(&*caller)
        .unwrap();
    let ptr = realloc
        .call(&mut *caller, (0, 0, 1, bytes.len() as i32))
        .unwrap();
    let mem = caller
        .get_export(e.memory.as_deref().unwrap())
        .and_then(|x| x.into_memory())
        .unwrap();
    mem.write(&mut *caller, ptr as usize, bytes).unwrap();
    ptr
}

fn run_fused(fused: &[u8], m: &SignatureManifest, export: &str) -> u32 {
    let mut cfg = wasmtime::Config::new();
    cfg.wasm_multi_memory(true);
    let engine = wasmtime::Engine::new(&cfg).unwrap();
    let module = wasmtime::Module::new(&engine, fused).expect("fused module validates");
    let mut linker = wasmtime::Linker::<()>::new(&engine);
    for e in &m.imports {
        let ty = wasmtime::FuncType::new(
            &engine,
            e.core.params.iter().map(|s| val_type(s)),
            e.core.results.iter().map(|s| val_type(s)),
        );
        let entry = e.clone();
        match (
            e.function.as_str(),
            e.wit.params.as_slice(),
            e.wit.result.as_deref(),
        ) {
            // string -> string: args are (ptr, len); the result goes through
            // the allocator, and its (ptr, len) to the retptr passed last.
            ("echo", [(_, t)], Some("string")) if t == "string" => {
                assert!(entry.retptr && entry.flat_param_count == 2);
                linker
                    .func_new(&e.module, &e.field, ty, move |mut caller, args, _| {
                        let s = read_string(
                            &mut caller,
                            &entry,
                            args[0].unwrap_i32(),
                            args[1].unwrap_i32(),
                        );
                        let out = echo_host(&s);
                        let ptr = alloc_bytes(&mut caller, &entry, out.as_bytes());
                        let retptr = args[args.len() - 1].unwrap_i32();
                        write_words(&mut caller, &entry, retptr, &[ptr as u32, out.len() as u32]);
                        Ok(())
                    })
                    .unwrap();
            }
            ("sum", [(_, t)], Some("u32")) if t == "list<u32>" => {
                assert!(!entry.retptr);
                linker
                    .func_new(&e.module, &e.field, ty, move |mut caller, args, results| {
                        let mem = caller
                            .get_export(entry.memory.as_deref().unwrap())
                            .and_then(|x| x.into_memory())
                            .unwrap();
                        let (ptr, len) = (args[0].unwrap_i32(), args[1].unwrap_i32());
                        let mut buf = vec![0u8; 4 * len as usize];
                        mem.read(&caller, ptr as usize, &mut buf).unwrap();
                        let xs: Vec<u32> = buf
                            .chunks(4)
                            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
                            .collect();
                        results[0] = wasmtime::Val::I32(xs.iter().sum::<u32>() as i32);
                        let _ = &mut caller;
                        Ok(())
                    })
                    .unwrap();
            }
            // u32 -> tuple<u32, u32>: two flat results, so a retptr.
            ("pair", [(_, t)], Some("tuple<u32, u32>")) if t == "u32" => {
                assert!(entry.retptr && entry.realloc.is_none());
                linker
                    .func_new(&e.module, &e.field, ty, move |mut caller, args, _| {
                        let (a, b) = pair_host(args[0].unwrap_i32() as u32);
                        let retptr = args[args.len() - 1].unwrap_i32();
                        write_words(&mut caller, &entry, retptr, &[a, b]);
                        Ok(())
                    })
                    .unwrap();
            }
            _ => {}
        }
    }
    linker.define_unknown_imports_as_traps(&module).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &module).unwrap();
    let f = instance
        .get_typed_func::<(), i32>(&mut store, export)
        .unwrap();
    f.call(&mut store, ()).unwrap() as u32
}

/// Item 6: string in / string out (allocator + retptr), a list argument, and a
/// two-value result through the retptr, each served by a host that knows only
/// the manifest entry, give the unfused component's answer.
// rivet: verifies SR-174
#[test]
fn a_host_built_from_the_entry_gives_the_unfused_answer() {
    let bytes = wat::parse_str(API).unwrap();
    let expected_echo = {
        // "<hello>": 7 bytes.
        let s = echo_host("hello");
        let mut acc = s.len() as u32 * 100_000;
        for (i, b) in s.bytes().enumerate() {
            acc += b as u32 * (i as u32 + 1);
        }
        acc
    };
    for strategy in STRATEGIES {
        let (fused, _) = fuse(&bytes, strategy, true);
        let m = read_manifest(&fused);
        for (export, want) in [
            ("run-echo", Some(expected_echo)),
            ("run-sum", Some(46)),
            ("run-pair", Some(6010)),
        ] {
            let unfused = run_unfused(&bytes, export);
            if let Some(w) = want {
                assert_eq!(unfused, w, "guard: the unfused reference for {export}");
            }
            let fused_answer = run_fused(&fused, &m, export);
            assert_eq!(
                fused_answer, unfused,
                "{strategy:?} {export}: manifest-driven host vs unfused component"
            );
        }
    }
}
