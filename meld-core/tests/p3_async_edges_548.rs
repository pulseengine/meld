//! ADR-10 step 3 (#548): async-lower calls between fused components become
//! `pulseengine:async-edges` entries with a start and a return adapter.
//!
//! The runtime half (kiln-async driving the subtask) is not in this repo, so
//! the execution oracle here runs the adapters themselves under wasmtime: the
//! start adapter must hand the callee's packed i32 back unchanged, the callee's
//! `[task-return]` must receive the computed result, and the return adapter
//! must store it into the caller's memory at `retptr`.

use std::sync::{Arc, Mutex};

use meld_core::{Fuser, FuserConfig, MemoryStrategy};

/// Callee: `add: async func(a: u32, b: u32) -> u32`, callback ABI. The lift
/// calls `task.return(a + b)` and returns 0 (EXIT).
const CALLEE: &str = r#"
(component
  (core module $m
    (import "" "task-return" (func $tr (param i32)))
    (func (export "[async-lift]local:t/i#add") (param i32 i32) (result i32)
      (call $tr (i32.add (local.get 0) (local.get 1)))
      i32.const 0)
    (func (export "[callback][async-lift]local:t/i#add")
      (param i32 i32 i32) (result i32) i32.const 0))
  (core func $tr (canon task.return (result u32)))
  (core instance $trs (export "task-return" (func $tr)))
  (core instance $ci (instantiate $m (with "" (instance $trs))))
  (type $ft (func async (param "a" u32) (param "b" u32) (result u32)))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift]local:t/i#add") async
      (callback (core func $ci "[callback][async-lift]local:t/i#add"))))
  (instance $inst (export "add" (func $f)))
  (export "local:t/i" (instance $inst)))
"#;

/// The same callee lifted without `callback` (stackful async).
const STACKFUL_CALLEE: &str = r#"
(component
  (core module $m
    (func (export "[async-lift-stackful]local:t/i#add") (param i32 i32)))
  (core instance $ci (instantiate $m))
  (type $ft (func async (param "a" u32) (param "b" u32) (result u32)))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift-stackful]local:t/i#add") async))
  (instance $inst (export "add" (func $f)))
  (export "local:t/i" (instance $inst)))
"#;

/// Caller: lowers `add` with the async option. Core import
/// `[async-lower]add: (a, b, retptr) -> status`.
const CALLER: &str = r#"
(component
  (import "local:t/i" (instance $i
    (export "add" (func async (param "a" u32) (param "b" u32) (result u32)))))
  (alias export $i "add" (func $f))
  (core module $mm (memory (export "mem") 1))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "mem" (core memory $mem))
  (core func $lf (canon lower (func $f) async (memory $mem)))
  (core module $m
    (import "local:t/i" "[async-lower]add" (func (param i32 i32 i32) (result i32)))
    (import "env" "mem" (memory 1))
    (func (export "run")))
  (core instance $imp (export "[async-lower]add" (func $lf)))
  (core instance $env (export "mem" (memory $mem)))
  (core instance $ci (instantiate $m
    (with "local:t/i" (instance $imp))
    (with "env" (instance $env)))))
"#;

fn fuse_with(config: FuserConfig, components: &[&str]) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        attestation: false,
        ..config
    });
    for wat in components {
        let bytes = wat::parse_str(wat).expect("fixture parses");
        fuser.add_component(&bytes).map_err(|e| e.to_string())?;
    }
    fuser.fuse().map_err(|e| e.to_string())
}

fn fuse(components: &[&str]) -> Result<Vec<u8>, String> {
    fuse_with(
        FuserConfig {
            memory_strategy: MemoryStrategy::MultiMemory,
            ..Default::default()
        },
        components,
    )
}

fn section(core: &[u8]) -> Option<Vec<u8>> {
    wasmparser::Parser::new(0)
        .parse_all(core)
        .find_map(|p| match p {
            Ok(wasmparser::Payload::CustomSection(c)) if c.name() == "pulseengine:async-edges" => {
                Some(c.data().to_vec())
            }
            _ => None,
        })
}

/// A minimal reader for the v1 layout (meld#548, seam meld-kiln/async-edges),
/// written from the spec rather than from meld's encoder.
struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn u8(&mut self) -> u8 {
        let v = self.b[self.at];
        self.at += 1;
        v
    }
    fn uleb(&mut self) -> u32 {
        let (mut v, mut shift) = (0u32, 0);
        loop {
            let byte = self.u8();
            v |= u32::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return v;
            }
            shift += 7;
        }
    }
    fn name(&mut self) -> String {
        let len = self.uleb() as usize;
        let s = std::str::from_utf8(&self.b[self.at..self.at + len])
            .expect("utf-8")
            .to_string();
        self.at += len;
        s
    }
}

#[derive(Debug, PartialEq)]
struct Edge {
    caller: u32,
    import: (String, String),
    callee: u32,
    start: String,
    callback: String,
    ret: String,
    param_kind: u8,
    param_count: u32,
    retptr: u8,
    results: Vec<u8>,
}

fn decode(b: &[u8]) -> ([u32; 6], Vec<Edge>, u32) {
    let mut r = Reader { b, at: 0 };
    let header = [r.uleb(), r.uleb(), r.uleb(), r.uleb(), r.uleb(), r.uleb()];
    let n = r.uleb();
    let edges = (0..n)
        .map(|_| Edge {
            caller: r.uleb(),
            import: (r.name(), r.name()),
            callee: r.uleb(),
            start: r.name(),
            callback: r.name(),
            ret: r.name(),
            param_kind: r.u8(),
            param_count: r.uleb(),
            retptr: r.u8(),
            results: {
                let k = r.uleb();
                (0..k).map(|_| r.u8()).collect()
            },
        })
        .collect();
    // v3 type entries (meld#692): read through them so trailing bytes show.
    let types = r.uleb();
    for _ in 0..types {
        r.u8(); // kind
        r.uleb(); // component
        r.uleb(); // elem_size
        r.uleb(); // elem_align
        if r.u8() == 1 {
            r.uleb(); // memory
        }
        r.name(); // adapter
        for _ in 0..r.uleb() {
            r.name();
            r.name();
        }
    }
    assert_eq!(r.at, b.len(), "no trailing bytes");
    (header, edges, types)
}

// rivet: verifies SWV-149
#[test]
fn edge_section_is_versioned_and_names_exports() {
    let core = fuse(&[CALLER, CALLEE]).expect("fuses");
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&core)
        .expect("fused module validates");
    let (header, edges, types) = decode(&section(&core).expect("section present"));
    assert_eq!(
        header,
        [3, 0, 1, 8, 4, 16],
        "version, flags, max_edges, default bounds"
    );
    assert_eq!(types, 0);
    assert_eq!(
        edges,
        vec![Edge {
            caller: 0,
            import: ("local:t/i".into(), "[async-lower]add".into()),
            callee: 1,
            start: "pulseengine:async-edge/0/start".into(),
            callback: "pulseengine:async-edge/0/callback".into(),
            ret: "pulseengine:async-edge/0/return".into(),
            param_kind: 0,
            param_count: 2,
            retptr: 1,
            results: vec![0x7f],
        }]
    );

    // Every name the section gives is exported with the core type kiln checks.
    let module = wasmparser::Parser::new(0);
    let mut exports = Vec::new();
    let mut imports = Vec::new();
    for p in module.parse_all(&core) {
        match p.expect("parses") {
            wasmparser::Payload::ExportSection(r) => {
                for e in r {
                    let e = e.unwrap();
                    exports.push(e.name.to_string());
                }
            }
            wasmparser::Payload::ImportSection(r) => {
                for i in r.into_imports() {
                    let i = i.unwrap();
                    imports.push((i.module.to_string(), i.name.to_string()));
                }
            }
            _ => {}
        }
    }
    for name in [&edges[0].start, &edges[0].callback, &edges[0].ret] {
        assert!(exports.contains(name), "{name} exported: {exports:?}");
    }
    assert!(
        imports.contains(&edges[0].import),
        "the section's import is an import of the module, exactly: {imports:?}"
    );
}

// rivet: verifies SWV-149
#[test]
fn start_adapter_returns_the_packed_code_unchanged() {
    use wasmtime::{Config, Engine, Linker, Module, Store, Val};

    let core = fuse(&[CALLER, CALLEE]).expect("fuses");
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config).unwrap();
    let module = Module::new(&engine, &core).unwrap();

    // Every import traps, except the callee's `[task-return]`, which records
    // its argument: that is what kiln routes to the return adapter.
    let returned: Arc<Mutex<Vec<i32>>> = Arc::default();
    let mut linker: Linker<()> = Linker::new(&engine);
    for imp in module.imports() {
        let wasmtime::ExternType::Func(ty) = imp.ty() else {
            panic!(
                "unexpected non-function import {}::{}",
                imp.module(),
                imp.name()
            );
        };
        let name = format!("{}::{}", imp.module(), imp.name());
        let record = name.contains("task-return");
        let returned = returned.clone();
        linker
            .func_new(imp.module(), imp.name(), ty, move |_, args, _| {
                if record {
                    returned.lock().unwrap().push(args[0].unwrap_i32());
                    Ok(())
                } else {
                    Err(wasmtime::Error::msg(format!("unexpected call to {name}")))
                }
            })
            .unwrap();
    }
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &module).unwrap();

    let start = instance
        .get_func(&mut store, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut out = [Val::I32(-1)];
    start
        .call(&mut store, &[Val::I32(40), Val::I32(2)], &mut out)
        .unwrap();
    assert_eq!(out[0].unwrap_i32(), 0, "the callee's EXIT code, unchanged");
    assert_eq!(*returned.lock().unwrap(), vec![42], "task.return got a + b");

    // The return adapter stores the result into the caller's memory.
    let ret = instance
        .get_func(&mut store, "pulseengine:async-edge/0/return")
        .unwrap();
    ret.call(&mut store, &[Val::I32(64), Val::I32(42)], &mut [])
        .unwrap();
    let memories: Vec<_> = instance
        .exports(&mut store)
        .filter_map(|e| e.into_memory())
        .collect();
    let written: Vec<_> = memories
        .iter()
        .filter(|m| {
            let mut b = [0u8; 4];
            m.read(&store, 64, &mut b).is_ok() && i32::from_le_bytes(b) == 42
        })
        .collect();
    assert_eq!(
        written.len(),
        1,
        "exactly one exported memory holds the result at retptr ({} exported)",
        memories.len()
    );
}

// rivet: verifies SWV-149
#[test]
fn non_callback_async_lift_edge_is_refused() {
    // meld's parser does not enable the stackful-async feature, so the callee
    // is refused when it is added, before resolution reaches the edge check
    // (`extract_async_edges` refuses a callback-less lift as well, should the
    // parser ever accept one).
    let err = fuse(&[CALLER, STACKFUL_CALLEE]).expect_err("stackful callee refused");
    assert!(err.contains("stackful"), "{err}");
}

// rivet: verifies SWV-149
#[test]
fn cross_domain_async_edge_is_refused() {
    let err = fuse_with(
        FuserConfig {
            memory_strategy: MemoryStrategy::MultiMemory,
            domains: vec![vec![0], vec![1]],
            ..Default::default()
        },
        &[CALLER, CALLEE],
    )
    .expect_err("an edge across domains is refused");
    assert!(err.contains("--domain"), "{err}");
}

// rivet: verifies SWV-149
#[test]
fn zero_bound_is_refused() {
    let err = fuse_with(
        FuserConfig {
            memory_strategy: MemoryStrategy::MultiMemory,
            async_bounds: meld_core::async_edges::AsyncBounds {
                subtasks: 0,
                ..Default::default()
            },
            ..Default::default()
        },
        &[CALLER, CALLEE],
    )
    .expect_err("a zero bound is refused");
    assert!(err.contains("--async-subtasks"), "{err}");
}

// rivet: verifies SWV-149
#[test]
fn edge_output_is_deterministic() {
    assert_eq!(fuse(&[CALLER, CALLEE]), fuse(&[CALLER, CALLEE]));
}

/// Callee for the copy tests: `echo: async func(s: string) -> string`. The
/// lift hands its argument straight to `task.return`, so the bytes the start
/// adapter copied in are the bytes the return adapter copies out.
const ECHO_CALLEE: &str = r#"
(component
  (core module $mm
    (memory (export "cmem") 1)
    (global $next (mut i32) (i32.const 2048))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
      (local $p i32)
      (local.set $p (global.get $next))
      (global.set $next (i32.add (global.get $next) (local.get 3)))
      (local.get $p)))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "cmem" (core memory $cmem))
  (alias core export $mi "cabi_realloc" (core func $crealloc))
  (core func $tr (canon task.return (result string) (memory $cmem)))
  (core module $m
    (import "" "task-return" (func $tr (param i32 i32)))
    (func (export "[async-lift]local:t/i#echo") (param i32 i32) (result i32)
      (call $tr (local.get 0) (local.get 1))
      i32.const 0)
    (func (export "[callback][async-lift]local:t/i#echo")
      (param i32 i32 i32) (result i32) i32.const 0))
  (core instance $trs (export "task-return" (func $tr)))
  (core instance $ci (instantiate $m (with "" (instance $trs))))
  (type $ft (func async (param "s" string) (result string)))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift]local:t/i#echo") async
      (memory $cmem) (realloc $crealloc)
      (callback (core func $ci "[callback][async-lift]local:t/i#echo"))))
  (instance $inst (export "echo" (func $f)))
  (export "local:t/i" (instance $inst)))
"#;

/// Caller for the copy tests: lowers `echo` with the async option. Core
/// import `[async-lower]echo: (ptr, len, retptr) -> status`.
const ECHO_CALLER: &str = r#"
(component
  (import "local:t/i" (instance $i
    (export "echo" (func async (param "s" string) (result string)))))
  (alias export $i "echo" (func $f))
  (core module $mm
    (memory (export "mem") 1)
    (global $next (mut i32) (i32.const 1024))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
      (local $p i32)
      (local.set $p (global.get $next))
      (global.set $next (i32.add (global.get $next) (local.get 3)))
      (local.get $p)))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "mem" (core memory $mem))
  (alias core export $mi "cabi_realloc" (core func $realloc))
  (core func $lf (canon lower (func $f) async (memory $mem) (realloc $realloc)))
  (core module $m
    (import "local:t/i" "[async-lower]echo" (func (param i32 i32 i32) (result i32)))
    (func (export "run")))
  (core instance $imp (export "[async-lower]echo" (func $lf)))
  (core instance $ci (instantiate $m (with "local:t/i" (instance $imp)))))
"#;

/// The fused module instantiated under wasmtime, with every import trapping
/// except `[task-return]`, which records its arguments.
type Returned = Arc<Mutex<Vec<Vec<i32>>>>;

/// An argument's low 32 bits (the tests here check i32 values only).
fn flat_bits(a: &wasmtime::Val) -> i32 {
    match a {
        wasmtime::Val::I32(x) => *x,
        wasmtime::Val::I64(x) => *x as i32,
        wasmtime::Val::F32(b) => *b as i32,
        wasmtime::Val::F64(b) => *b as i32,
        other => panic!("unexpected argument {other:?}"),
    }
}

fn instantiate(core: &[u8]) -> (wasmtime::Store<()>, wasmtime::Instance, Returned) {
    use wasmtime::{Config, Engine, Linker, Module, Store};
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config).unwrap();
    let module = Module::new(&engine, core).unwrap();
    let returned: Arc<Mutex<Vec<Vec<i32>>>> = Arc::default();
    let mut linker: Linker<()> = Linker::new(&engine);
    for imp in module.imports() {
        let wasmtime::ExternType::Func(ty) = imp.ty() else {
            panic!(
                "unexpected non-function import {}::{}",
                imp.module(),
                imp.name()
            );
        };
        let name = format!("{}::{}", imp.module(), imp.name());
        let record = name.contains("task-return");
        let returned = returned.clone();
        linker
            .func_new(imp.module(), imp.name(), ty, move |_, args, _| {
                if record {
                    returned
                        .lock()
                        .unwrap()
                        .push(args.iter().map(flat_bits).collect());
                    Ok(())
                } else {
                    Err(wasmtime::Error::msg(format!("unexpected call to {name}")))
                }
            })
            .unwrap();
    }
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &module).unwrap();
    (store, instance, returned)
}

// rivet: verifies SWV-150
#[test]
fn string_param_and_result_are_copied_between_memories() {
    use wasmtime::Val;

    let core = fuse(&[ECHO_CALLER, ECHO_CALLEE]).expect("fuses");
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&core)
        .expect("fused module validates");
    let (_, edges, _) = decode(&section(&core).expect("section present"));
    assert_eq!(
        (
            edges[0].param_count,
            edges[0].retptr,
            edges[0].results.clone()
        ),
        (2, 1, vec![0x7f, 0x7f]),
        "string param = 2 flat values, string result = (ptr, len)"
    );

    let (mut store, instance, returned) = instantiate(&core);
    let memory = |store: &mut wasmtime::Store<()>, name: &str| {
        instance
            .get_memory(&mut *store, name)
            .unwrap_or_else(|| panic!("memory `{name}` exported"))
    };
    let caller_mem = memory(&mut store, "mem");
    let callee_mem = instance
        .exports(&mut store)
        .filter_map(|e| e.into_memory())
        .collect::<Vec<_>>()
        .into_iter()
        .find(|m| m.data(&store).as_ptr() != caller_mem.data(&store).as_ptr())
        .expect("a second exported memory (the callee's)");

    // The caller's argument lives at 100 in the caller's memory.
    caller_mem.write(&mut store, 100, b"hello").unwrap();
    let start = instance
        .get_func(&mut store, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut out = [Val::I32(-1)];
    start
        .call(&mut store, &[Val::I32(100), Val::I32(5)], &mut out)
        .unwrap();
    assert_eq!(out[0].unwrap_i32(), 0, "the callee's EXIT code, unchanged");
    let got = returned.lock().unwrap().clone();
    assert_eq!(got.len(), 1, "task.return called once: {got:?}");
    let (cptr, clen) = (got[0][0], got[0][1]);
    assert_eq!(clen, 5);
    assert_eq!(cptr, 2048, "the copy went through the callee's realloc");
    let mut buf = [0u8; 5];
    callee_mem.read(&store, cptr as usize, &mut buf).unwrap();
    assert_eq!(
        &buf, b"hello",
        "the bytes were copied into the callee's memory"
    );

    // The return adapter copies the callee's bytes into the caller's memory
    // with the caller's realloc and writes (ptr, len) at retptr.
    let ret = instance
        .get_func(&mut store, "pulseengine:async-edge/0/return")
        .unwrap();
    ret.call(
        &mut store,
        &[Val::I32(200), Val::I32(cptr), Val::I32(clen)],
        &mut [],
    )
    .unwrap();
    let mut pair = [0u8; 8];
    caller_mem.read(&store, 200, &mut pair).unwrap();
    let rptr = i32::from_le_bytes(pair[..4].try_into().unwrap());
    let rlen = i32::from_le_bytes(pair[4..].try_into().unwrap());
    assert_eq!((rptr, rlen), (1024, 5), "allocated by the caller's realloc");
    caller_mem.read(&store, rptr as usize, &mut buf).unwrap();
    assert_eq!(&buf, b"hello");
}

// rivet: verifies SWV-150
#[test]
fn list_of_u32_is_copied_with_its_element_size() {
    use wasmtime::Val;

    let list = |s: &str| s.replace("string", "(list u32)");
    let core = fuse(&[&list(ECHO_CALLER), &list(ECHO_CALLEE)]).expect("fuses");
    let (mut store, instance, returned) = instantiate(&core);
    let caller_mem = instance.get_memory(&mut store, "mem").unwrap();
    let words: Vec<u8> = [7u32, 8, 0xdead_beef]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    caller_mem.write(&mut store, 100, &words).unwrap();
    let start = instance
        .get_func(&mut store, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut out = [Val::I32(-1)];
    start
        .call(&mut store, &[Val::I32(100), Val::I32(3)], &mut out)
        .unwrap();
    let got = returned.lock().unwrap().clone();
    assert_eq!(got[0][1], 3, "the length stays an element count");
    let ret = instance
        .get_func(&mut store, "pulseengine:async-edge/0/return")
        .unwrap();
    ret.call(
        &mut store,
        &[Val::I32(200), Val::I32(got[0][0]), Val::I32(3)],
        &mut [],
    )
    .unwrap();
    let mut pair = [0u8; 8];
    caller_mem.read(&store, 200, &mut pair).unwrap();
    let rptr = i32::from_le_bytes(pair[..4].try_into().unwrap()) as usize;
    let mut back = vec![0u8; 12];
    caller_mem.read(&store, rptr, &mut back).unwrap();
    assert_eq!(back, words, "all 12 bytes came back");

    // A length whose byte size overflows u32 traps instead of copying a
    // truncated length.
    let mut out = [Val::I32(-1)];
    assert!(
        start
            .call(
                &mut store,
                &[Val::I32(100), Val::I32(0x4000_0000)],
                &mut out
            )
            .is_err(),
        "len * 4 overflows u32 and must trap"
    );
}

// rivet: verifies SWV-150
#[test]
fn string_edge_fuses_under_shared_memory() {
    let core = fuse_with(
        FuserConfig {
            memory_strategy: MemoryStrategy::SharedMemory,
            ..Default::default()
        },
        &[ECHO_CALLER, ECHO_CALLEE],
    )
    .expect("fuses under --memory shared");
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&core)
        .expect("fused module validates");
    assert!(section(&core).is_some());
}

/// An echo pair whose value type is `ty` (`type_defs` declares any named
/// type it uses, in both components): the lift hands its flat arguments
/// straight to `task.return`. `flat` is the value's flat core types.
fn echo_pair(ty: &str, type_defs: &str, flat: &[&str]) -> (String, String) {
    let params = flat.join(" ");
    let gets: String = (0..flat.len())
        .map(|i| format!("(local.get {i}) "))
        .collect();
    let callee = format!(
        r#"
(component
  {type_defs}
  (core module $mm
    (memory (export "cmem") 1)
    (global $next (mut i32) (i32.const 2048))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
      (local $p i32)
      (local.set $p (global.get $next))
      (global.set $next (i32.add (global.get $next) (local.get 3)))
      (local.get $p)))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "cmem" (core memory $cmem))
  (alias core export $mi "cabi_realloc" (core func $crealloc))
  (core func $tr (canon task.return (result {ty}) (memory $cmem)))
  (core module $m
    (import "" "task-return" (func $tr (param {params})))
    (func (export "[async-lift]local:t/i#echo") (param {params}) (result i32)
      (call $tr {gets})
      i32.const 0)
    (func (export "[callback][async-lift]local:t/i#echo")
      (param i32 i32 i32) (result i32) i32.const 0))
  (core instance $trs (export "task-return" (func $tr)))
  (core instance $ci (instantiate $m (with "" (instance $trs))))
  (type $ft (func async (param "s" {ty}) (result {ty})))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift]local:t/i#echo") async
      (memory $cmem) (realloc $crealloc)
      (callback (core func $ci "[callback][async-lift]local:t/i#echo"))))
  (instance $inst {inst_types} (export "echo" (func $f)))
  (export "local:t/i" (instance $inst)))
"#,
        inst_types = if type_defs.is_empty() {
            String::new()
        } else {
            r#"(export "r" (type $r))"#.to_string()
        },
    );
    let (imp_types, imp_ty) = if type_defs.is_empty() {
        (String::new(), ty.to_string())
    } else {
        (
            format!(
                r#"(type $r0 {}) (export "r" (type $ri (eq $r0)))"#,
                type_defs
                    .trim()
                    .trim_start_matches("(type $r ")
                    .strip_suffix(')')
                    .expect("a `(type $r ...)` definition")
            ),
            "$ri".to_string(),
        )
    };
    let caller = format!(
        r#"
(component
  (import "local:t/i" (instance $i
    {imp_types}
    (export "echo" (func async (param "s" {imp_ty}) (result {imp_ty})))))
  (alias export $i "echo" (func $f))
  (core module $mm
    (memory (export "mem") 1)
    (global $next (mut i32) (i32.const 1024))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
      (local $p i32)
      (local.set $p (global.get $next))
      (global.set $next (i32.add (global.get $next) (local.get 3)))
      (local.get $p)))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "mem" (core memory $mem))
  (alias core export $mi "cabi_realloc" (core func $realloc))
  (core func $lf (canon lower (func $f) async (memory $mem) (realloc $realloc)))
  (core module $m
    (import "local:t/i" "[async-lower]echo" (func (param {params} i32) (result i32)))
    (func (export "run")))
  (core instance $imp (export "[async-lower]echo" (func $lf)))
  (core instance $ci (instantiate $m (with "local:t/i" (instance $imp)))))
"#
    );
    (caller, callee)
}

/// Fuses an echo pair, checks the section's shape, runs the start adapter
/// with `args` (which `task.return` must receive unchanged), then the
/// return adapter with retptr 200, and returns the caller's 32 bytes there.
fn echo_round_trip(
    pair: &(String, String),
    args: &[wasmtime::Val],
    result_types: &[u8],
) -> (Vec<u8>, wasmtime::Store<()>, wasmtime::Instance) {
    use wasmtime::Val;
    let core = fuse(&[&pair.0, &pair.1]).expect("fuses");
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&core)
        .expect("fused module validates");
    let (_, edges, _) = decode(&section(&core).expect("section present"));
    assert_eq!(
        (
            edges[0].param_count,
            edges[0].retptr,
            edges[0].results.clone()
        ),
        (args.len() as u32, 1, result_types.to_vec()),
        "flat params, retptr, result types"
    );
    let (mut store, instance, _) = instantiate(&core);
    let start = instance
        .get_func(&mut store, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut out = [Val::I32(-1)];
    start.call(&mut store, args, &mut out).unwrap();
    assert_eq!(out[0].unwrap_i32(), 0, "the callee's EXIT code, unchanged");
    let ret = instance
        .get_func(&mut store, "pulseengine:async-edge/0/return")
        .unwrap();
    let mut ret_args = vec![Val::I32(200)];
    ret_args.extend(args.iter().cloned());
    ret.call(&mut store, &ret_args, &mut []).unwrap();
    let caller_mem = instance.get_memory(&mut store, "mem").unwrap();
    let mut area = vec![0u8; 32];
    caller_mem.read(&store, 200, &mut area).unwrap();
    (area, store, instance)
}

fn word(area: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(area[at..at + 4].try_into().unwrap())
}

/// #548: a tuple parameter flattens to its fields and passes through
/// unchanged; a tuple result is stored field by field at retptr.
// rivet: verifies SWV-164
#[test]
fn tuple_param_and_result_cross_an_async_edge() {
    use wasmtime::Val;
    let pair = echo_pair("(tuple u32 u32)", "", &["i32", "i32"]);
    let (area, _, _) = echo_round_trip(&pair, &[Val::I32(11), Val::I32(22)], &[0x7f, 0x7f]);
    assert_eq!((word(&area, 0), word(&area, 4)), (11, 22));
}

/// The return area follows the Canonical ABI layout with nesting: in
/// `tuple<u8, tuple<u8, u64>>` the inner tuple is aligned to 8, so its u8
/// lands at 8 and its u64 at 16. Laying out the flattened leaves instead
/// would put them at 1 and 8.
// rivet: verifies SWV-164
#[test]
fn a_nested_tuple_result_is_stored_at_its_canonical_offsets() {
    use wasmtime::Val;
    let pair = echo_pair("(tuple u8 (tuple u8 u64))", "", &["i32", "i32", "i64"]);
    let big: i64 = 0x0102_0304_0506_0708;
    let (area, _, _) = echo_round_trip(
        &pair,
        &[Val::I32(0xaa), Val::I32(0xbb), Val::I64(big)],
        &[0x7f, 0x7f, 0x7e],
    );
    assert_eq!(area[0], 0xaa, "outer u8 at 0");
    assert_eq!(area[8], 0xbb, "inner u8 at 8 (inner tuple aligned to 8)");
    assert_eq!(
        i64::from_le_bytes(area[16..24].try_into().unwrap()),
        big,
        "inner u64 at 16"
    );
    assert!(
        area[1..8].iter().all(|b| *b == 0),
        "nothing written into the padding: {area:?}"
    );
}

/// A string inside a tuple is copied in both directions: the start adapter
/// into the callee's memory, the return adapter back into the caller's,
/// writing `(ptr, len)` at the string's offset (4).
// rivet: verifies SWV-164
#[test]
fn a_string_inside_a_tuple_is_copied_both_ways() {
    use wasmtime::Val;
    let pair = echo_pair("(tuple u32 string)", "", &["i32", "i32", "i32"]);
    let core = fuse(&[&pair.0, &pair.1]).expect("fuses");
    let (mut store, instance, returned) = instantiate(&core);
    let caller_mem = instance.get_memory(&mut store, "mem").unwrap();
    caller_mem.write(&mut store, 100, b"hello").unwrap();
    let start = instance
        .get_func(&mut store, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut out = [Val::I32(-1)];
    start
        .call(
            &mut store,
            &[Val::I32(7), Val::I32(100), Val::I32(5)],
            &mut out,
        )
        .unwrap();
    let got = returned.lock().unwrap().clone();
    assert_eq!(got.len(), 1, "task.return called once: {got:?}");
    assert_eq!(
        (got[0][0], got[0][1], got[0][2]),
        (7, 2048, 5),
        "u32 unchanged, string copied by the callee's realloc"
    );
    let ret = instance
        .get_func(&mut store, "pulseengine:async-edge/0/return")
        .unwrap();
    ret.call(
        &mut store,
        &[Val::I32(200), Val::I32(7), Val::I32(2048), Val::I32(5)],
        &mut [],
    )
    .unwrap();
    let mut area = [0u8; 12];
    caller_mem.read(&store, 200, &mut area).unwrap();
    assert_eq!(word(&area, 0), 7);
    let (rptr, rlen) = (word(&area, 4), word(&area, 8));
    assert_eq!((rptr, rlen), (1024, 5), "allocated by the caller's realloc");
    let mut buf = [0u8; 5];
    caller_mem.read(&store, rptr as usize, &mut buf).unwrap();
    assert_eq!(&buf, b"hello");
}

/// A named record, imported by the caller as an instance type export, takes
/// the same path as a tuple.
// rivet: verifies SWV-164
#[test]
fn record_param_and_result_cross_an_async_edge() {
    use wasmtime::Val;
    let pair = echo_pair(
        "$r",
        r#"(type $r (record (field "a" u16) (field "b" f64)))"#,
        &["i32", "f64"],
    );
    let (area, _, _) = echo_round_trip(
        &pair,
        &[Val::I32(0x1234), Val::F64(2.5f64.to_bits())],
        &[0x7f, 0x7c],
    );
    assert_eq!(u16::from_le_bytes([area[0], area[1]]), 0x1234, "a at 0");
    assert_eq!(
        f64::from_le_bytes(area[8..16].try_into().unwrap()),
        2.5,
        "b at 8"
    );
}

/// A variant still has no copy adapter on an async edge.
// rivet: verifies SWV-150
#[test]
fn variant_param_is_still_refused() {
    let opt = |s: &str| s.replace("string", "(option u32)");
    let err = fuse(&[&opt(ECHO_CALLER), &opt(ECHO_CALLEE)]).expect_err("variants are refused");
    assert!(err.contains("#548") && err.contains("variants"), "{err}");
}

/// A result over 16 flat values comes back through a pointer, which an
/// async edge does not copy yet.
// rivet: verifies SWV-164
#[test]
fn a_result_over_sixteen_flat_values_is_refused() {
    let tuple = format!("(tuple {})", vec!["u32"; 17].join(" "));
    let callee = format!(
        r#"
(component
  (core module $mm (memory (export "cmem") 1))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "cmem" (core memory $cmem))
  (core func $tr (canon task.return (result {tuple}) (memory $cmem)))
  (core module $m
    (import "" "task-return" (func $tr (param i32)))
    (func (export "[async-lift]local:t/i#big") (param i32) (result i32)
      (call $tr (i32.const 0))
      i32.const 0)
    (func (export "[callback][async-lift]local:t/i#big")
      (param i32 i32 i32) (result i32) i32.const 0))
  (core instance $trs (export "task-return" (func $tr)))
  (core instance $ci (instantiate $m (with "" (instance $trs))))
  (type $ft (func async (param "x" u32) (result {tuple})))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift]local:t/i#big") async
      (memory $cmem)
      (callback (core func $ci "[callback][async-lift]local:t/i#big"))))
  (instance $inst (export "big" (func $f)))
  (export "local:t/i" (instance $inst)))
"#
    );
    let caller = format!(
        r#"
(component
  (import "local:t/i" (instance $i
    (export "big" (func async (param "x" u32) (result {tuple})))))
  (alias export $i "big" (func $f))
  (core module $mm (memory (export "mem") 1))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "mem" (core memory $mem))
  (core func $lf (canon lower (func $f) async (memory $mem)))
  (core module $m
    (import "local:t/i" "[async-lower]big" (func (param i32 i32) (result i32)))
    (func (export "run")))
  (core instance $imp (export "[async-lower]big" (func $lf)))
  (core instance $ci (instantiate $m (with "local:t/i" (instance $imp)))))
"#
    );
    let err = fuse(&[&caller, &callee]).expect_err("refused");
    assert!(err.contains("task.return"), "{err}");
}

/// #666: wit-component routes a lowering that needs a memory through its
/// shim, so the `canon lower ... async` is imported by the fixup module under
/// a numeric name while the call is made from the main module. The edge used
/// to be matched only within the calling module, missed, and left to the
/// legacy sync-to-async trampoline, which refused this fixture over its
/// task.return shape. It is an async edge.
// rivet: verifies SWV-158
#[test]
fn a_shim_routed_async_lowering_is_an_async_edge() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/wit_bindgen/fixtures/rust-lowered-send.wasm");
    let bytes = std::fs::read(&path).expect("tracked corpus fixture");
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&bytes).expect("parses");
    let core = fuser.fuse().expect("fuses as an async edge");
    let (header, edges, _) = decode(&section(&core).expect("section present"));
    assert_eq!(&header[..3], &[3, 0, 1], "version, flags, max_edges");
    assert_eq!(edges.len(), 1);
    assert_eq!(
        edges[0].import,
        ("a:b/i".into(), "[async-lower]one-argument".into())
    );
    assert_eq!((edges[0].caller, edges[0].callee), (0, 1));
}

/// An echo pair whose function takes `params` (WIT-style `(param "x" T)`
/// list) and returns them as one tuple `result`; `flat` is the parameters'
/// flat core types. Over four flat values the caller's async lowering
/// passes a params pointer (core import `(ptr, retptr) -> status`).
fn echo_params(params: &str, result: &str, flat: &[&str]) -> (String, String) {
    let core = flat.join(" ");
    let gets: String = (0..flat.len())
        .map(|i| format!("(local.get {i}) "))
        .collect();
    let callee = format!(
        r#"
(component
  (core module $mm
    (memory (export "cmem") 1)
    (global $next (mut i32) (i32.const 2048))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
      (local $p i32)
      (local.set $p (global.get $next))
      (global.set $next (i32.add (global.get $next) (local.get 3)))
      (local.get $p)))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "cmem" (core memory $cmem))
  (alias core export $mi "cabi_realloc" (core func $crealloc))
  (core func $tr (canon task.return (result {result}) (memory $cmem)))
  (core module $m
    (import "" "task-return" (func $tr (param {core})))
    (func (export "[async-lift]local:t/i#echo") (param {core}) (result i32)
      (call $tr {gets})
      i32.const 0)
    (func (export "[callback][async-lift]local:t/i#echo")
      (param i32 i32 i32) (result i32) i32.const 0))
  (core instance $trs (export "task-return" (func $tr)))
  (core instance $ci (instantiate $m (with "" (instance $trs))))
  (type $ft (func async {params} (result {result})))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift]local:t/i#echo") async
      (memory $cmem) (realloc $crealloc)
      (callback (core func $ci "[callback][async-lift]local:t/i#echo"))))
  (instance $inst (export "echo" (func $f)))
  (export "local:t/i" (instance $inst)))
"#
    );
    let caller = format!(
        r#"
(component
  (import "local:t/i" (instance $i
    (export "echo" (func async {params} (result {result})))))
  (alias export $i "echo" (func $f))
  (core module $mm
    (memory (export "mem") 1)
    (global $next (mut i32) (i32.const 1024))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32)
      (local $p i32)
      (local.set $p (global.get $next))
      (global.set $next (i32.add (global.get $next) (local.get 3)))
      (local.get $p)))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "mem" (core memory $mem))
  (alias core export $mi "cabi_realloc" (core func $realloc))
  (core func $lf (canon lower (func $f) async (memory $mem) (realloc $realloc)))
  (core module $m
    (import "local:t/i" "[async-lower]echo" (func (param i32 i32) (result i32)))
    (func (export "run")))
  (core instance $imp (export "[async-lower]echo" (func $lf)))
  (core instance $ci (instantiate $m (with "local:t/i" (instance $imp)))))
"#
    );
    (caller, callee)
}

/// #548: five u32 parameters travel through the caller's params pointer.
/// The start adapter takes the pointer, loads each value from the caller's
/// memory and calls the lift with five flat values.
// rivet: verifies SWV-165
#[test]
fn five_params_cross_an_async_edge_through_the_params_pointer() {
    use wasmtime::Val;
    let pair = echo_params(
        r#"(param "a" u32) (param "b" u32) (param "c" u32) (param "d" u32) (param "e" u32)"#,
        "(tuple u32 u32 u32 u32 u32)",
        &["i32"; 5],
    );
    let core = fuse(&[&pair.0, &pair.1]).expect("fuses");
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&core)
        .expect("fused module validates");
    let raw = section(&core).expect("section present");
    let (_, edges, _) = decode(&raw);
    assert_eq!(
        edges[0].param_count, 1,
        "the start adapter takes the pointer"
    );
    assert!(
        param_kind_of_first_edge(&raw) == 1,
        "param_kind = 1 (params pointer)"
    );
    let (mut store, instance, returned) = instantiate(&core);
    let caller_mem = instance.get_memory(&mut store, "mem").unwrap();
    let words: Vec<u8> = [11u32, 22, 33, 44, 55]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    caller_mem.write(&mut store, 100, &words).unwrap();
    let start = instance
        .get_func(&mut store, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut out = [Val::I32(-1)];
    start.call(&mut store, &[Val::I32(100)], &mut out).unwrap();
    assert_eq!(out[0].unwrap_i32(), 0);
    let got = returned.lock().unwrap().clone();
    assert_eq!(
        got,
        vec![vec![11, 22, 33, 44, 55]],
        "the callee got the five values in order"
    );
}

/// The params area follows the Canonical ABI tuple layout: in
/// `(u8, u64, u8, bool, string)` the u64 is at 8, the second u8 at 16, the
/// bool at 17 and the string's (ptr, len) at 20 and 24. A bool byte of 2
/// reaches the callee as 1, and the string is copied into the callee's
/// memory.
// rivet: verifies SWV-165
#[test]
fn a_params_area_is_read_at_its_canonical_offsets() {
    use wasmtime::Val;
    let pair = echo_params(
        r#"(param "a" u8) (param "b" u64) (param "c" u8) (param "d" bool) (param "e" string)"#,
        "(tuple u8 u64 u8 bool string)",
        &["i32", "i64", "i32", "i32", "i32", "i32"],
    );
    let core = fuse(&[&pair.0, &pair.1]).expect("fuses");
    let (mut store, instance, returned) = instantiate(&core);
    let caller_mem = instance.get_memory(&mut store, "mem").unwrap();
    let mut area = [0u8; 28];
    area[0] = 0x0a;
    area[8..16].copy_from_slice(&0x0000_0001_0000_0bbbu64.to_le_bytes());
    area[16] = 0x0c;
    area[17] = 2;
    area[20..24].copy_from_slice(&300u32.to_le_bytes());
    area[24..28].copy_from_slice(&5u32.to_le_bytes());
    caller_mem.write(&mut store, 200, &area).unwrap();
    caller_mem.write(&mut store, 300, b"hello").unwrap();
    let start = instance
        .get_func(&mut store, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut out = [Val::I32(-1)];
    start.call(&mut store, &[Val::I32(200)], &mut out).unwrap();
    let got = returned.lock().unwrap().clone();
    assert_eq!(got.len(), 1, "task.return called once: {got:?}");
    let g = &got[0];
    assert_eq!(
        (g[0], g[1], g[2], g[3]),
        (0x0a, 0x0bbb, 0x0c, 1),
        "u8 at 0, u64 at 8 (low word), u8 at 16, bool at 17 normalised to 1"
    );
    assert_eq!(
        (g[4], g[5]),
        (2048, 5),
        "string copied by the callee's realloc"
    );
    let callee_mem = instance
        .exports(&mut store)
        .filter_map(|e| e.into_memory())
        .collect::<Vec<_>>()
        .into_iter()
        .find(|m| m.data(&store).as_ptr() != caller_mem.data(&store).as_ptr())
        .expect("the callee's memory");
    let mut buf = [0u8; 5];
    callee_mem.read(&store, 2048, &mut buf).unwrap();
    assert_eq!(&buf, b"hello");
}

/// The `param_kind` byte of the first edge, decoded from the section.
fn param_kind_of_first_edge(raw: &[u8]) -> u8 {
    fn uleb(b: &[u8], at: &mut usize) -> u32 {
        let (mut v, mut shift) = (0u32, 0);
        loop {
            let byte = b[*at];
            *at += 1;
            v |= u32::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return v;
            }
            shift += 7;
        }
    }
    fn name(b: &[u8], at: &mut usize) {
        let n = uleb(b, at) as usize;
        *at += n;
    }
    let mut at = 0;
    for _ in 0..7 {
        uleb(raw, &mut at); // version, flags, 4 bounds, edge_count
    }
    uleb(raw, &mut at); // caller
    name(raw, &mut at); // import_module
    name(raw, &mut at); // import_field
    uleb(raw, &mut at); // callee
    name(raw, &mut at); // start
    name(raw, &mut at); // callback
    name(raw, &mut at); // return
    raw[at]
}
