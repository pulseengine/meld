//! #680: an `[async-lower]` call that reaches its `canon lower` through
//! wit-component's shim is an async edge, like a direct one.
//!
//! An async lowering with a result needs the caller's memory, so
//! wit-component cannot pass it to the main module directly. The main module
//! imports a shim function that calls through a table slot, and a fixup
//! module fills the slot with the lowering. meld looked for the lowering only
//! on the main module's own import, missed it, and generated the adapter for
//! a sync caller. That adapter returns the callee's result, which the caller
//! read as its subtask status: here `run()` saw status 42 and nothing at its
//! return pointer, at exit 0.
//!
//! The runtime half (kiln-async) is not in this repo. The host below does the
//! part of it these callees need: it runs the edge's start adapter, hands the
//! `task.return` value to the return adapter, and answers `RETURNED` (2).

use std::sync::{Arc, Mutex};

use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use wasmtime::{Config, Engine, Extern, Linker, Module, Store, Val};

/// `get: async func() -> u32`, callback ABI, returning 42. It imports
/// `waitable-set.poll`, as wit-bindgen guests do: without that import the
/// wrong adapter could not be generated and the fusion failed instead.
const CALLEE: &str = r#"
(component
  (core module $m
    (import "[export]test:x/api" "[task-return]get" (func $ret (param i32)))
    (import "$root" "[waitable-set-poll]" (func (param i32 i32) (result i32)))
    (func (export "[async-lift]test:x/api#get") (result i32)
      (call $ret (i32.const 42))
      (i32.const 0))
    (func (export "[callback][async-lift]test:x/api#get")
      (param i32 i32 i32) (result i32) (i32.const 0)))
  (core module $mem (memory (export "memory") 1))
  (core instance $mem (instantiate $mem))
  (core func $ret (canon task.return (result u32)))
  (alias core export $mem "memory" (core memory $memory))
  (core func $poll (canon waitable-set.poll (memory $memory)))
  (core instance $e (export "[task-return]get" (func $ret)))
  (core instance $root (export "[waitable-set-poll]" (func $poll)))
  (core instance $i (instantiate $m
    (with "[export]test:x/api" (instance $e))
    (with "$root" (instance $root))))
  (type $ft (func async (result u32)))
  (func $get (type $ft)
    (canon lift (core func $i "[async-lift]test:x/api#get") async
      (callback (core func $i "[callback][async-lift]test:x/api#get"))))
  (instance $api (export "get" (func $get)))
  (export "test:x/api" (instance $api)))
"#;

/// The caller's `run` returns `status * 1000 + result`. `FIELD` is the main
/// module's name for the lowered import, `FIXUP` the fixup module, and
/// `ARGS` its instantiation.
const CALLER: &str = r#"
(component
  (import "test:x/api" (instance $api
    (export "get" (func async (result u32)))))
  (core module $main
    (import "test:x/api" "FIELD" (func $get (param i32) (result i32)))
    (memory (export "memory") 1)
    (func (export "run") (result i32)
      (i32.add
        (i32.mul (call $get (i32.const 64)) (i32.const 1000))
        (i32.load (i32.const 64)))))
  (core module $shim
    (type $t (func (param i32) (result i32)))
    (table (export "$imports") 1 1 funcref)
    (func (export "0") (type $t)
      (call_indirect (type $t) (local.get 0) (i32.const 0))))
  FIXUP
  (core instance $shim (instantiate $shim))
  (alias core export $shim "0" (core func $indirect))
  (core instance $args (export "FIELD" (func $indirect)))
  (core instance $main (instantiate $main (with "test:x/api" (instance $args))))
  (alias core export $main "memory" (core memory $memory))
  (alias export $api "get" (func $get))
  (core func $lowered (canon lower (func $get) async (memory $memory)))
  ARGS
  (func (export "run") (result u32) (canon lift (core func $main "run"))))
"#;

/// wit-component 0.263: the fixup takes its slots and the table separately.
fn caller_0_263(field: &str) -> String {
    CALLER
        .replace("FIELD", field)
        .replace(
            "FIXUP",
            r#"(core module $fixup
                 (import "actual" "0" (func $f (param i32) (result i32)))
                 (import "shim" "$imports" (table 1 1 funcref))
                 (elem (i32.const 0) func $f))"#,
        )
        .replace(
            "ARGS",
            r#"(core instance $actual (export "0" (func $lowered)))
               (core instance (instantiate $fixup
                 (with "actual" (instance $actual))
                 (with "shim" (instance $shim))))"#,
        )
}

/// wit-component 0.243: one export bag carries the slots and the table.
fn caller_0_243(field: &str) -> String {
    CALLER
        .replace("FIELD", field)
        .replace(
            "FIXUP",
            r#"(core module $fixup
                 (import "" "0" (func $f (param i32) (result i32)))
                 (import "" "$imports" (table 1 1 funcref))
                 (elem (i32.const 0) func $f))"#,
        )
        .replace(
            "ARGS",
            r#"(alias core export $shim "$imports" (core table $table))
               (core instance $bag
                 (export "$imports" (table $table))
                 (export "0" (func $lowered)))
               (core instance (instantiate $fixup (with "" (instance $bag))))"#,
        )
}

fn fuse(caller: &str) -> Result<Vec<u8>, String> {
    fuse_pair(caller, CALLEE)
}

fn fuse_pair(caller: &str, callee: &str) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    for wat in [caller, callee] {
        let bytes = wat::parse_str(wat).expect("fixture parses");
        wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
            .validate_all(&bytes)
            .expect("fixture is a valid component");
        fuser.add_component(&bytes).map_err(|e| e.to_string())?;
    }
    fuser.fuse().map_err(|e| e.to_string())
}

/// Run `run()` of a fused module under the host described above.
fn run(core: &[u8]) -> i32 {
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config).expect("engine");
    let module = Module::new(&engine, core).expect("compile");
    let returned: Arc<Mutex<Option<i32>>> = Arc::default();
    let mut linker: Linker<()> = Linker::new(&engine);
    for import in module.imports() {
        let wasmtime::ExternType::Func(ty) = import.ty() else {
            panic!("unexpected import {}::{}", import.module(), import.name());
        };
        let name = import.name().to_string();
        let returned = returned.clone();
        linker
            .func_new(
                import.module(),
                import.name(),
                ty,
                move |mut caller, args, results| {
                    if name.starts_with("[task-return]") {
                        *returned.lock().unwrap() = Some(args[0].unwrap_i32());
                    } else if name.starts_with("[async-lower]") {
                        let mut export = |n: &str| {
                            let name = format!("pulseengine:async-edge/0/{n}");
                            caller.get_export(&name).and_then(Extern::into_func)
                        };
                        let start = export("start").expect("start adapter");
                        let ret = export("return").expect("return adapter");
                        let mut code = [Val::I32(-1)];
                        start.call(&mut caller, &[], &mut code)?;
                        assert_eq!(code[0].unwrap_i32(), 0, "the callee exits at once");
                        let value = returned.lock().unwrap().take().expect("task.return ran");
                        ret.call(&mut caller, &[args[0], Val::I32(value)], &mut [])?;
                        results[0] = Val::I32(2);
                    } else {
                        return Err(wasmtime::Error::msg(format!("unexpected call: {name}")));
                    }
                    Ok(())
                },
            )
            .expect("define import");
    }
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &module).expect("link");
    instance
        .get_typed_func::<(), i32>(&mut store, "run")
        .expect("run")
        .call(&mut store, ())
        .expect("runs")
}

// rivet: verifies SWV-161
#[test]
fn async_lower_through_the_0_263_shim_is_an_async_edge() {
    let core = fuse(&caller_0_263("[async-lower]get")).expect("fuses");
    assert_eq!(run(&core), 2042, "status RETURNED (2), result 42");
}

// rivet: verifies SWV-161
#[test]
fn async_lower_through_the_0_243_shim_is_an_async_edge() {
    let core = fuse(&caller_0_243("[async-lower]get")).expect("fuses");
    assert_eq!(run(&core), 2042, "status RETURNED (2), result 42");
}

/// The lowering's async option decides, not the import's name (#548).
// rivet: verifies SWV-161
#[test]
fn a_plainly_named_async_lower_through_the_shim_is_an_async_edge() {
    let core = fuse(&caller_0_263("get")).expect("fuses");
    assert_eq!(run(&core), 2042, "status RETURNED (2), result 42");
}

/// The fixup calls the table something other than `$imports`, so the table
/// route cannot be followed. The lowering's own display names still identify
/// the call when the main module names its import `[async-lower]get` (#666),
/// so it is an edge and runs.
// rivet: verifies SWV-161
#[test]
fn an_untraceable_table_with_the_async_name_is_still_an_edge() {
    let caller = caller_0_263("[async-lower]get").replace("$imports", "slots");
    assert_eq!(
        run(&fuse(&caller).expect("fuses")),
        2042,
        "status RETURNED (2), result 42"
    );
}

/// A sync lowering stays a sync call even when the main module names its
/// import `[async-lower]get`: the refusal above is only for calls meld cannot
/// trace.
// rivet: verifies SWV-161
#[test]
fn a_sync_lowering_named_async_lower_still_fuses() {
    const CALLEE: &str = r#"
    (component
      (core module $m (func (export "test:x/api#get") (result i32) (i32.const 42)))
      (core instance $i (instantiate $m))
      (func $get (result u32) (canon lift (core func $i "test:x/api#get")))
      (instance $api (export "get" (func $get)))
      (export "test:x/api" (instance $api)))"#;
    const CALLER: &str = r#"
    (component
      (import "test:x/api" (instance $api (export "get" (func (result u32)))))
      (core module $m
        (import "test:x/api" "[async-lower]get" (func $get (result i32)))
        (func (export "run") (result i32) (call $get)))
      (alias export $api "get" (func $get))
      (core func $lowered (canon lower (func $get)))
      (core instance $args (export "[async-lower]get" (func $lowered)))
      (core instance $i (instantiate $m (with "test:x/api" (instance $args))))
      (func (export "run") (result u32) (canon lift (core func $i "run"))))"#;
    let core = fuse_pair(CALLER, CALLEE).expect("fuses");
    assert_eq!(run(&core), 42);
}

/// The refusal of a world-level async import names the core import wired to
/// the lowering (here the fixup's), not whichever one a hash map yields first.
// rivet: verifies SWV-161
#[test]
fn a_world_level_refusal_behind_the_shim_names_the_same_import_every_time() {
    let caller = caller_0_263("[async-lower]get")
        .replace(
            r#"(import "test:x/api" (instance $api
    (export "get" (func async (result u32)))))"#,
            r#"(import "get" (func $get async (result u32)))"#,
        )
        .replace(r#"(alias export $api "get" (func $get))"#, "");
    for _ in 0..16 {
        let err = fuse_pair(&caller, CALLEE).expect_err("world-level async import");
        assert!(err.contains("core import actual::0 "), "{err}");
    }
}

/// A wit-bindgen component: of its five async calls, the three with a result
/// go through the shim and the two without are lowered directly. All five are
/// edges; only the two direct ones were.
// rivet: verifies SWV-161
#[test]
fn every_async_call_of_a_wit_bindgen_component_is_an_edge() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/wit_bindgen/fixtures/simple-import-params-results.wasm");
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    fuser
        .add_component(&std::fs::read(path).expect("tracked fixture"))
        .expect("parses");
    let (_, stats) = fuser.fuse_with_stats().expect("fuses");
    assert_eq!(stats.async_edges, 5);
}
