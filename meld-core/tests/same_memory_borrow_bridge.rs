//! `--memory shared`: a call that passes borrowed resources to the component
//! that defines them, and returns its results in memory.
//!
//! Such a call needs two things at once: the handles become representations,
//! and the callee's return area is copied to the caller's (#390). The bridge
//! for the second refused calls that need the first, so no method could
//! return a record, or a `result` with a payload.

use meld_core::{Fuser, FuserConfig, MemoryStrategy};

/// `pair(self, k, other)` returns `(self + k, other)` of the representations it
/// receives. Two borrows with a plain number between them: a conversion at the
/// wrong parameter, or none, changes the sum `run` returns.
///
/// `run` = (100 + 5) * 1000 + 30 = 105030.
const COMPOSITION: &str = r#"(component
  (component $S
    (type $R (resource (rep i32)))
    (core func $rnew (canon resource.new $R))
    (core module $m
      (import "[export]s" "[resource-new]counter" (func $rnew (param i32) (result i32)))
      (memory (export "memory") 1)
      (func (export "s#[constructor]counter") (param i32) (result i32) (call $rnew (local.get 0)))
      (func (export "s#[method]counter.pair") (param i32 i32 i32) (result i32)
        (i32.store (i32.const 64) (i32.add (local.get 0) (local.get 1)))
        (i32.store (i32.const 68) (local.get 2))
        (i32.const 64)))
    (core instance $i (instantiate $m
      (with "[export]s" (instance (export "[resource-new]counter" (func $rnew))))))
    (alias core export $i "memory" (core memory $mem))
    (export $r "counter" (type $R))
    (func (export "[constructor]counter") (param "base" u32) (result (own $r))
      (canon lift (core func $i "s#[constructor]counter")))
    (func (export "[method]counter.pair")
      (param "self" (borrow $r)) (param "k" u32) (param "other" (borrow $r)) (result (tuple u32 u32))
      (canon lift (core func $i "s#[method]counter.pair") (memory $mem))))
  (component $C
    (import "s" (instance $s
      (export "counter" (type $r (sub resource)))
      (export "[constructor]counter" (func (param "base" u32) (result (own $r))))
      (export "[method]counter.pair" (func
        (param "self" (borrow $r)) (param "k" u32) (param "other" (borrow $r)) (result (tuple u32 u32))))))
    (core module $libc (memory (export "memory") 1))
    (core instance $libc (instantiate $libc))
    (alias core export $libc "memory" (core memory $mem))
    (core func $ctor (canon lower (func $s "[constructor]counter")))
    (core func $pair (canon lower (func $s "[method]counter.pair") (memory $mem)))
    (core module $m
      (import "env" "memory" (memory 1))
      (import "s" "[constructor]counter" (func $ctor (param i32) (result i32)))
      (import "s" "[method]counter.pair" (func $pair (param i32 i32 i32 i32)))
      (func (export "run") (result i32)
        (call $pair (call $ctor (i32.const 100)) (i32.const 5) (call $ctor (i32.const 30)) (i32.const 256))
        (i32.add (i32.mul (i32.load (i32.const 256)) (i32.const 1000)) (i32.load (i32.const 260)))))
    (core instance $i (instantiate $m
      (with "env" (instance $libc))
      (with "s" (instance
        (export "[constructor]counter" (func $ctor))
        (export "[method]counter.pair" (func $pair))))))
    (func (export "run") (result u32) (canon lift (core func $i "run"))))
  (instance $s (instantiate $S))
  (instance $c (instantiate $C (with "s" (instance $s))))
  (export "run" (func $c "run")))"#;

fn fuse(strategy: MemoryStrategy) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        attestation: false,
        memory_strategy: strategy,
        ..Default::default()
    });
    let bytes = wat::parse_str(COMPOSITION).map_err(|e| e.to_string())?;
    fuser.add_component(&bytes).map_err(|e| e.to_string())?;
    fuser.fuse().map_err(|e| e.to_string())
}

fn run_unfused() -> u32 {
    use wasmtime::component::{Component, Linker};
    let engine = wasmtime::Engine::default();
    let component = Component::new(&engine, COMPOSITION).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let run = instance
        .get_typed_func::<(), (u32,)>(&mut store, "run")
        .unwrap();
    run.call(&mut store, ()).unwrap().0
}

/// Runs the fused module on a host whose handle for `rep` is `rep + 7000`.
fn run_fused(core: &[u8]) -> i32 {
    use wasmtime::{Config, Engine, Linker, Module, Store, Val};
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config).unwrap();
    let module = Module::new(&engine, core).unwrap();
    let mut linker: Linker<()> = Linker::new(&engine);
    for import in module.imports() {
        let delta = if import.name().starts_with("[resource-new]counter") {
            7000
        } else if import.name().starts_with("[resource-rep]counter") {
            -7000
        } else {
            panic!("unexpected import {}::{}", import.module(), import.name());
        };
        linker
            .func_new(
                import.module(),
                import.name(),
                import.ty().unwrap_func().clone(),
                move |_, args, results| {
                    results[0] = Val::I32(args[0].unwrap_i32() + delta);
                    Ok(())
                },
            )
            .unwrap();
    }
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &module).unwrap();
    let run = instance
        .get_typed_func::<(), i32>(&mut store, "run")
        .unwrap();
    run.call(&mut store, ()).unwrap()
}

// rivet: verifies SWV-83
#[test]
fn borrows_reach_the_callee_as_reps_when_the_results_are_in_memory() {
    assert_eq!(run_unfused(), 105030);
    // multi memory is the control: its adapter always did both
    for strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
        let core = fuse(strategy).unwrap_or_else(|e| panic!("{strategy:?}: {e}"));
        assert_eq!(run_fused(&core), 105030, "{strategy:?}");
    }
}
