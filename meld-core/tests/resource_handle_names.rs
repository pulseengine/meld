//! A borrowed resource reaches a fused callee as its representation, whatever
//! core import name the callee gives its `resource.new`.
//!
//! meld found the resource's `resource.rep` by the name of the core import
//! (`[resource-new]x`, as wit-component writes it). Under another name it
//! found none and passed the caller's handle on at exit 0.

use meld_core::{Fuser, FuserConfig, MemoryStrategy};

/// The callee's `get` returns what it receives for `self`, so a handle that
/// was not converted shows in the result. `new` is the core import of
/// `resource.new`.
fn composition(new: (&str, &str)) -> String {
    let (module, field) = new;
    format!(
        r#"(component
  (component $S
    (type $R (resource (rep i32)))
    (core func $rnew (canon resource.new $R))
    (core module $m
      (import "{module}" "{field}" (func $rnew (param i32) (result i32)))
      (memory (export "memory") 1)
      (func (export "s#[constructor]counter") (param i32) (result i32) (call $rnew (local.get 0)))
      (func (export "s#[method]counter.get") (param i32) (result i32) (local.get 0)))
    (core instance $i (instantiate $m
      (with "{module}" (instance (export "{field}" (func $rnew))))))
    (export $r "counter" (type $R))
    (func (export "[constructor]counter") (param "base" u32) (result (own $r))
      (canon lift (core func $i "s#[constructor]counter")))
    (func (export "[method]counter.get") (param "self" (borrow $r)) (result u32)
      (canon lift (core func $i "s#[method]counter.get"))))
  (component $C
    (import "s" (instance $s
      (export "counter" (type $r (sub resource)))
      (export "[constructor]counter" (func (param "base" u32) (result (own $r))))
      (export "[method]counter.get" (func (param "self" (borrow $r)) (result u32)))))
    (core func $ctor (canon lower (func $s "[constructor]counter")))
    (core func $get (canon lower (func $s "[method]counter.get")))
    (core module $m
      (import "s" "[constructor]counter" (func $ctor (param i32) (result i32)))
      (import "s" "[method]counter.get" (func $get (param i32) (result i32)))
      (memory (export "memory") 1)
      (func (export "run") (result i32) (call $get (call $ctor (i32.const 100)))))
    (core instance $i (instantiate $m (with "s" (instance
      (export "[constructor]counter" (func $ctor))
      (export "[method]counter.get" (func $get))))))
    (func (export "run") (result u32) (canon lift (core func $i "run"))))
  (instance $s (instantiate $S))
  (instance $c (instantiate $C (with "s" (instance $s))))
  (export "run" (func $c "run")))"#
    )
}

fn fuse(wat: &str, strategy: MemoryStrategy) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        attestation: false,
        memory_strategy: strategy,
        ..Default::default()
    });
    let bytes = wat::parse_str(wat).map_err(|e| e.to_string())?;
    fuser.add_component(&bytes).map_err(|e| e.to_string())?;
    fuser.fuse().map_err(|e| e.to_string())
}

fn run_unfused(wat: &str) -> u32 {
    use wasmtime::component::{Component, Linker};
    let engine = wasmtime::Engine::default();
    let component = Component::new(&engine, wat).unwrap();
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
/// An import that is neither `[resource-new]counter` nor
/// `[resource-rep]counter` fails the test: a host could not tell what it is.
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

// rivet: verifies SWV-25
#[test]
fn borrow_reaches_the_callee_as_its_rep_whatever_resource_new_is_called() {
    for new in [
        ("[export]s", "[resource-new]counter"),
        ("e", "rnew"),
        ("", "0"),
    ] {
        let wat = composition(new);
        assert_eq!(run_unfused(&wat), 100);
        for strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
            let core = fuse(&wat, strategy).unwrap_or_else(|e| panic!("{new:?}: {e}"));
            assert_eq!(run_fused(&core), 100, "{new:?} {strategy:?}");
        }
    }
}

/// Both operations are named after the same exported resource, so a host
/// that keeps one table for each `(module, resource)` finds the handle.
// rivet: verifies SWV-25
#[test]
fn new_and_rep_are_imported_from_the_same_module() {
    let core = fuse(&composition(("e", "rnew")), MemoryStrategy::SharedMemory).unwrap();
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, &core).unwrap();
    let mut imports: Vec<(String, String)> = module
        .imports()
        .map(|i| (i.module().to_string(), i.name().to_string()))
        .collect();
    imports.sort();
    let named = |field: &str| ("[export]$root".to_string(), field.to_string());
    assert_eq!(
        imports,
        [
            named("[resource-new]counter"),
            named("[resource-rep]counter")
        ]
    );
}

/// The same callee, with its interface built by a nested component. meld does
/// not look for the resource's exported name there, so it refuses the call
/// when the core import does not name the operation either.
// rivet: verifies SWV-25
#[test]
fn a_borrow_without_a_known_resource_rep_is_refused() {
    let nested = |new| {
        let wat = composition(new);
        let start = wat.find("    (export $r \"counter\" (type $R))").unwrap();
        let end = wat.find("  (component $C").unwrap();
        let api = r#"    (func $new (param "base" u32) (result (own $R))
      (canon lift (core func $i "s#[constructor]counter")))
    (func $get (param "self" (borrow $R)) (result u32)
      (canon lift (core func $i "s#[method]counter.get")))
    (component $Api
      (import "r" (type $r (sub resource)))
      (import "new" (func $new (param "base" u32) (result (own $r))))
      (import "get" (func $get (param "self" (borrow $r)) (result u32)))
      (export $e "counter" (type $r))
      (export "[constructor]counter" (func $new)
        (func (param "base" u32) (result (own $e))))
      (export "[method]counter.get" (func $get)
        (func (param "self" (borrow $e)) (result u32))))
    (instance $api (instantiate $Api
      (with "r" (type $R)) (with "new" (func $new)) (with "get" (func $get))))
    (export "s" (instance $api)))
"#;
        format!("{}{api}{}", &wat[..start], &wat[end..]).replace(
            "(with \"s\" (instance $s))))\n  (export",
            "(with \"s\" (instance $s \"s\"))))\n  (export",
        )
    };
    let named = nested(("[export]s", "[resource-new]counter"));
    let other = nested(("e", "rnew"));
    assert_eq!((run_unfused(&named), run_unfused(&other)), (100, 100));
    for strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
        let core = fuse(&named, strategy).expect("control: the import names the operation");
        assert_eq!(run_fused(&core), 100, "{strategy:?}");
        let err = fuse(&other, strategy).unwrap_err();
        assert!(err.contains("`resource.rep`"), "{strategy:?}: {err}");
    }
}
