//! #548: an async edge carries a `borrow` of a resource the callee defines,
//! such as a method's `self`.
//!
//! The caller passes its handle; the Canonical ABI gives the defining
//! component's core function the representation instead. The start adapter
//! converts it with the callee's own `resource.rep`. Every other resource
//! value on an async edge is still refused.
//!
//! In the fixtures the callee defines two resources named `r`, in different
//! interfaces. The host below knows which interface each handle belongs to
//! and fails on a `resource.rep` through the other interface, or through the
//! caller's copy of the import. Unfused, `run()` returns 10071013 (wasmtime
//! CLI 52.0.0-dev): 1007 * 10000 + 1008 + 5.

use std::path::Path;
use std::sync::{Arc, Mutex};

use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use wasmtime::{Config, Engine, Extern, Linker, Module, Store, Val};

fn fixture(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/async_edge_borrow")
        .join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("tracked fixture {name}: {e}"))
}

fn fuse(components: &[&str]) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    for wat in components {
        let bytes = wat::parse_str(wat).expect("fixture parses");
        wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
            .validate_all(&bytes)
            .expect("fixture is a valid component");
        fuser.add_component(&bytes).map_err(|e| e.to_string())?;
    }
    fuser.fuse().map_err(|e| e.to_string())
}

#[derive(Default)]
struct Host {
    /// Handle `i + 1` is entry `i`: (interface, representation).
    handles: Vec<(String, i32)>,
    returned: Option<i32>,
}

/// Run `run()` with a host that has one handle table and answers the async
/// call like a runtime whose callee returns at once.
fn run(core: &[u8]) -> Result<i32, wasmtime::Error> {
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config)?;
    let module = Module::new(&engine, core)?;
    let host: Arc<Mutex<Host>> = Arc::default();
    let mut linker: Linker<()> = Linker::new(&engine);
    for import in module.imports() {
        let wasmtime::ExternType::Func(ty) = import.ty() else {
            panic!("unexpected import {}::{}", import.module(), import.name());
        };
        let (interface, name) = (import.module().to_string(), import.name().to_string());
        let host = host.clone();
        linker.func_new(
            import.module(),
            import.name(),
            ty,
            move |mut caller, args, results| {
                match name.as_str() {
                    "[resource-new]r" => {
                        let mut host = host.lock().unwrap();
                        host.handles.push((interface.clone(), args[0].unwrap_i32()));
                        results[0] = Val::I32(host.handles.len() as i32);
                    }
                    "[resource-rep]r" => {
                        let handle = args[0].unwrap_i32();
                        let host = host.lock().unwrap();
                        let (owner, rep) = (handle as usize)
                            .checked_sub(1)
                            .and_then(|i| host.handles.get(i))
                            .ok_or_else(|| wasmtime::Error::msg(format!("no handle {handle}")))?;
                        if *owner != interface {
                            return Err(wasmtime::Error::msg(format!(
                                "handle {handle} is from {owner}, not {interface}"
                            )));
                        }
                        results[0] = Val::I32(*rep);
                    }
                    n if n.starts_with("[task-return]") => {
                        host.lock().unwrap().returned = Some(args[0].unwrap_i32());
                    }
                    n if n.starts_with("[async-lower]") => {
                        let mut export = |n: &str| {
                            let name = format!("pulseengine:async-edge/0/{n}");
                            caller.get_export(&name).and_then(Extern::into_func)
                        };
                        let start = export("start").expect("start adapter");
                        let ret = export("return").expect("return adapter");
                        let (retptr, params) = args.split_last().expect("retptr");
                        let mut code = [Val::I32(-1)];
                        start.call(&mut caller, params, &mut code)?;
                        assert_eq!(code[0].unwrap_i32(), 0, "the callee exits at once");
                        let value = host.lock().unwrap().returned.take();
                        let value = Val::I32(value.expect("task.return ran"));
                        ret.call(&mut caller, &[*retptr, value], &mut [])?;
                        results[0] = Val::I32(2);
                    }
                    _ => {
                        return Err(wasmtime::Error::msg(format!(
                            "unexpected call: {interface}::{name}"
                        )));
                    }
                }
                Ok(())
            },
        )?;
    }
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &module)?;
    instance
        .get_typed_func::<(), i32>(&mut store, "run")?
        .call(&mut store, ())
}

#[test]
fn borrowed_self_and_parameter_reach_the_callee_as_representations() {
    let core = fuse(&[&fixture("caller.wat"), &fixture("callee.wat")]).expect("fuses");
    assert_eq!(run(&core).expect("runs"), 10_071_013);
}

/// A callee whose `use-it` takes `PARAM`, where `$r` is the resource `DEF`.
fn callee(def: &str, param: &str) -> String {
    r#"
(component
  DEF
  (core module $m
    (import "e" "ret" (func $ret))
    (func (export "[async-lift]test:x/api#use-it") (param i32) (result i32)
      (call $ret) (i32.const 0))
    (func (export "[callback][async-lift]test:x/api#use-it")
      (param i32 i32 i32) (result i32) (i32.const 0)))
  (core func $ret (canon task.return))
  (core instance $e (export "ret" (func $ret)))
  (core instance $i (instantiate $m (with "e" (instance $e))))
  (type $param (PARAM $r))
  (type $ft (func async (param "x" $param)))
  (func $f (type $ft)
    (canon lift (core func $i "[async-lift]test:x/api#use-it") async
      (callback (core func $i "[callback][async-lift]test:x/api#use-it"))))
  (component $shim
    (import "r" (type $r (sub resource)))
    (type $param (PARAM $r))
    (import "f" (func $f async (param "x" $param)))
    (export $r2 "r" (type $r))
    (type $param2 (PARAM $r2))
    (export "use-it" (func $f) (func async (param "x" $param2))))
  (instance $api (instantiate $shim (with "r" (type $r)) (with "f" (func $f))))
  (export "test:x/api" (instance $api)))
"#
    .replace("DEF", def)
    .replace("PARAM", param)
}

fn caller(param: &str) -> String {
    r#"
(component
  (import "test:x/api" (instance $api
    (export "r" (type $r (sub resource)))
    (type $param (PARAM $r))
    (export "use-it" (func async (param "x" $param)))))
  (core module $m
    (import "test:x/api" "[async-lower]use-it" (func (param i32) (result i32)))
    (func (export "run")))
  (alias export $api "use-it" (func $f))
  (core func $lowered (canon lower (func $f) async))
  (core instance $args (export "[async-lower]use-it" (func $lowered)))
  (core instance (instantiate $m (with "test:x/api" (instance $args)))))
"#
    .replace("PARAM", param)
}

#[test]
fn an_owned_resource_is_refused() {
    let callee = callee("(type $r (resource (rep i32)))", "own");
    let err = fuse(&[&caller("own"), &callee]).expect_err("own is not carried");
    assert!(err.contains("owned resources"), "{err}");
}

/// The callee would need a handle of its own here, not a representation.
#[test]
fn a_borrow_of_a_resource_the_callee_does_not_define_is_refused() {
    let callee = callee(r#"(import "r" (type $r (sub resource)))"#, "borrow");
    let err = fuse(&[&caller("borrow"), &callee]).expect_err("the resource is imported");
    assert!(err.contains("the callee does not define"), "{err}");
}

/// The callee names no `resource.new` or `resource.rep` for its resource, so
/// nothing says which import converts its handles. meld does not guess.
#[test]
fn a_borrow_without_a_known_resource_rep_is_refused() {
    let callee = callee("(type $r (resource (rep i32)))", "borrow");
    let err = fuse(&[&caller("borrow"), &callee]).expect_err("no resource.rep");
    assert!(err.contains("could not identify"), "{err}");
}
