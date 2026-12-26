//! #597: a call between two fused components is matched through the caller's
//! `canon lower` and the callee's `canon lift`, so the core names a producer
//! picks do not matter. Where meld cannot follow the callee's export to a
//! lift, it refuses instead of leaving a host import at exit 0.

use meld_core::{Fuser, FuserConfig, HandleTable, MemoryStrategy};

const STRATEGIES: [MemoryStrategy; 2] = [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory];

fn fuse(wat: &str, strategy: MemoryStrategy, handles: HandleTable) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        attestation: false,
        memory_strategy: strategy,
        handle_table: handles,
        ..Default::default()
    });
    let bytes = wat::parse_str(wat).map_err(|e| format!("wat: {e}"))?;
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

/// Runs the fused module without any import.
fn run_fused(core: &[u8]) -> u32 {
    let mut config = wasmtime::Config::new();
    config.wasm_multi_memory(true);
    let engine = wasmtime::Engine::new(&config).unwrap();
    let module = wasmtime::Module::new(&engine, core).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).expect("no imports left");
    let run = instance
        .get_typed_func::<(), u32>(&mut store, "run")
        .unwrap();
    run.call(&mut store, ()).unwrap()
}

fn assert_fuses_to_the_same_answer(what: &str, wat: &str) {
    let expected = run_unfused(wat);
    for strategy in STRATEGIES {
        let core = fuse(wat, strategy, HandleTable::PerInstance)
            .unwrap_or_else(|e| panic!("{what} {strategy:?}: {e}"));
        assert_eq!(run_fused(&core), expected, "{what} {strategy:?}");
    }
}

/// `add` gives a + b and `sub` gives a - b; `run` is add(40, 2) * 100 +
/// sub(40, 2). `caller` and `callee` are the core names of (add, sub).
fn two_functions(caller: [(&str, &str); 2], callee: [&str; 2], by_interface: bool) -> String {
    let [(m1, f1), (m2, f2)] = caller;
    let [e1, e2] = callee;
    // Two bags when the two imports come from different core modules.
    let with = if m1 == m2 {
        format!(
            r#"(with "{m1}" (instance (export "{f1}" (func $add)) (export "{f2}" (func $sub))))"#
        )
    } else {
        format!(
            r#"(with "{m1}" (instance (export "{f1}" (func $add))))
               (with "{m2}" (instance (export "{f2}" (func $sub))))"#
        )
    };
    let sig = r#"(param "a" u32) (param "b" u32) (result u32)"#;
    let exports = if by_interface {
        r#"(instance $api (export "add" (func $add)) (export "sub" (func $sub)))
           (export "t:t/api" (instance $api))"#
    } else {
        r#"(export "add" (func $add)) (export "sub" (func $sub))"#
    };
    let arg = if by_interface {
        r#"(with "t:t/api" (instance $s "t:t/api"))"#
    } else {
        r#"(with "t:t/api" (instance $s))"#
    };
    format!(
        r#"(component
  (component $S
    (core module $m
      (memory (export "memory") 1)
      (func (export "{e1}") (param i32 i32) (result i32) (i32.add (local.get 0) (local.get 1)))
      (func (export "{e2}") (param i32 i32) (result i32) (i32.sub (local.get 0) (local.get 1))))
    (core instance $i (instantiate $m))
    (func $add {sig} (canon lift (core func $i "{e1}")))
    (func $sub {sig} (canon lift (core func $i "{e2}")))
    {exports})
  (component $C
    (import "t:t/api" (instance $s
      (export "add" (func {sig})) (export "sub" (func {sig}))))
    (core func $add (canon lower (func $s "add")))
    (core func $sub (canon lower (func $s "sub")))
    (core module $m
      (import "{m1}" "{f1}" (func $add (param i32 i32) (result i32)))
      (import "{m2}" "{f2}" (func $sub (param i32 i32) (result i32)))
      (memory (export "memory") 1)
      (func (export "run") (result i32)
        (i32.add
          (i32.mul (call $add (i32.const 40) (i32.const 2)) (i32.const 100))
          (call $sub (i32.const 40) (i32.const 2)))))
    (core instance $i (instantiate $m {with}))
    (func (export "run") (result u32) (canon lift (core func $i "run"))))
  (instance $s (instantiate $S))
  (instance $c (instantiate $C {arg}))
  (export "run" (func $c "run")))"#
    )
}

// rivet: verifies SWV-185
#[test]
fn core_names_do_not_matter() {
    let standard = [("t:t/api", "add"), ("t:t/api", "sub")];
    let short = [("e", "x"), ("e", "y")];
    let standard_callee = ["t:t/api#add", "t:t/api#sub"];
    for by_interface in [false, true] {
        for (what, caller, callee) in [
            ("standard names", standard, standard_callee),
            ("other caller names", short, standard_callee),
            ("other callee names", standard, ["p", "q"]),
            ("other names", short, ["p", "q"]),
            // Each core name is the other function's name.
            ("crossed caller", [("e", "sub"), ("e", "add")], ["p", "q"]),
            ("crossed callee", short, ["sub", "add"]),
            // The same field from two core modules.
            ("same field", [("a", "f"), ("b", "f")], ["p", "q"]),
        ] {
            let wat = two_functions(caller, callee, by_interface);
            assert_eq!(run_unfused(&wat), 4238);
            let what = format!("{what}, interface {by_interface}");
            assert_fuses_to_the_same_answer(&what, &wat);
        }
    }
}

/// A world-level function, bound by the composition under a name that is
/// neither component's core name. The outer component swaps two of them.
// rivet: verifies SWV-185
#[test]
fn world_functions_follow_the_composition() {
    let wat = r#"(component
  (component $S
    (core module $m
      (memory (export "memory") 1)
      (func (export "p") (result i32) (i32.const 7))
      (func (export "q") (result i32) (i32.const 3)))
    (core instance $i (instantiate $m))
    (func (export "seven") (result u32) (canon lift (core func $i "p")))
    (func (export "three") (result u32) (canon lift (core func $i "q"))))
  (component $C
    (import "three" (func $a (result u32)))
    (import "seven" (func $b (result u32)))
    (core func $la (canon lower (func $a)))
    (core func $lb (canon lower (func $b)))
    (core module $m
      (import "e" "a" (func $a (result i32)))
      (import "e" "b" (func $b (result i32)))
      (memory (export "memory") 1)
      (func (export "run") (result i32)
        (i32.add (i32.mul (call $a) (i32.const 10)) (call $b))))
    (core instance $i (instantiate $m
      (with "e" (instance (export "a" (func $la)) (export "b" (func $lb))))))
    (func (export "run") (result u32) (canon lift (core func $i "run"))))
  (instance $s (instantiate $S))
  (instance $c (instantiate $C
    (with "three" (func $s "seven"))
    (with "seven" (func $s "three"))))
  (export "run" (func $c "run")))"#;
    assert_eq!(run_unfused(wat), 73);
    for strategy in STRATEGIES {
        match fuse(wat, strategy, HandleTable::PerInstance) {
            Ok(core) => assert_eq!(run_fused(&core), 73, "{strategy:?}"),
            // Both components use both names: meld may refuse, not guess.
            Err(e) => assert!(e.contains("#597"), "{strategy:?}: {e}"),
        }
    }
}

/// The callee's export is built by a nested component, as wit-component does
/// for an interface with its own types, and the core names are not the ones
/// meld knows. meld does not follow a nested component's exports.
// rivet: verifies SWV-185
#[test]
fn an_export_meld_cannot_trace_is_refused() {
    let wat = two_functions([("e", "x"), ("e", "y")], ["p", "q"], true).replace(
        r#"(instance $api (export "add" (func $add)) (export "sub" (func $sub)))"#,
        r#"(component $shim
             (import "f1" (func $f1 (param "a" u32) (param "b" u32) (result u32)))
             (import "f2" (func $f2 (param "a" u32) (param "b" u32) (result u32)))
             (export "add" (func $f1)) (export "sub" (func $f2)))
           (instance $api (instantiate $shim (with "f1" (func $add)) (with "f2" (func $sub))))"#,
    );
    assert_eq!(run_unfused(&wat), 4238);
    for strategy in STRATEGIES {
        let err = fuse(&wat, strategy, HandleTable::PerInstance).unwrap_err();
        assert!(err.contains("#597"), "{strategy:?}: {err}");
    }
}

/// An async resource method that returns a stream, with short core names on
/// either side: the call becomes an ADR-10 edge to the lifted function.
// rivet: verifies SWV-185
#[test]
fn an_async_method_becomes_an_edge_whatever_the_core_names_are() {
    let wat = include_str!("fixtures/issue_597/async_method_stream.wat");
    let core = fuse(wat, MemoryStrategy::MultiMemory, HandleTable::Single).expect("fuses");
    let text = wasmprinter::print_bytes(&core).unwrap();
    let import = |name: &str| text.contains(&format!("(import \"s\" \"{name}\""));
    assert!(!import("[constructor]counter"), "the constructor is wired");
    for part in ["start", "callback", "return"] {
        let export = format!("pulseengine:async-edge/0/{part}");
        assert!(text.contains(&export), "no export {export}");
    }
    // The adapter for one memory per component was refused by the stream.
    let err = fuse(wat, MemoryStrategy::MultiMemory, HandleTable::PerInstance).unwrap_err();
    assert!(err.contains("#666"), "{err}");
}

/// Two functions lift the same core export, which gives 258, one as `u32` and
/// one as `u8`. The Canonical ABI makes 2 of the `u8`, so each call has to
/// use the type of its own lift.
// rivet: verifies SWV-185
#[test]
fn two_lifts_of_one_core_export_keep_their_types() {
    // Either order, so that taking the first or the last lift fails.
    for (first, second, expected) in [("u32", "u8", 258_002), ("u8", "u32", 2_258)] {
        let wat = format!(
            r#"(component
  (component $S
    (core module $m
      (memory (export "memory") 1)
      (func (export "p") (result i32) (i32.const 258)))
    (core instance $i (instantiate $m))
    (func (export "first") (result {first}) (canon lift (core func $i "p")))
    (func (export "second") (result {second}) (canon lift (core func $i "p"))))
  (component $C
    (import "t:t/api" (instance $s
      (export "first" (func (result {first}))) (export "second" (func (result {second})))))
    (core func $a (canon lower (func $s "first")))
    (core func $b (canon lower (func $s "second")))
    (core module $m
      (import "e" "x" (func $a (result i32)))
      (import "e" "y" (func $b (result i32)))
      (memory (export "memory") 1)
      (func (export "run") (result i32)
        (i32.add (i32.mul (call $a) (i32.const 1000)) (call $b))))
    (core instance $i (instantiate $m
      (with "e" (instance (export "x" (func $a)) (export "y" (func $b))))))
    (func (export "run") (result u32) (canon lift (core func $i "run"))))
  (instance $s (instantiate $S))
  (instance $c (instantiate $C (with "t:t/api" (instance $s))))
  (export "run" (func $c "run")))"#
        );
        assert_eq!(run_unfused(&wat), expected);
        assert_fuses_to_the_same_answer(&format!("{first} then {second}"), &wat);
    }
}

/// A traced call whose parameter type comes from an outer alias, which meld
/// does not resolve, is refused. The control defines the same type inside the
/// callee and fuses.
// rivet: verifies SWV-185
#[test]
fn a_traced_call_with_an_unresolved_type_is_refused() {
    let wat = |callee_type: &str| {
        format!(
            r#"(component
  (type $outer (tuple u8 u32))
  (component $S
    {callee_type}
    (core module $m
      (memory (export "memory") 1)
      (func (export "p") (param i32 i32) (result i32) (i32.add (local.get 0) (local.get 1))))
    (core instance $i (instantiate $m))
    (func (export "add") (param "t" $t) (result u32) (canon lift (core func $i "p"))))
  (component $C
    (type $t (tuple u8 u32))
    (import "t:t/api" (instance $s
      (alias outer $C $t (type $t))
      (export "add" (func (param "t" $t) (result u32)))))
    (core func $a (canon lower (func $s "add")))
    (core module $m
      (import "e" "x" (func $a (param i32 i32) (result i32)))
      (memory (export "memory") 1)
      (func (export "run") (result i32) (call $a (i32.const 40) (i32.const 2))))
    (core instance $i (instantiate $m (with "e" (instance (export "x" (func $a))))))
    (func (export "run") (result u32) (canon lift (core func $i "run"))))
  (instance $s (instantiate $S))
  (instance $c (instantiate $C (with "t:t/api" (instance $s))))
  (export "run" (func $c "run")))"#
        )
    };
    let control = wat("(type $t (tuple u8 u32))");
    assert_eq!(run_unfused(&control), 42);
    assert_fuses_to_the_same_answer("type defined in the callee", &control);

    let aliased = wat("(alias outer 1 $outer (type $t))");
    assert_eq!(run_unfused(&aliased), 42);
    for strategy in STRATEGIES {
        let err = fuse(&aliased, strategy, HandleTable::PerInstance).unwrap_err();
        assert!(
            err.contains("cannot resolve every type") && err.contains("#597"),
            "{strategy:?}: {err}"
        );
    }
}
