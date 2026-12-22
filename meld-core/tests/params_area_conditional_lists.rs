//! SR-178: with more than 16 flat values the params travel as a block in
//! memory. A list or string in the payload of an option, result or variant in
//! that block is copied like any other. The callee's memory holds 99 where the
//! caller's holds data, so a list that was not copied reads 99. Every fused run is compared with the same pair unfused.

use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use wasmtime::{Config, Engine, Linker, Module, Store};

/// Where the caller puts the block, and the offset of the last param in it.
const BLOCK: u32 = 1000;
const LAST: u32 = 64;

struct Case {
    name: &'static str,
    ty: &'static str,
    /// Words the caller stores: (address, value).
    stores: &'static [(u32, u32)],
    /// What the callee returns, given the block's address in local 0.
    read: &'static str,
    /// What a correct run gives. `None`: a trap.
    want: Option<u32>,
}

const L: u32 = BLOCK + LAST;
const FAR: u32 = 0xffff_fff0;

const CASES: &[Case] = &[
    Case {
        name: "option some",
        ty: "(option (list u32))",
        stores: &[(500, 11), (504, 22), (L, 1), (L + 4, 500), (L + 8, 2)],
        read: "(i32.load offset=4 (i32.load offset=68 (local.get 0)))",
        want: Some(22),
    },
    Case {
        name: "option none, garbage in the payload",
        ty: "(option (list u32))",
        stores: &[(L, 0), (L + 4, FAR), (L + 8, 5)],
        read: "(i32.add (i32.const 7) (i32.load8_u offset=64 (local.get 0)))",
        want: Some(7),
    },
    Case {
        name: "option some, pointer outside the memory",
        ty: "(option (list u32))",
        stores: &[(L, 1), (L + 4, FAR), (L + 8, 5)],
        read: "(i32.const 7)",
        want: None,
    },
    Case {
        name: "result ok",
        ty: "(result (list u32) (error u32))",
        stores: &[(500, 11), (L, 0), (L + 4, 500), (L + 8, 1)],
        read: "(i32.load (i32.load offset=68 (local.get 0)))",
        want: Some(11),
    },
    Case {
        name: "result err, the number stays as it is",
        ty: "(result (list u32) (error u32))",
        stores: &[(L, 1), (L + 4, 77), (L + 8, 1)],
        read: "(i32.load offset=68 (local.get 0))",
        want: Some(77),
    },
    Case {
        name: "option option some some",
        ty: "(option (option (list u32)))",
        stores: &[(500, 11), (L, 1), (L + 4, 1), (L + 8, 500), (L + 12, 1)],
        read: "(i32.load (i32.load offset=72 (local.get 0)))",
        want: Some(11),
    },
    Case {
        name: "option none, an inner some in the garbage",
        ty: "(option (option (list u32)))",
        stores: &[(L, 0), (L + 4, 1), (L + 8, FAR), (L + 12, 1)],
        read: "(i32.add (i32.const 7) (i32.load8_u offset=64 (local.get 0)))",
        want: Some(7),
    },
    Case {
        name: "option tuple",
        ty: "(option (tuple u32 (list u32)))",
        stores: &[(500, 11), (L, 1), (L + 4, 3), (L + 8, 500), (L + 12, 1)],
        read: "(i32.add (i32.load offset=68 (local.get 0)) (i32.load (i32.load offset=72 (local.get 0))))",
        want: Some(14),
    },
    Case {
        name: "option list of lists",
        ty: "(option (list (list u32)))",
        stores: &[
            (500, 11),
            (600, 33),
            (520, 500),
            (524, 1),
            (528, 600),
            (532, 1),
            (L, 1),
            (L + 4, 520),
            (L + 8, 2),
        ],
        read: "(i32.load (i32.load offset=8 (i32.load offset=68 (local.get 0))))",
        want: Some(33),
    },
    Case {
        name: "list and option list",
        ty: "(tuple (list u32) (option (list u32)))",
        stores: &[
            (500, 11),
            (600, 33),
            (L, 500),
            (L + 4, 1),
            (L + 8, 1),
            (L + 12, 600),
            (L + 16, 1),
        ],
        read: "(i32.add (i32.load (i32.load offset=64 (local.get 0))) (i32.load (i32.load offset=76 (local.get 0))))",
        want: Some(44),
    },
    Case {
        name: "option string",
        ty: "(option string)",
        stores: &[(500, 0x4443_4241), (L, 1), (L + 4, 500), (L + 8, 4)],
        read: "(i32.load (i32.load offset=68 (local.get 0)))",
        want: Some(0x4443_4241),
    },
];

fn head(ty: &str) -> String {
    let numbers: String = (0..16).map(|i| format!("(param \"p{i}\" u32) ")).collect();
    format!("{numbers} (param \"last\" {ty})")
}

/// `wide` returns a pair, which the core function hands over through memory.
fn callee(c: &Case, wide: bool, encoding: &str) -> String {
    let (ty, result, body) = (
        head(c.ty),
        if wide { "(tuple u32 u32)" } else { "u32" },
        if wide {
            format!(
                "(i32.store (i32.const 8000) (i32.const 5)) (i32.store (i32.const 8004) {}) (i32.const 8000)",
                c.read
            )
        } else {
            c.read.to_string()
        },
    );
    let nines = "\\63\\00\\00\\00".repeat(100);
    format!(
        r#"(component
  (core module $m (memory (export "memory") 1) (data (i32.const 400) "{nines}") (global $n (mut i32) (i32.const 9000))
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32) (local $a i32)
      (local.set $a (i32.and (i32.add (global.get $n) (i32.const 7)) (i32.const -8)))
      (global.set $n (i32.add (local.get $a) (local.get 3))) (local.get $a))
    (func (export "x:y/i@0.1.0#f") (param i32) (result i32) {body}))
  (core instance $i (instantiate $m))
  (func $f {ty} (result {result}) (canon lift (core func $i "x:y/i@0.1.0#f") (memory (core memory $i "memory")) (realloc (core func $i "cabi_realloc")) string-encoding={encoding}))
  (instance $x (export "f" (func $f))) (export "x:y/i@0.1.0" (instance $x)))"#
    )
}

fn caller(c: &Case, wide: bool, encoding: &str) -> String {
    let (ty, result, sig, call) = (
        head(c.ty),
        if wide { "(tuple u32 u32)" } else { "u32" },
        if wide {
            "(param i32 i32)"
        } else {
            "(param i32) (result i32)"
        },
        if wide {
            "(call $f (i32.const 1000) (i32.const 2000)) (i32.load (i32.const 2004))"
        } else {
            "(call $f (i32.const 1000))"
        },
    );
    let stores: String = c
        .stores
        .iter()
        .map(|(a, v)| format!("(i32.store (i32.const {a}) (i32.const {v})) "))
        .collect();
    let args = if wide {
        "(local.get 0) (local.get 1)"
    } else {
        "(local.get 0)"
    };
    // The lowered import needs the module's memory, and the module needs the
    // import, so it goes through a table that is filled last, as wit-component
    // does it.
    format!(
        r#"(component
  (import "x:y/i@0.1.0" (instance $x (export "f" (func {ty} (result {result})))))
  (core module $shim (type $t (func {sig})) (table (export "t") 1 1 funcref)
    (func (export "f") (type $t) {args} (call_indirect (type $t) (i32.const 0))))
  (core instance $s (instantiate $shim))
  (core module $m (import "x:y/i@0.1.0" "f" (func $f {sig})) (memory (export "memory") 1)
    (func (export "run") (result i32) {stores} {call}))
  (core instance $i (instantiate $m (with "x:y/i@0.1.0" (instance (export "f" (func $s "f"))))))
  (core func $f (canon lower (func $x "f") (memory (core memory $i "memory")) string-encoding={encoding}))
  (core module $fill (import "" "t" (table 1 1 funcref)) (import "" "f" (func $f {sig})) (elem (i32.const 0) func $f))
  (core instance (instantiate $fill (with "" (instance (export "t" (table $s "t")) (export "f" (func $f))))))
  (func (export "run") (result u32) (canon lift (core func $i "run"))))"#
    )
}

/// `None` is a trap.
fn unfused(callee: &str, caller: &str) -> Option<u32> {
    let text = format!(
        "(component {} {} (instance $p (instantiate $callee)) (instance $r (instantiate $caller (with \"x:y/i@0.1.0\" (instance $p \"x:y/i@0.1.0\")))) (export \"run\" (func $r \"run\")))",
        callee.replacen("(component", "(component $callee", 1),
        caller.replacen("(component", "(component $caller", 1)
    );
    let engine = Engine::default();
    let c = wasmtime::component::Component::new(&engine, wat::parse_str(&text).unwrap()).unwrap();
    let mut s = Store::new(&engine, ());
    let i = wasmtime::component::Linker::<()>::new(&engine)
        .instantiate(&mut s, &c)
        .unwrap();
    let run = i.get_typed_func::<(), (u32,)>(&mut s, "run").unwrap();
    run.call(&mut s, ()).ok().map(|v| v.0)
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    Multi,
    Domains,
    Shared,
}

/// `Err` is a refusal, `Ok(None)` a trap.
fn fused(callee: &str, caller: &str, mode: Mode) -> Result<Option<u32>, String> {
    let two = mode == Mode::Domains;
    let mut f = Fuser::new(FuserConfig {
        memory_strategy: if mode == Mode::Multi {
            MemoryStrategy::MultiMemory
        } else {
            MemoryStrategy::SharedMemory
        },
        address_rebasing: two,
        pack_rebase: two,
        domains: if two { vec![vec![0], vec![1]] } else { vec![] },
        attestation: false,
        ..Default::default()
    });
    for (n, t) in [("caller", caller), ("callee", callee)] {
        f.add_component_named(&wat::parse_str(t).unwrap(), Some(n))
            .unwrap();
    }
    let out = f.fuse().map_err(|e| e.to_string())?;
    let mut cfg = Config::new();
    cfg.wasm_multi_memory(true);
    let engine = Engine::new(&cfg).unwrap();
    let m = Module::new(&engine, &out).expect("the fused module is valid");
    let mut s = Store::new(&engine, ());
    let i = Linker::new(&engine).instantiate(&mut s, &m).unwrap();
    let run = i.get_typed_func::<(), u32>(&mut s, "run").unwrap();
    Ok(run.call(&mut s, ()).ok())
}

// rivet: verifies SR-178
// rivet: verifies SWV-188
#[test]
fn a_conditional_list_in_the_params_block_reaches_the_callee() {
    let mut wrong = Vec::new();
    for c in CASES {
        for wide in [false, true] {
            let (p, r) = (callee(c, wide, "utf8"), caller(c, wide, "utf8"));
            assert_eq!(unfused(&p, &r), c.want, "guard: {} unfused", c.name);
            for mode in [Mode::Multi, Mode::Domains] {
                let got = fused(&p, &r, mode);
                if got != Ok(c.want) {
                    wrong.push(format!("{} wide={wide} {mode:?}: {got:?}", c.name));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// With differing encodings the text must arrive right or the call is refused.
// rivet: verifies SR-178
#[test]
fn a_conditional_string_in_the_params_block_is_never_passed_in_the_wrong_encoding() {
    let c = CASES.iter().find(|c| c.name == "option string").unwrap();
    let mut wrong = Vec::new();
    for from in ["utf8", "utf16", "latin1+utf16"] {
        for to in ["utf8", "utf16", "latin1+utf16"] {
            let (p, r) = (callee(c, false, to), caller(c, false, from));
            let want = unfused(&p, &r);
            for mode in [Mode::Multi, Mode::Domains] {
                match fused(&p, &r, mode) {
                    Ok(got) if got != want => wrong.push(format!(
                        "{from} -> {to} {mode:?}: {got:?}, unfused {want:?}"
                    )),
                    other => println!("{from} -> {to} {mode:?}: {other:?}"),
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// One plain shared memory gives the same results.
// rivet: verifies SR-178
#[test]
fn a_shared_memory_gives_the_same_results() {
    for c in CASES.iter().filter(|c| c.want.is_some()) {
        let got = fused(
            &callee(c, false, "utf8"),
            &caller(c, false, "utf8"),
            Mode::Shared,
        );
        assert_eq!(got, Ok(c.want), "{}", c.name);
    }
}
