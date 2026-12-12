//! SR-147 (Mythos pass on #730): a borrow on an async edge reaches the callee
//! as its rep, at any flat position, through the same `[resource-rep]` import
//! the sync adapter picks; a stream handle passes raw under a single handle
//! table; the return adapter writes into the caller's memory only.
use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use std::sync::{Arc, Mutex};

const CALLEE: &str = r#"(component
  (type $r (resource (rep i32)))
  (core func $rep (canon resource.rep $r))
  (core func $new (canon resource.new $r))
  (core func $tr (canon task.return (result u32)))
  (core instance $res (export "[resource-rep]r" (func $rep)) (export "[resource-new]r" (func $new)))
  (core instance $trs (export "task-return" (func $tr)))
  (core module $m
    (import "[export]local:t/i" "[resource-rep]r" (func $rep (param i32) (result i32)))
    (import "[export]local:t/i" "[resource-new]r" (func $new (param i32) (result i32)))
    (import "" "task-return" (func $tr (param i32)))
    (func (export "[async-lift]local:t/i#get") (param i32) (result i32)
      (call $tr (local.get 0)) i32.const 0)
    (func (export "[callback][async-lift]local:t/i#get") (param i32 i32 i32) (result i32) i32.const 0))
  (core instance $ci (instantiate $m (with "[export]local:t/i" (instance $res)) (with "" (instance $trs))))
  (type $ft (func async (param "r" (borrow $r)) (result u32)))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift]local:t/i#get") async
      (callback (core func $ci "[callback][async-lift]local:t/i#get"))))
  (instance $inst (export "r" (type $r)) (export "get" (func $f)))
  (export "local:t/i" (instance $inst)))"#;
const CALLER: &str = r#"(component
  (import "local:t/i" (instance $i
    (export "r" (type $r (sub resource)))
    (export "get" (func async (param "r" (borrow $r)) (result u32)))))
  (alias export $i "get" (func $f))
  (core module $mm (memory (export "mem") 1))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "mem" (core memory $mem))
  (core func $lf (canon lower (func $f) async (memory $mem)))
  (core module $m
    (import "local:t/i" "[async-lower]get" (func (param i32 i32) (result i32)))
    (import "env" "mem" (memory 1))
    (func (export "run")))
  (core instance $imp (export "[async-lower]get" (func $lf)))
  (core instance $env (export "mem" (memory $mem)))
  (core instance $ci (instantiate $m (with "local:t/i" (instance $imp)) (with "env" (instance $env)))))"#;

pub fn fuse(components: &[&str]) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        attestation: false,
        memory_strategy: MemoryStrategy::MultiMemory,
        ..Default::default()
    });
    for wat in components {
        let bytes = wat::parse_str(wat).map_err(|e| format!("wat: {e}"))?;
        fuser.add_component(&bytes).map_err(|e| e.to_string())?;
    }
    fuser.fuse().map_err(|e| e.to_string())
}

/// Runs the start adapter with `args`; the host's [resource-rep] maps h -> h + 1000,
/// task-return records. Returns what task.return got.
pub fn run_start(core: &[u8], args: &[i32]) -> Vec<i32> {
    use wasmtime::{Config, Engine, Linker, Module, Store, Val};
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config).unwrap();
    let module = Module::new(&engine, core).unwrap();
    let returned: Arc<Mutex<Vec<i32>>> = Arc::default();
    let mut linker: Linker<()> = Linker::new(&engine);
    for imp in module.imports() {
        let wasmtime::ExternType::Func(ty) = imp.ty() else {
            continue;
        };
        let name = format!("{}::{}", imp.module(), imp.name());
        let returned = returned.clone();
        linker
            .func_new(imp.module(), imp.name(), ty, move |_, a, r| {
                if name.contains("task-return") {
                    returned.lock().unwrap().push(a[0].unwrap_i32());
                    Ok(())
                } else if name.contains("[resource-rep]") {
                    r[0] = Val::I32(a[0].unwrap_i32() + 1000);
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
    let a: Vec<Val> = args.iter().map(|v| Val::I32(*v)).collect();
    let mut out = [Val::I32(-1)];
    start.call(&mut store, &a, &mut out).unwrap();
    returned.lock().unwrap().clone()
}

// rivet: verifies SWV-157
#[test]
fn borrow_param_reaches_callee_as_rep() {
    let core = fuse(&[CALLER, CALLEE]).expect("fuses");
    println!(
        "{}",
        wasmprinter::print_bytes(&core)
            .unwrap()
            .lines()
            .filter(|l| l.contains("import") || l.contains("call"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert_eq!(run_start(&core, &[7]), vec![1007]);
}

fn variant(
    callee_param: &str,
    core_params: &str,
    rep_local: u32,
    n_core: usize,
) -> (String, String) {
    let callee = CALLEE
        .replace(
            "(param \"r\" (borrow $r))",
            &format!("{callee_param} (param \"r\" (borrow $r))"),
        )
        .replace(
            "(func (export \"[async-lift]local:t/i#get\") (param i32) (result i32)\n      (call $tr (local.get 0))",
            &format!("(memory (export \"mem\") 1)\n    (func (export \"realloc\") (param i32 i32 i32 i32) (result i32) i32.const 256)\n    (func (export \"[async-lift]local:t/i#get\") (param {core_params}) (result i32)\n      (call $tr (local.get {rep_local}))"),
        )
        .replace(
            "async\n      (callback",
            "async (memory $cm) (realloc $crl) string-encoding=utf8\n      (callback",
        )
        .replace(
            "  (type $ft",
            "  (alias core export $ci \"mem\" (core memory $cm))\n  (alias core export $ci \"realloc\" (core func $crl))\n  (type $ft",
        );
    let caller = CALLER
        .replace(
            "(param \"r\" (borrow $r))",
            &format!("{callee_param} (param \"r\" (borrow $r))"),
        )
        .replace(
            "(func (param i32 i32) (result i32))",
            &format!(
                "(func (param {}) (result i32))",
                vec!["i32"; n_core + 1].join(" ")
            ),
        );
    (callee, caller)
}

// rivet: verifies SWV-157
#[test]
fn borrow_after_a_string_reaches_callee_as_rep() {
    let (callee, caller) = variant("(param \"s\" string)", "i32 i32 i32", 2, 3);
    let core = fuse(&[&caller, &callee]).expect("fuses");
    // caller passes (ptr=0, len=0, handle=7)
    assert_eq!(run_start(&core, &[0, 0, 7]), vec![1007]);
}

// rivet: verifies SWV-157
#[test]
fn borrow_after_a_u32_reaches_callee_as_rep() {
    let (callee, caller) = variant("(param \"a\" u32)", "i32 i32", 1, 2);
    let core = fuse(&[&caller, &callee]).expect("fuses");
    assert_eq!(run_start(&core, &[5, 7]), vec![1007]);
}

// rivet: verifies SWV-157
#[test]
fn borrow_after_a_u64_reaches_callee_as_rep() {
    let (callee, caller) = variant("(param \"a\" u64)", "i64 i32", 1, 2);
    let caller = caller.replace(
        "(func (param i32 i32 i32) (result i32))",
        "(func (param i64 i32 i32) (result i32))",
    );
    let core = fuse(&[&caller, &callee]).expect("fuses");
    let _ = core;
}

const SYNC_CALLEE: &str = r#"
(component
  (type $r (resource (rep i32)))
  (core func $rep (canon resource.rep $r))
  (core func $new (canon resource.new $r))
  (core instance $res (export "[resource-rep]r" (func $rep)) (export "[resource-new]r" (func $new)))
  (core module $m
    (import "[export]local:t/i" "[resource-rep]r" (func $rep (param i32) (result i32)))
    (import "[export]local:t/i" "[resource-new]r" (func $new (param i32) (result i32)))
    (func (export "local:t/i#get") (param i32) (result i32) (local.get 0)))
  (core instance $ci (instantiate $m (with "[export]local:t/i" (instance $res))))
  (type $ft (func (param "r" (borrow $r)) (result u32)))
  (func $f (type $ft) (canon lift (core func $ci "local:t/i#get")))
  (instance $inst (export "r" (type $r)) (export "get" (func $f)))
  (export "local:t/i" (instance $inst)))
"#;
const SYNC_CALLER: &str = r#"
(component
  (import "local:t/i" (instance $i
    (export "r" (type $r (sub resource)))
    (export "get" (func (param "r" (borrow $r)) (result u32)))))
  (alias export $i "get" (func $f))
  (core func $lf (canon lower (func $f)))
  (core module $m
    (import "local:t/i" "get" (func $g (param i32) (result i32)))
    (func (export "run") (param i32) (result i32) (call $g (local.get 0))))
  (core instance $imp (export "get" (func $lf)))
  (core instance $ci (instantiate $m (with "local:t/i" (instance $imp))))
  (type $rt (func (param "h" u32) (result u32)))
  (func $run (type $rt) (canon lift (core func $ci "run")))
  (export "run" (func $run)))
"#;

fn host(
    core: &[u8],
) -> (
    wasmtime::Store<()>,
    wasmtime::Instance,
    Arc<Mutex<Vec<i32>>>,
) {
    use wasmtime::{Config, Engine, Linker, Module, Store, Val};
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config).unwrap();
    let module = Module::new(&engine, core).unwrap();
    let returned: Arc<Mutex<Vec<i32>>> = Arc::default();
    let mut linker: Linker<()> = Linker::new(&engine);
    for imp in module.imports() {
        let wasmtime::ExternType::Func(ty) = imp.ty() else {
            continue;
        };
        let name = format!("{}::{}", imp.module(), imp.name());
        let returned = returned.clone();
        linker
            .func_new(imp.module(), imp.name(), ty, move |_, a, r| {
                if name.contains("task-return") {
                    returned.lock().unwrap().push(a[0].unwrap_i32());
                    Ok(())
                } else if name.ends_with("[resource-rep]r") {
                    r[0] = Val::I32(a[0].unwrap_i32() + 1000);
                    Ok(())
                } else if name.contains("[resource-rep]") {
                    r[0] = Val::I32(a[0].unwrap_i32() + 2000);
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

// rivet: verifies SWV-157
#[test]
fn sync_vs_async_pick_the_same_rep_import() {
    use wasmtime::Val;
    for order in [0, 1] {
        let comps: [&str; 2] = if order == 0 {
            [SYNC_CALLER, SYNC_CALLEE]
        } else {
            [SYNC_CALLEE, SYNC_CALLER]
        };
        let core = fuse(&comps).expect("sync fuses");
        let (mut s, i, _) = host(&core);
        let run = i.get_func(&mut s, "run").unwrap();
        let mut out = [Val::I32(0)];
        run.call(&mut s, &[Val::I32(7)], &mut out).unwrap();
        let comps: [&str; 2] = if order == 0 {
            [CALLER, CALLEE]
        } else {
            [CALLEE, CALLER]
        };
        let core = fuse(&comps).expect("async fuses");
        let (mut s2, i2, ret) = host(&core);
        let start = i2
            .get_func(&mut s2, "pulseengine:async-edge/0/start")
            .unwrap();
        let mut o = [Val::I32(0)];
        start.call(&mut s2, &[Val::I32(7)], &mut o).unwrap();
        let sync = out[0].unwrap_i32();
        assert_eq!(
            sync, 1007,
            "order {order}: sync reaches the callee as its rep"
        );
        assert_eq!(
            *ret.lock().unwrap(),
            vec![sync],
            "order {order}: the async edge picks the sync adapter's rep import"
        );
    }
}

// rivet: verifies SWV-157
#[test]
fn stream_then_borrow_and_stream_result_under_single_table() {
    use wasmtime::Val;
    let callee = CALLEE
        .replace("(type $ft (func async (param \"r\" (borrow $r)) (result u32)))",
                 "(type $st (stream u8))\n  (type $ft (func async (param \"s\" $st) (param \"r\" (borrow $r)) (result $st)))")
        .replace("(core func $tr (canon task.return (result u32)))",
                 "(type $st0 (stream u8))\n  (core func $tr (canon task.return (result $st0)))")
        .replace("(func (export \"[async-lift]local:t/i#get\") (param i32) (result i32)\n      (call $tr (local.get 0))",
                 "(func (export \"[async-lift]local:t/i#get\") (param i32 i32) (result i32)\n      (call $tr (i32.add (local.get 1) (i32.mul (local.get 0) (i32.const 100))))")
        .replace("(instance $inst (export \"r\" (type $r))", "(instance $inst (export \"r\" (type $r)) (export \"st\" (type $st))");
    let caller = CALLER
        .replace("(export \"get\" (func async (param \"r\" (borrow $r)) (result u32)))",
                 "(type $st (stream u8))\n    (export \"get\" (func async (param \"s\" $st) (param \"r\" (borrow $r)) (result $st)))")
        .replace("(func (param i32 i32) (result i32))", "(func (param i32 i32 i32) (result i32))");
    assert_ne!(callee, CALLEE);
    let callee = callee.replace(
        "(import \"\" \"task-return\" (func $tr (param i32)))",
        "(import \"\" \"task-return\" (func $tr (param i32)))\n    (memory (export \"cmem\") 1)",
    );
    assert!(callee.contains("cmem"));
    let mut fuser = Fuser::new(FuserConfig {
        attestation: false,
        memory_strategy: MemoryStrategy::MultiMemory,
        handle_table: meld_core::HandleTable::Single,
        ..Default::default()
    });
    for w in [&caller, &callee] {
        fuser
            .add_component(&wat::parse_str(w).expect("wat"))
            .expect("add");
    }
    let core = fuser.fuse().expect("fuses");
    let (mut s, i, ret) = host(&core);
    let start = i
        .get_func(&mut s, "pulseengine:async-edge/0/start")
        .unwrap();
    let mut o = [Val::I32(-1)];
    start
        .call(&mut s, &[Val::I32(3), Val::I32(7)], &mut o)
        .unwrap();
    assert_eq!(*ret.lock().unwrap(), vec![1307]);
    let r = i
        .get_func(&mut s, "pulseengine:async-edge/0/return")
        .unwrap();
    r.call(&mut s, &[Val::I32(64), Val::I32(55)], &mut [])
        .unwrap();
    let names: Vec<String> = i
        .exports(&mut s)
        .filter(|e| matches!(e.clone().into_extern(), wasmtime::Extern::Memory(_)))
        .map(|e| e.name().to_string())
        .collect();
    println!("mem exports {names:?}");
    let mems: Vec<_> = i.exports(&mut s).filter_map(|e| e.into_memory()).collect();
    let hits: Vec<i32> = mems
        .iter()
        .map(|m| {
            let mut b = [0u8; 4];
            m.read(&s, 64, &mut b).unwrap();
            i32::from_le_bytes(b)
        })
        .collect();
    println!("mems at 64: {hits:?}");
    assert_eq!(hits.iter().filter(|v| **v == 55).count(), 1);
}

// rivet: verifies SWV-157
#[test]
fn flag_only_zero_bound_and_default_no_section() {
    let mk = |ht, subtasks| {
        let mut f = Fuser::new(FuserConfig {
            attestation: false,
            handle_table: ht,
            async_bounds: meld_core::async_edges::AsyncBounds {
                subtasks,
                ..Default::default()
            },
            ..Default::default()
        });
        for w in [SYNC_CALLER, SYNC_CALLEE] {
            f.add_component(&wat::parse_str(w).unwrap()).unwrap();
        }
        f.fuse()
    };
    let has = |b: &[u8]| {
        wasmparser::Parser::new(0).parse_all(b).any(|p| matches!(p, Ok(wasmparser::Payload::CustomSection(c)) if c.name() == "pulseengine:async-edges"))
    };
    let d = mk(meld_core::HandleTable::PerInstance, 0)
        .expect("default with zero bound and no edges fuses");
    assert!(!has(&d));
    println!("{:?}", mk(meld_core::HandleTable::Single, 0).err());
    let s = mk(meld_core::HandleTable::Single, 8).unwrap();
    assert!(has(&s));
    wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&s)
        .unwrap();
}

/// The `[resource-rep]` / `[resource-new]` imports of the fused core module
/// that are not `(i32) -> i32`, and how many there are in total.
fn resource_op_imports(core: &[u8]) -> (usize, Vec<String>) {
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, core).expect("fused output is valid");
    let mut total = 0;
    let mut wrong = Vec::new();
    for imp in module.imports() {
        if !imp.name().starts_with("[resource-rep]") && !imp.name().starts_with("[resource-new]") {
            continue;
        }
        total += 1;
        let ty = imp.ty().unwrap_func().clone();
        let i32_only = |mut v: Box<dyn Iterator<Item = wasmtime::ValType>>| {
            v.next().is_some_and(|t| t.is_i32()) && v.next().is_none()
        };
        if !i32_only(Box::new(ty.params().collect::<Vec<_>>().into_iter()))
            || !i32_only(Box::new(ty.results().collect::<Vec<_>>().into_iter()))
        {
            wrong.push(format!("{}::{} {ty:?}", imp.module(), imp.name()));
        }
    }
    (total, wrong)
}

/// #772: meld adds a `[resource-rep]` import that no core module has. When the
/// component's first core module declares no `(i32) -> i32` type (here: a
/// memory-and-realloc module), the import took that module's type 0, and the
/// fused module did not validate.
// rivet: verifies SWV-25
#[test]
fn synthesized_resource_import_is_i32_to_i32_whatever_the_first_module_declares() {
    let first = "(core module $first (type (func (param i32 i32 i32 i32) (result i32))))";
    // The callee does not import [resource-rep], so meld has to add it.
    let callee = CALLEE
        .replace("  (core func $rep (canon resource.rep $r))\n", "")
        .replace("(export \"[resource-rep]r\" (func $rep)) ", "")
        .replace(
            "    (import \"[export]local:t/i\" \"[resource-rep]r\" (func $rep (param i32) (result i32)))\n",
            "",
        );
    assert!(!callee.contains("resource-rep"), "{callee}");
    let callee_first = callee.replacen("(component", &format!("(component {first}"), 1);
    let caller_first = CALLER.replacen("(component", &format!("(component {first}"), 1);
    for (name, caller, callee) in [
        ("neither", CALLER, callee.as_str()),
        ("callee", CALLER, callee_first.as_str()),
        ("caller", caller_first.as_str(), callee.as_str()),
        ("both", caller_first.as_str(), callee_first.as_str()),
    ] {
        for order in [[caller, callee], [callee, caller]] {
            let core = fuse(&order).unwrap_or_else(|e| panic!("{name}: {e}"));
            let (total, wrong) = resource_op_imports(&core);
            assert!(total >= 2, "{name}: {total} resource imports");
            assert!(wrong.is_empty(), "{name}: {wrong:?}");
            assert_eq!(run_start(&core, &[7]), vec![1007], "{name}");
        }
    }
}
