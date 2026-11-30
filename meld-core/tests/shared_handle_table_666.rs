//! #666: `--shared-handle-table` lets a stream or future that is itself a
//! parameter or result cross a fused call unchanged, for a runtime that keeps
//! one handle table for all fused components. Without it, the call is refused
//! (`stream_future_edge_666.rs`).
//!
//! The host below has one table for resources and streams. A built-in fails
//! if its handle is unknown, dropped or of another kind. It answers an async
//! call like a runtime whose callee returns at once. No stream data is moved.

use std::path::Path;
use std::sync::{Arc, Mutex};

use meld_core::resolver::SharedHandle;
use meld_core::{Fuser, FuserConfig, FusionStats, MemoryStrategy};
use wasmtime::{Config, Engine, Extern, Linker, Module, Store, Val};

fn fixture(name: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/issue_666")
        .join(name);
    wat::parse_file(&path).unwrap_or_else(|e| panic!("tracked fixture {name}: {e}"))
}

fn fuse_with(config: FuserConfig, inputs: &[&str]) -> Result<(Vec<u8>, FusionStats), String> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        reproducible: true,
        ..config
    });
    for input in inputs {
        fuser
            .add_component(&fixture(input))
            .map_err(|e| e.to_string())?;
    }
    fuser.fuse_with_stats().map_err(|e| e.to_string())
}

fn fuse_shared(inputs: &[&str]) -> Result<(Vec<u8>, FusionStats), String> {
    let config = FuserConfig {
        shared_handle_table: true,
        ..Default::default()
    };
    fuse_with(config, inputs)
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Entry {
    Resource(i32),
    Readable,
    Writable,
    Dropped,
}

#[derive(Default)]
struct Host {
    /// Handle `i + 1` is entry `i`.
    table: Vec<Entry>,
    returned: Option<i32>,
}

impl Host {
    fn add(&mut self, entry: Entry) -> i32 {
        self.table.push(entry);
        self.table.len() as i32
    }

    fn entry(&mut self, handle: i32) -> Result<&mut Entry, wasmtime::Error> {
        (handle as usize)
            .checked_sub(1)
            .and_then(|i| self.table.get_mut(i))
            .ok_or_else(|| wasmtime::Error::msg(format!("no handle {handle}")))
    }

    fn drop_end(&mut self, handle: i32, kind: Entry) -> Result<(), wasmtime::Error> {
        let entry = self.entry(handle)?;
        if *entry != kind {
            return Err(wasmtime::Error::msg(format!(
                "handle {handle} is {entry:?}, not {kind:?}"
            )));
        }
        *entry = Entry::Dropped;
        Ok(())
    }
}

/// Run `run()` and return its result and the handle table.
fn run(core: &[u8]) -> (i32, Vec<Entry>) {
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config).expect("engine");
    let module = Module::new(&engine, core).expect("compile");
    let host: Arc<Mutex<Host>> = Arc::default();
    let mut linker: Linker<()> = Linker::new(&engine);
    for import in module.imports() {
        let wasmtime::ExternType::Func(ty) = import.ty() else {
            panic!("unexpected import {}::{}", import.module(), import.name());
        };
        let name = import.name().to_string();
        let host = host.clone();
        let call =
            move |mut caller: wasmtime::Caller<'_, ()>, args: &[Val], results: &mut [Val]| {
                let arg = |i: usize| args[i].unwrap_i32();
                if name.contains("[async-lower]") {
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
                    return Ok(());
                }
                let mut host = host.lock().unwrap();
                if name.starts_with("[task-return]") {
                    host.returned = Some(arg(0));
                } else if name == "[resource-new]r" {
                    results[0] = Val::I32(host.add(Entry::Resource(arg(0))));
                } else if name == "[resource-rep]r" {
                    let Entry::Resource(rep) = *host.entry(arg(0))? else {
                        return Err(wasmtime::Error::msg("resource.rep of another kind"));
                    };
                    results[0] = Val::I32(rep);
                } else if name == "[resource-drop]r" {
                    let entry = host.entry(arg(0))?;
                    if !matches!(entry, Entry::Resource(_)) {
                        return Err(wasmtime::Error::msg("resource.drop of another kind"));
                    }
                    *entry = Entry::Dropped;
                } else if name.contains("stream-new") || name == "snew" {
                    let readable = host.add(Entry::Readable);
                    let writable = host.add(Entry::Writable);
                    results[0] = Val::I64(i64::from(readable) | i64::from(writable) << 32);
                } else if name.contains("stream-drop-readable") || name == "sdropr" {
                    host.drop_end(arg(0), Entry::Readable)?;
                } else if name.contains("stream-drop-writable") || name == "sdropw" {
                    host.drop_end(arg(0), Entry::Writable)?;
                } else {
                    return Err(wasmtime::Error::msg(format!("unexpected call: {name}")));
                }
                Ok(())
            };
        linker
            .func_new(import.module(), import.name(), ty, call)
            .expect("define import");
    }
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &module).expect("link");
    let result = instance
        .get_typed_func::<(), i32>(&mut store, "run")
        .expect("run")
        .call(&mut store, ())
        .expect("runs");
    let table = host.lock().unwrap().table.clone();
    (result, table)
}

const METHOD: &[&str] = &[
    "async_method_stream_caller.wat",
    "async_method_stream_callee.wat",
];

/// The resource is handle 1 and the stream's ends are 2 and 3. The caller
/// receives 2 and drops it. `get` traps unless it gets `self` as 1007.
#[test]
fn an_async_method_returns_a_stream_through_one_table() {
    let (core, stats) = fuse_shared(METHOD).expect("fuses");
    assert_eq!(
        stats.shared_handles,
        vec![SharedHandle {
            caller: 0,
            callee: 1,
            import_module: "test:x/api".into(),
            import_field: "[async-lower][method]r.get".into(),
            export: "[async-lift]test:x/api#[method]r.get".into(),
            param: None,
            ty: "stream<Primitive(U32)>".into(),
            async_edge: Some(0),
        }]
    );
    let (result, table) = run(&core);
    assert_eq!(result, 2002, "status RETURNED (2), stream handle 2");
    assert_eq!(table, vec![Entry::Dropped; 3]);
}

/// The callee makes a first stream (handles 1 and 2) that it keeps, so a
/// handle that is not passed unchanged is unlikely to be 3 by chance.
#[test]
fn a_sync_call_returns_a_stream_through_one_table() {
    for name in [
        "stream_returned_by_sync_call.wat",
        "used_stream.wat",
        "used_twice_stream.wat",
    ] {
        let (core, stats) = fuse_shared(&[name]).expect(name);
        assert_eq!(stats.shared_handles.len(), 1, "{name}");
        assert_eq!(stats.shared_handles[0].async_edge, None, "{name}");
        let (result, table) = run(&core);
        assert_eq!(result, 3, "{name}");
        let kept = [Entry::Readable, Entry::Writable];
        assert_eq!(table[..2], kept, "{name}");
        assert_eq!(table[2..], [Entry::Dropped; 2], "{name}");
    }
}

#[test]
fn a_future_parameter_is_listed_with_its_position() {
    let (_, stats) = fuse_shared(&["future_param_via_interface.wat"]).expect("fuses");
    let [handle] = &stats.shared_handles[..] else {
        panic!("one handle: {:?}", stats.shared_handles);
    };
    assert_eq!(handle.param, Some(0));
    assert_eq!(handle.ty, "future<Primitive(U32)>");
}

#[test]
fn without_the_flag_the_method_is_refused() {
    let err = fuse_with(FuserConfig::default(), METHOD).expect_err("refused");
    assert!(err.contains("--shared-handle-table"), "{err}");
}

#[test]
fn a_handle_inside_another_type_is_still_refused() {
    let err = fuse_shared(&["used_record_with_stream.wat"]).expect_err("refused");
    assert!(err.contains("inside another type"), "{err}");
}

/// `--domain` needs `--memory shared`, under which only one component may use
/// stream built-ins (#665): here that is the callee. Neither has a memory.
#[test]
fn a_handle_across_domains_is_still_refused() {
    const CALLEE: &str = r#"
    (component
      (type $s (stream u32))
      (core func $snew (canon stream.new $s))
      (core module $m
        (import "b" "snew" (func $snew (result i64)))
        (func (export "test:x/api#get") (result i32) (i32.wrap_i64 (call $snew))))
      (core instance $b (export "snew" (func $snew)))
      (core instance $i (instantiate $m (with "b" (instance $b))))
      (func $get (result $s) (canon lift (core func $i "test:x/api#get")))
      (instance $api (export "get" (func $get)))
      (export "test:x/api" (instance $api)))"#;
    const CALLER: &str = r#"
    (component
      (import "test:x/api" (instance $api
        (type $s (stream u32))
        (export "get" (func (result $s)))))
      (alias export $api "get" (func $get))
      (core func $get (canon lower (func $get)))
      (core module $m
        (import "test:x/api" "get" (func $get (result i32)))
        (func (export "run") (result i32) (call $get)))
      (core instance $a (export "get" (func $get)))
      (core instance $i (instantiate $m (with "test:x/api" (instance $a))))
      (func (export "run") (result u32) (canon lift (core func $i "run"))))"#;
    let fuse = |domains| {
        let mut fuser = Fuser::new(FuserConfig {
            memory_strategy: MemoryStrategy::SharedMemory,
            address_rebasing: true,
            attestation: false,
            shared_handle_table: true,
            domains,
            ..Default::default()
        });
        for wat in [CALLER, CALLEE] {
            let bytes = wat::parse_str(wat).expect("fixture parses");
            fuser.add_component(&bytes).map_err(|e| e.to_string())?;
        }
        fuser.fuse_with_stats().map_err(|e| e.to_string())
    };
    let (_, stats) = fuse(vec![]).expect("fuses in one domain");
    assert_eq!(stats.shared_handles.len(), 1);
    let err = fuse(vec![vec![0], vec![1]]).expect_err("refused across domains");
    assert!(err.contains("must not share a handle table"), "{err}");
}

#[test]
fn a_sync_call_to_an_async_function_is_still_refused() {
    let err = fuse_shared(&["sync_call_to_async_stream.wat"]).expect_err("refused");
    assert!(err.contains("sync call to an async function"), "{err}");
}

#[test]
fn the_flag_changes_nothing_when_no_handle_crosses() {
    let inputs = &["used_scalar.wat"];
    let (without, _) = fuse_with(FuserConfig::default(), inputs).expect("fuses");
    let (with, stats) = fuse_shared(inputs).expect("fuses");
    assert_eq!(stats.shared_handles, vec![]);
    assert!(without == with, "same bytes");
}

#[test]
fn the_attestation_records_the_flag_only_when_it_is_set() {
    for set in [true, false] {
        let mut fuser = Fuser::new(FuserConfig {
            memory_strategy: MemoryStrategy::MultiMemory,
            shared_handle_table: set,
            ..Default::default()
        });
        fuser.add_component(&fixture("used_scalar.wat")).unwrap();
        let core = fuser.fuse().expect("fuses");
        let recorded = String::from_utf8_lossy(&core).contains("\"shared_handle_table\":true");
        assert_eq!(recorded, set);
        assert!(set || !String::from_utf8_lossy(&core).contains("shared_handle_table"));
    }
}
