//! meld#729: the gust:hal 0.1.1 residual-import contract, on a component built
//! the way gale builds one (see `tests/fixtures/issue_729/README.md`).
//!
//! Under `--memory shared` the fused module imports exactly the four world
//! functions and nothing else, `write-bytes` lowers to `(i32, i32) -> i32`
//! with the pointer being the guest's own address in the one fused memory,
//! and the wit-component shim for `write-bytes` is gone: `run` calls the
//! import directly and the shim's `"0"` keep-alive export is dropped.
//! Multi-memory output keeps the shim, which makes it a differential: both
//! must hand the host the same bytes and return the same value.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::{Arc, Mutex};

use meld_core::{Fuser, FuserConfig, MemoryStrategy};

fn fuse(strategy: MemoryStrategy) -> Vec<u8> {
    let p =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/issue_729/gust_hal_011.wasm");
    let bytes = std::fs::read(&p).unwrap_or_else(|e| panic!("fixture {}: {e}", p.display()));
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: strategy,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&bytes).expect("component parses");
    fuser.fuse().expect("fuses")
}

struct Shape {
    func_imports: BTreeSet<(String, String)>,
    other_imports: usize,
    exports: BTreeSet<String>,
    run_call_indirects: usize,
}

fn shape(wasm: &[u8]) -> Shape {
    let mut s = Shape {
        func_imports: BTreeSet::new(),
        other_imports: 0,
        exports: BTreeSet::new(),
        run_call_indirects: 0,
    };
    let mut n_func_imports = 0u32;
    let mut run_idx = None;
    let mut bodies = Vec::new();
    for p in wasmparser::Parser::new(0).parse_all(wasm) {
        match p.expect("parses") {
            wasmparser::Payload::ImportSection(r) => {
                for i in r.into_imports() {
                    let i = i.unwrap();
                    if matches!(i.ty, wasmparser::TypeRef::Func(_)) {
                        n_func_imports += 1;
                        s.func_imports
                            .insert((i.module.to_string(), i.name.to_string()));
                    } else {
                        s.other_imports += 1;
                    }
                }
            }
            wasmparser::Payload::ExportSection(r) => {
                for e in r {
                    let e = e.unwrap();
                    if e.name == "run" {
                        run_idx = Some(e.index);
                    }
                    s.exports.insert(e.name.to_string());
                }
            }
            wasmparser::Payload::CodeSectionEntry(b) => bodies.push(b),
            _ => {}
        }
    }
    let run = run_idx.expect("run export") - n_func_imports;
    for op in bodies[run as usize].get_operators_reader().unwrap() {
        if matches!(op.unwrap(), wasmparser::Operator::CallIndirect { .. }) {
            s.run_call_indirects += 1;
        }
    }
    s
}

/// Run `run` with host functions behind the four imports. Returns its result
/// and every byte string `write-bytes` received.
fn run(wasm: &[u8]) -> (u32, Vec<Vec<u8>>) {
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, wasm).expect("compiles");
    let written: Arc<Mutex<Vec<Vec<u8>>>> = Arc::default();
    let mut store = wasmtime::Store::new(&engine, ());
    let mut linker = wasmtime::Linker::new(&engine);
    linker
        .func_wrap("gust:hal/clock@0.1.1", "now-ticks", || 7000i64)
        .unwrap()
        .func_wrap("gust:hal/clock@0.1.1", "ticks-per-second", || 1000i64)
        .unwrap()
        .func_wrap("gust:os/taskdisp@0.1.0", "poll-task", || {})
        .unwrap();
    let w = written.clone();
    linker
        .func_wrap(
            "gust:hal/log@0.1.1",
            "write-bytes",
            move |mut caller: wasmtime::Caller<'_, ()>, ptr: i32, len: i32| -> i32 {
                let mem = caller
                    .get_export("memory")
                    .and_then(|e| e.into_memory())
                    .expect("memory export");
                let data = mem.data(&caller);
                let (p, l) = (ptr as usize, len as usize);
                w.lock().unwrap().push(data[p..p + l].to_vec());
                len
            },
        )
        .unwrap();
    let instance = linker
        .instantiate(&mut store, &module)
        .expect("instantiates");
    let f = instance
        .get_typed_func::<(), i32>(&mut store, "run")
        .expect("run: () -> i32");
    let r = f.call(&mut store, ()).expect("runs") as u32;
    let out = written.lock().unwrap().clone();
    (r, out)
}

// rivet: verifies SR-160
// rivet: verifies SWV-170
#[test]
fn the_residual_imports_are_exactly_the_world_and_write_bytes_is_called_directly() {
    let shared = fuse(MemoryStrategy::SharedMemory);
    let s = shape(&shared);
    let want: BTreeSet<(String, String)> = [
        ("gust:hal/clock@0.1.1", "now-ticks"),
        ("gust:hal/clock@0.1.1", "ticks-per-second"),
        ("gust:hal/log@0.1.1", "write-bytes"),
        ("gust:os/taskdisp@0.1.0", "poll-task"),
    ]
    .into_iter()
    .map(|(m, n)| (m.to_string(), n.to_string()))
    .collect();
    assert_eq!(s.func_imports, want, "exactly the four world functions");
    assert_eq!(s.other_imports, 0, "no memory, table or global import");
    assert!(
        !s.exports.contains("0"),
        "the shim's keep-alive export is dropped: {:?}",
        s.exports
    );
    assert_eq!(s.run_call_indirects, 0, "run calls write-bytes directly");

    let (r, written) = run(&shared);
    assert_eq!(r, 15);
    assert_eq!(written, [b"hello from gust".to_vec()]);

    // Differential: multi-memory keeps the shim and must behave the same.
    let multi = fuse(MemoryStrategy::MultiMemory);
    assert_eq!(run(&multi), (r, written));
}
