//! #749 (zwinger-core): a single synchronous component with one memory, no
//! imports and no async fuses into a plain core module of the shape synth
//! compiles: a core module (not a component), exactly one defined memory, no
//! imports, the export under its own name with its core signature, and the
//! same result as the component.
//!
//! meld CI has no synth. The synth half was measured by hand (meld 0.74.0 +
//! synth 0.90.0: `synth compile fused.wasm --cortex-m` exits 0, 815-byte
//! ELF); this test pins the meld half.

use std::path::Path;

use meld_core::{Fuser, FuserConfig, MemoryStrategy};

fn fixture() -> Vec<u8> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/issue_749/pure_sync.wat");
    wat::parse_file(&p).unwrap_or_else(|e| panic!("fixture {}: {e}", p.display()))
}

fn fuse(strategy: MemoryStrategy) -> Vec<u8> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: strategy,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&fixture()).expect("component parses");
    fuser.fuse().expect("a pure sync component fuses")
}

#[derive(Debug, Default)]
struct Shape {
    is_component: bool,
    imports: Vec<String>,
    memories: u32,
    func_exports: Vec<String>,
}

fn shape(wasm: &[u8]) -> Shape {
    let mut s = Shape::default();
    for p in wasmparser::Parser::new(0).parse_all(wasm) {
        match p.expect("fused output parses") {
            wasmparser::Payload::Version { encoding, .. } => {
                s.is_component = encoding == wasmparser::Encoding::Component;
            }
            wasmparser::Payload::ImportSection(r) => {
                for i in r.into_imports() {
                    let i = i.expect("import");
                    s.imports.push(format!("{}::{}", i.module, i.name));
                }
            }
            wasmparser::Payload::MemorySection(r) => s.memories += r.count(),
            wasmparser::Payload::ExportSection(r) => {
                for e in r {
                    let e = e.expect("export");
                    if e.kind == wasmparser::ExternalKind::Func {
                        s.func_exports.push(e.name.to_string());
                    }
                }
            }
            _ => {}
        }
    }
    s
}

// rivet: verifies SR-159
// rivet: verifies SWV-169
#[test]
fn a_pure_sync_component_fuses_to_one_memory_no_imports_and_its_export() {
    for (label, strategy) in [
        ("multi", MemoryStrategy::MultiMemory),
        ("shared", MemoryStrategy::SharedMemory),
    ] {
        let fused = fuse(strategy);
        let s = shape(&fused);
        assert!(!s.is_component, "{label}: a core module, not a component");
        assert!(s.imports.is_empty(), "{label}: no imports: {:?}", s.imports);
        assert_eq!(s.memories, 1, "{label}: exactly one defined memory");
        assert_eq!(s.func_exports, ["add"], "{label}: the one function export");

        // The export keeps its core signature and computes what the component does.
        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &fused).expect("fused module compiles");
        let mut store = wasmtime::Store::new(&engine, ());
        let instance = wasmtime::Instance::new(&mut store, &module, &[])
            .expect("instantiates with no imports");
        let add = instance
            .get_typed_func::<(i32, i32), i32>(&mut store, "add")
            .expect("add: (i32, i32) -> i32");
        assert_eq!(add.call(&mut store, (2, 3)).unwrap(), 5, "{label}");
        assert_eq!(
            add.call(&mut store, (i32::MAX, 1)).unwrap(),
            i32::MIN,
            "{label}: i32.add wraps"
        );
    }
}
