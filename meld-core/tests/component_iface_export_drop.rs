//! `--component` found an exported interface's functions only through fused
//! core exports named `{iface}#{func}`. An interface whose core function was
//! exported under any other name (here plainly `len`) was dropped from the
//! output: the source component exports `my:i/api`, the fused component
//! exported nothing, validated, and meld exited 0. It is now refused; the
//! wit-bindgen naming still fuses and runs.

use meld_core::{Fuser, FuserConfig, MemoryStrategy, OutputFormat};
use wasmtime::component::{Component, Linker};
use wasmtime::{Config, Engine, Store};

fn source(core_name: &str) -> String {
    format!(
        r#"
(component
  (core module $A
    (memory (export "mem") 1)
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32) i32.const 16)
    (func (export "{core_name}") (param i32 i32) (result i32) local.get 1))
  (core instance $a (instantiate $A))
  (alias core export $a "mem" (core memory $mem))
  (alias core export $a "cabi_realloc" (core func $realloc))
  (alias core export $a "{core_name}" (core func $len_core))
  (func $len (param "s" string) (result u32)
    (canon lift (core func $len_core) (memory $mem) (realloc $realloc)))
  (instance $i (export "len" (func $len)))
  (export "my:i/api" (instance $i)))
"#
    )
}

fn fuse(src: &str, memory_strategy: MemoryStrategy) -> meld_core::Result<Vec<u8>> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy,
        output_format: OutputFormat::Component,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&wat::parse_str(src).expect("source parses"))?;
    fuser.fuse()
}

fn call_len(bytes: &[u8], arg: &str) -> wasmtime::Result<u32> {
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config)?;
    let component = Component::new(&engine, bytes)?;
    let linker = Linker::<()>::new(&engine);
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component)?;
    let iface = instance
        .get_export_index(&mut store, None, "my:i/api")
        .ok_or_else(|| wasmtime::format_err!("no export my:i/api"))?;
    let func = instance
        .get_export_index(&mut store, Some(&iface), "len")
        .ok_or_else(|| wasmtime::format_err!("no export my:i/api.len"))?;
    let f = instance.get_typed_func::<(&str,), (u32,)>(&mut store, &func)?;
    Ok(f.call(&mut store, (arg,))?.0)
}

// rivet: verifies SWV-163
#[test]
fn interface_export_under_a_plain_core_name_is_refused_not_dropped() {
    let src = source("len");
    assert_eq!(
        call_len(&wat::parse_str(&src).unwrap(), "hello").expect("the unfused component runs"),
        5
    );
    for strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
        let err = fuse(&src, strategy)
            .err()
            .unwrap_or_else(|| panic!("{strategy:?}: fused at exit 0 without my:i/api"));
        let msg = err.to_string();
        assert!(
            msg.contains("my:i/api") && msg.contains("`len`"),
            "{strategy:?}: the error must name the interface and the function: {msg}"
        );
    }
}

// rivet: verifies SWV-163
#[test]
fn interface_export_under_the_wit_bindgen_name_still_fuses_and_runs() {
    let src = source("my:i/api#len");
    for strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
        let fused = fuse(&src, strategy)
            .unwrap_or_else(|e| panic!("{strategy:?}: meld refuses the fusion: {e}"));
        let got = call_len(&fused, "hello")
            .unwrap_or_else(|e| panic!("{strategy:?}: fused component fails: {e:#}"));
        assert_eq!(got, 5, "{strategy:?}");
    }
}

/// Two world functions lifting core functions exported as `run` by two
/// modules: no fused core export is named `ra` or `rb`, and the bare path
/// dropped both (the fused component validated with no exports at exit 0).
const BARE_RENAMED: &str = r#"
(component
  (core module $A
    (memory (export "mem") 1)
    (func (export "run") (result i32) i32.const 7))
  (core module $B
    (memory (export "mem") 1)
    (func (export "run") (result i32) i32.const 9))
  (core instance $a (instantiate $A))
  (core instance $b (instantiate $B))
  (alias core export $a "run" (core func $run_a))
  (alias core export $b "run" (core func $run_b))
  (func $ra (result u32) (canon lift (core func $run_a)))
  (func $rb (result u32) (canon lift (core func $run_b)))
  (export "ra" (func $ra))
  (export "rb" (func $rb)))
"#;

// rivet: verifies SWV-163
#[test]
fn bare_export_lifting_a_differently_named_core_export_is_refused_not_dropped() {
    for strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
        let err = fuse(BARE_RENAMED, strategy)
            .err()
            .unwrap_or_else(|| panic!("{strategy:?}: fused at exit 0 without ra and rb"));
        let msg = err.to_string();
        assert!(
            msg.contains("`ra`") || msg.contains("`rb`"),
            "{strategy:?}: the error must name the function: {msg}"
        );
    }
}
