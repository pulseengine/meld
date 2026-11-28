//! #486 / SR-146: `--component` gives a bare export's lift the `memory`,
//! string encoding and `realloc` its source lift names.
//!
//! The bare-export path added `memory` only with a post-return and never
//! added `realloc`, so a world export taking a string was emitted as
//! `(canon lift (core func N))` with no options. The component was invalid
//! ("canonical option `memory` is required"); before output validation was on
//! by default, meld wrote it and exited 0.

use meld_core::{Fuser, FuserConfig, MemoryStrategy, OutputFormat};
use wasmtime::component::{Component, Linker};
use wasmtime::{Config, Engine, Store};

/// The #486 reproduction: a bare export `len: func(s: string) -> u32` whose
/// core function returns the string's byte length.
const SOURCE: &str = r#"
(component
  (core module $A
    (memory (export "mem") 1)
    (func (export "cabi_realloc") (param i32 i32 i32 i32) (result i32) i32.const 16)
    (func (export "len") (param i32 i32) (result i32) local.get 1))
  (core instance $a (instantiate $A))
  (alias core export $a "mem" (core memory $mem))
  (alias core export $a "cabi_realloc" (core func $realloc))
  (alias core export $a "len" (core func $len_core))
  (func $len (param "s" string) (result u32)
    (canon lift (core func $len_core) (memory $mem) (realloc $realloc)))
  (export "len" (func $len)))
"#;

fn call_len(bytes: &[u8], arg: &str) -> wasmtime::Result<u32> {
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config)?;
    let component = Component::new(&engine, bytes)?;
    let linker = Linker::<()>::new(&engine);
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component)?;
    let f = instance.get_typed_func::<(&str,), (u32,)>(&mut store, "len")?;
    Ok(f.call(&mut store, (arg,))?.0)
}

fn fuse(memory_strategy: MemoryStrategy) -> meld_core::Result<Vec<u8>> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy,
        output_format: OutputFormat::Component,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&wat::parse_str(SOURCE).expect("source parses"))?;
    fuser.fuse()
}

// rivet: verifies SWV-156
#[test]
fn bare_string_export_keeps_memory_and_realloc_in_component_output() {
    let source = wat::parse_str(SOURCE).unwrap();
    assert_eq!(
        call_len(&source, "hello").expect("the unfused component runs"),
        5
    );
    for strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
        let fused = fuse(strategy)
            .unwrap_or_else(|e| panic!("{strategy:?}: meld refuses or fails the fusion: {e}"));
        let got = call_len(&fused, "hello")
            .unwrap_or_else(|e| panic!("{strategy:?}: fused component fails: {e:#}"));
        assert_eq!(
            got, 5,
            "{strategy:?}: fused `len` must behave like the unfused one"
        );
    }
}
