//! `--component`: every type in the replayed depth-0 prefix is counted before
//! the wrapper numbers its own types.
//!
//! The count skipped outer type aliases, and lost its place in the import
//! section after a `(sub resource)` import. The lift then named a type below
//! its own. In these sources that is a decoy with the same core signature, so
//! the output validated and `run: func() -> u32` became `func() -> s32`.

use meld_core::{Fuser, FuserConfig, MemoryStrategy, OutputFormat};
use wasmtime::component::{Component, Linker, ResourceType};
use wasmtime::{Config, Engine, Store};

struct HostResource;

/// `run: func() -> u32` returns `u32::MAX`. Four decoys end the prefix (before
/// `alias`, which names one of them), so a count up to four too low gives
/// `run` a decoy's type. With one decoy, a count two too low would reach
/// `$ft` and pass by luck.
fn source(imports: &str, alias: &str) -> Vec<u8> {
    wat::parse_str(format!(
        r#"(component
  {imports}
  (type $ft (func (result u32)))
  (type (func (result s32)))
  (type (func (result s32)))
  (type (func (result s32)))
  (type $decoy (func (result s32)))
  {alias}
  (core module $m
    (memory (export "memory") 1)
    (func (export "run") (result i32) i32.const -1))
  (core instance $i (instantiate $m))
  (func $run (type $ft) (canon lift (core func $i "run")))
  (export "run" (func $run)))"#
    ))
    .expect("source parses")
}

/// Calls `run` as `func() -> u32`, which fails if it has another type.
fn call_run(bytes: &[u8], resources: &[&str]) -> wasmtime::Result<u32> {
    let mut config = Config::new();
    config.wasm_multi_memory(true);
    let engine = Engine::new(&config)?;
    let component = Component::new(&engine, bytes)?;
    let mut linker = Linker::<()>::new(&engine);
    for name in resources {
        linker
            .root()
            .resource(name, ResourceType::host::<HostResource>(), |_, _| Ok(()))?;
    }
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component)?;
    let run = instance.get_typed_func::<(), (u32,)>(&mut store, "run")?;
    Ok(run.call(&mut store, ())?.0)
}

fn check(imports: &str, alias: &str, resources: &[&str]) {
    let source = source(imports, alias);
    assert_eq!(
        call_run(&source, resources).expect("the unfused component runs"),
        u32::MAX
    );
    for memory_strategy in [MemoryStrategy::MultiMemory, MemoryStrategy::SharedMemory] {
        let mut fuser = Fuser::new(FuserConfig {
            memory_strategy,
            output_format: OutputFormat::Component,
            attestation: false,
            ..Default::default()
        });
        fuser.add_component(&source).unwrap();
        let fused = fuser
            .fuse()
            .unwrap_or_else(|e| panic!("{memory_strategy:?}: meld fails the fusion: {e}"));
        let got = call_run(&fused, resources)
            .unwrap_or_else(|e| panic!("{memory_strategy:?}: fused `run` fails: {e:#}"));
        assert_eq!(got, u32::MAX, "{memory_strategy:?}");
    }
}

/// The control: no alias and no imports.
#[test]
fn an_export_keeps_its_type_without_aliases_or_type_imports() {
    check("", "", &[]);
}

#[test]
fn an_outer_type_alias_in_the_prefix_is_counted() {
    check("", "(alias outer 0 $decoy (type $x))", &[]);
}

#[test]
fn type_imports_after_a_resource_import_are_counted() {
    check(
        r#"(import "a" (type $a (sub resource)))
           (import "b" (type $b (sub resource)))"#,
        "",
        &["a", "b"],
    );
}

/// An `eq` import has an index to read past, and a resource import does not.
#[test]
fn mixed_type_imports_are_counted() {
    check(
        r#"(import "a" (type $a (sub resource)))
           (import "b" (type $b (eq $a)))
           (import "c" (type $c (sub resource)))"#,
        "",
        &["a", "c"],
    );
}
