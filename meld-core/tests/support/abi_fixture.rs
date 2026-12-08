//! Run one `tests/fixtures/abi_diff/<name>.wat` fixture three ways: unfused on
//! wasmtime's component runtime (the reference), and fused under each memory
//! strategy. Shared by the per-issue tests that assert a fixed answer, where
//! `abi_differential.rs` only pins the class of the outcome.
#![allow(dead_code)]

use std::path::Path;

use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use wasmtime::{Config, Engine, Instance, Module, Store};

#[derive(Debug, Clone, PartialEq)]
pub enum Run {
    Ok(u32),
    Trap,
    /// meld refused to fuse; the message.
    Refused(String),
    /// The fused bytes did not load, instantiate or export `run`.
    Invalid(String),
}

pub fn fixture(name: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/abi_diff")
        .join(format!("{name}.wat"));
    wat::parse_file(&path).unwrap_or_else(|e| panic!("{name}: {e}"))
}

pub fn unfused(bytes: &[u8]) -> Run {
    let mut c = Config::new();
    c.wasm_component_model(true);
    c.wasm_multi_memory(true);
    let engine = Engine::new(&c).unwrap();
    let comp = wasmtime::component::Component::new(&engine, bytes).expect("reference component");
    let mut store = Store::new(&engine, ());
    let linker = wasmtime::component::Linker::<()>::new(&engine);
    let inst = linker
        .instantiate(&mut store, &comp)
        .expect("reference instantiates");
    let f = inst
        .get_typed_func::<(), (u32,)>(&mut store, "run")
        .expect("run: func() -> u32");
    match f.call(&mut store, ()) {
        Ok((v,)) => Run::Ok(v),
        Err(_) => Run::Trap,
    }
}

pub fn fused(bytes: &[u8], strategy: MemoryStrategy) -> Run {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: strategy,
        attestation: false,
        ..Default::default()
    });
    if let Err(e) = fuser.add_component(bytes) {
        return Run::Refused(e.to_string());
    }
    let out = match fuser.fuse() {
        Ok(o) => o,
        Err(e) => return Run::Refused(e.to_string()),
    };
    let mut c = Config::new();
    c.wasm_multi_memory(true);
    let engine = Engine::new(&c).unwrap();
    let module = match Module::new(&engine, &out) {
        Ok(m) => m,
        Err(e) => return Run::Invalid(format!("load: {e}")),
    };
    let mut store = Store::new(&engine, ());
    let inst = match Instance::new(&mut store, &module, &[]) {
        Ok(i) => i,
        Err(e) => return Run::Invalid(format!("instantiate: {e}")),
    };
    let Ok(f) = inst.get_typed_func::<(), u32>(&mut store, "run") else {
        return Run::Invalid("no run export".into());
    };
    match f.call(&mut store, ()) {
        Ok(v) => Run::Ok(v),
        Err(_) => Run::Trap,
    }
}

/// `(unfused, fused multi, fused shared)`.
pub fn three_ways(name: &str) -> (Run, Run, Run) {
    let bytes = fixture(name);
    (
        unfused(&bytes),
        fused(&bytes, MemoryStrategy::MultiMemory),
        fused(&bytes, MemoryStrategy::SharedMemory),
    )
}

/// The fixture gives `want` unfused and under both memory strategies.
pub fn assert_all(name: &str, want: u32) {
    let (reference, multi, shared) = three_ways(name);
    assert_eq!(reference, Run::Ok(want), "{name}: unfused reference");
    assert_eq!(multi, Run::Ok(want), "{name}: fused, --memory multi");
    assert_eq!(shared, Run::Ok(want), "{name}: fused, --memory shared");
}
