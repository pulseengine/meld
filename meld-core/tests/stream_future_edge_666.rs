//! #666: a `stream`/`future` handle crossing a fused cross-component call
//! was passed raw. The Canonical ABI transfers the handle into the receiving
//! instance's table under a new index; fused, the receiver's built-in calls
//! named the sender's index, at exit 0. meld now refuses such an edge until
//! per-type copy adapters exist (ADR-10 step 6).
//!
//! * `stream_returned_by_sync_call`: a world-level `get: func() -> stream<u32>`.
//! * `future_param_via_interface`: an interface function taking `future<u32>`.
//! * `used_stream`, `used_twice_stream`, `used_record_with_stream`: the callee
//!   imports the interface that defines the type (a WIT `use`), directly,
//!   through a second interface, and as a record that contains the stream.
//!   meld did not follow these types, so it fused the calls.
//! * `used_scalar`: the control for those.
//! * `scalar_returned_by_sync_call`: the same shape returning `u32`, the
//!   control; it fuses and `run()` returns 42.

use std::path::Path;

use meld_core::{Fuser, FuserConfig, HandleTable, MemoryStrategy};

fn fixture(name: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/issue_666")
        .join(name);
    wat::parse_file(&path).unwrap_or_else(|e| panic!("tracked fixture {name}: {e}"))
}

fn fuse(bytes: &[u8]) -> meld_core::Result<Vec<u8>> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(bytes)?;
    fuser.fuse()
}

#[test]
fn stream_or_future_across_a_fused_edge_is_refused() {
    for name in [
        "stream_returned_by_sync_call.wat",
        "future_param_via_interface.wat",
        "used_stream.wat",
        "used_twice_stream.wat",
        "used_record_with_stream.wat",
    ] {
        let err = fuse(&fixture(name)).expect_err(name);
        assert!(err.to_string().contains("#666"), "{name}: {err}");
    }
}

#[test]
fn scalar_across_a_fused_edge_still_fuses() {
    for name in ["scalar_returned_by_sync_call.wat", "used_scalar.wat"] {
        run_gives_42(name);
    }
}

fn run_gives_42(name: &str) {
    let fused = fuse(&fixture(name)).expect("no handle crosses");
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, &fused).expect("compile");
    assert_eq!(module.imports().len(), 0, "the call must be wired");
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).expect("instantiate");
    let run = instance
        .get_typed_func::<(), i32>(&mut store, "run")
        .expect("run");
    assert_eq!(run.call(&mut store, ()).expect("runs"), 42);
}

fn fuse_single(bytes: &[u8], attestation: bool) -> meld_core::Result<Vec<u8>> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation,
        handle_table: HandleTable::Single,
        ..Default::default()
    });
    fuser.add_component(bytes)?;
    fuser.fuse()
}

/// The `pulseengine:async-edges` payload, if the module has one.
fn edge_section(core: &[u8]) -> Option<Vec<u8>> {
    wasmparser::Parser::new(0)
        .parse_all(core)
        .find_map(|p| match p.ok()? {
            wasmparser::Payload::CustomSection(c) if c.name() == "pulseengine:async-edges" => {
                Some(c.data().to_vec())
            }
            _ => None,
        })
}

/// #666 opt-in: with one handle table for the whole module, the handle
/// crosses the fused call unchanged, and the section carries flags bit 0 so
/// a runtime with per-instance tables refuses the module at load.
// rivet: verifies SWV-157
#[test]
fn with_a_single_handle_table_the_handle_crosses_and_the_flag_is_set() {
    for name in [
        "stream_returned_by_sync_call.wat",
        "future_param_via_interface.wat",
    ] {
        let fused = fuse_single(&fixture(name), false).unwrap_or_else(|e| panic!("{name}: {e}"));
        wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
            .validate_all(&fused)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let section = edge_section(&fused).unwrap_or_else(|| panic!("{name}: no section"));
        // version 2, flags 1 (single byte), then the v1 header.
        assert_eq!(&section[..2], &[2, 1], "{name}");
    }
}

/// kiln's ask on meld#548: the flag alone writes the section, with no edges,
/// so it is never missing because nothing else needed the section. The
/// default writes no section when there are no edges.
// rivet: verifies SWV-157
#[test]
fn the_flag_alone_writes_the_section_and_the_default_writes_none() {
    let scalar = fixture("scalar_returned_by_sync_call.wat");
    let single = fuse_single(&scalar, false).expect("fuses");
    assert_eq!(
        edge_section(&single),
        Some(vec![2, 1, 0, 8, 4, 16, 0, 0]),
        "version, flags, max_edges, default bounds, edge_count, type_count"
    );
    let default = fuse(&scalar).expect("fuses");
    assert_eq!(edge_section(&default), None);
}

/// The mode changes which runtime may load the artifact, so it is attested
/// when it is not the default, and absent otherwise (default records stay
/// byte-identical).
// rivet: verifies SWV-157
#[test]
fn the_single_handle_table_is_attested_only_when_set() {
    let has = |bytes: &[u8], needle: &[u8]| bytes.windows(needle.len()).any(|w| w == needle);
    let scalar = fixture("scalar_returned_by_sync_call.wat");
    let single = fuse_single(&scalar, true).expect("fuses");
    assert!(
        has(&single, br#""memory_strategy":"multi""#),
        "control: the record is present"
    );
    assert!(has(&single, br#""handle_table":"single""#));
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: true,
        ..Default::default()
    });
    fuser.add_component(&scalar).unwrap();
    let default = fuser.fuse().unwrap();
    assert!(has(&default, br#""memory_strategy":"multi""#));
    assert!(!has(&default, br#""handle_table""#));
}
