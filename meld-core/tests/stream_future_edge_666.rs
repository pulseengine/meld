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

// rivet: verifies SWV-160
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

// rivet: verifies SWV-160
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

/// A callee that exports `get`, with core type `() -> i32`. `TYPES` must
/// define `$f`, the type of `get`.
const CALLEE: &str = r#"
  (component $A
    TYPES
    (core module $m (func (export "get") (result i32) (i32.const 42)))
    (core instance $i (instantiate $m))
    (func $get (type $f) (canon lift (core func $i "get")))
    (export "get" (func $get)))"#;

/// A caller of `get`, whose type is `(func (result RESULT))`. It also defines
/// `TYPES`.
const CALLER: &str = r#"
  (component $B
    TYPES
    (import "get" (func $get (result RESULT)))
    (core func $lowered (canon lower (func $get)))
    (core module $m
      (import "a" "get" (func $get (result i32)))
      (func (export "run") (result i32) (call $get)))
    (core instance $a (export "get" (func $lowered)))
    (core instance $i (instantiate $m (with "a" (instance $a))))
    (func (export "run") (result u32) (canon lift (core func $i "run"))))"#;

fn fuse_all(inputs: &[Vec<u8>]) -> meld_core::Result<Vec<u8>> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    for input in inputs {
        fuser.add_component(input)?;
    }
    fuser.fuse()
}

/// When meld cannot resolve a type, it must not read that as "no stream": the
/// call would be fused.
// rivet: verifies SWV-160
#[test]
fn a_type_meld_cannot_resolve_is_refused_when_a_component_has_streams() {
    let from_nested_component = r#"
        (component $n (type $s (stream u32)) (export "t" (type $s)))
        (instance $ni (instantiate $n))
        (alias export $ni "t" (type $t))
        (type $f (func (result $t)))"#;
    let from_nested_instance = r#"
        (type $it (instance
          (type $s (stream u32))
          (type $inner (instance (export "t" (type (eq $s)))))
          (export "inner" (instance (type $inner)))))
        (import "imp" (instance $imp (type $it)))
        (alias export $imp "inner" (instance $in))
        (alias export $in "t" (type $t))
        (type $f (func (result $t)))"#;
    let aliased_function_type = r#"
        (type $it (instance
          (type $s (stream u32))
          (type $fo (func (result $s)))
          (export "ft" (type (eq $fo)))))
        (import "imp" (instance $imp (type $it)))
        (alias export $imp "ft" (type $f))"#;
    let caller = CALLER
        .replace("TYPES", "(type $s (stream u32))")
        .replace("RESULT", "$s");
    for (name, types) in [
        ("nested component", from_nested_component),
        ("nested instance", from_nested_instance),
        ("aliased function type", aliased_function_type),
    ] {
        let inputs = [&caller, &CALLEE.replace("TYPES", types)]
            .map(|wat| wat::parse_str(wat).unwrap_or_else(|e| panic!("{name}: {e}")));
        let err = fuse_all(&inputs).expect_err(name);
        assert!(err.to_string().contains("cannot resolve"), "{name}: {err}");
    }
}

/// A component whose only stream type is `TYPE`, reached by both
/// sub-components through an outer alias. Flattening drops this component.
fn through_outer_alias(ty: &str) -> Vec<u8> {
    let alias = "(alias outer 1 $t (type $s))";
    let callee = CALLEE.replace("TYPES", &format!("{alias} (type $f (func (result $s)))"));
    let caller = CALLER.replace("TYPES", alias).replace("RESULT", "$s");
    let wat = format!(
        r#"(component
          (type $t {ty})
          {callee}
          {caller}
          (instance $a (instantiate $A))
          (instance $b (instantiate $B (with "get" (func $a "get"))))
          (export "run" (func $b "run")))"#
    );
    wat::parse_str(wat).expect("fixture parses")
}

/// An outer alias has no entry in meld's type numbering, so every type after
/// it is the wrong one. Without a stream or future, such input is not refused.
// rivet: verifies SWV-160
#[test]
fn an_outer_type_alias_is_refused_when_a_component_has_streams() {
    let err = fuse_all(&[through_outer_alias("(stream u32)")]).expect_err("may be a stream");
    assert!(err.to_string().contains("outer type alias"), "{err}");
    fuse_all(&[through_outer_alias("u32")]).expect("no component has a stream or future");
}

/// No component defines a stream at its top level or uses a stream built-in:
/// the only stream type is inside a nested instance type. The
/// control has a `u32` there, so the refusal is about the stream, not the
/// nesting.
// rivet: verifies SWV-160
#[test]
fn a_stream_type_only_in_a_nested_instance_type_counts() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/issue_666/nested_instance_type_stream.wat");
    let wat = std::fs::read_to_string(path).expect("tracked fixture");
    let err = fuse_all(&[wat::parse_str(&wat).expect("parses")]).expect_err("a stream crosses");
    assert!(err.to_string().contains("cannot resolve"), "{err}");

    let control = wat.replace("(type $s (stream u32))", "(type $s u32)");
    assert_ne!(control, wat);
    fuse_all(&[wat::parse_str(&control).expect("parses")]).expect("no stream");
}

/// Exporting an instance takes an instance index that has no entry in
/// `component_instance_defs`, so the type must be looked up through
/// `component_instance_def`. Both instances here export a type named `s`: a
/// stream from `g` and a record from `h`. Read without the translation, `g`
/// is `h`, and `h` does not exist.
// rivet: verifies SWV-160
#[test]
fn a_type_is_looked_up_in_the_right_instance_after_an_instance_export() {
    let types = |from: &str| {
        format!(
            r#"
            (type $Z (instance))
            (type $G (instance (type $s (stream u8)) (export "s" (type (eq $s)))))
            (type $H (instance
              (type $r (record (field "x" u32))) (export "s" (type (eq $r)))))
            (import "z" (instance $z (type $Z)))
            (export "e" (instance $z))
            (import "g" (instance $g (type $G)))
            (import "h" (instance $h (type $H)))
            (alias export ${from} "s" (type $t))
            (type $f (func (result $t)))"#
        )
    };
    let caller = |ty: &str| {
        let wat = CALLER
            .replace(
                "TYPES",
                &format!("(type $s0 {ty}) (import \"s\" (type $s (eq $s0)))"),
            )
            .replace("RESULT", "$s");
        wat::parse_str(wat).expect("caller parses")
    };
    let callee =
        |from| wat::parse_str(CALLEE.replace("TYPES", &types(from))).expect("callee parses");

    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    for input in [caller("(stream u8)"), callee("g")] {
        fuser.add_component(&input).expect("meld parses it");
    }
    let err = fuser.fuse().expect_err("g's type is a stream");
    assert!(err.to_string().contains("signature carries a"), "{err}");

    fuse_all(&[caller(r#"(record (field "x" u32))"#), callee("h")]).expect("h's type is a record");
}

/// Each `export` of a type makes an alias of the one before. meld followed
/// them by recursion and overflowed the stack.
// rivet: verifies SWV-160
#[test]
fn a_long_chain_of_type_aliases_is_followed() {
    let mut types = "(type $t0 (stream u32))".to_string();
    for i in 1..=60_000 {
        types += &format!(r#"(export $t{i} "t{i}" (type $t{}))"#, i - 1);
    }
    types += "(type $f (func (result $t60000)))";
    let caller = CALLER
        .replace("TYPES", "(type $s (stream u32))")
        .replace("RESULT", "$s");
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    for wat in [&caller, &CALLEE.replace("TYPES", &types)] {
        fuser
            .add_component(&wat::parse_str(wat).expect("fixture parses"))
            .expect("meld parses it");
    }
    let err = fuser.fuse().expect_err("a stream crosses");
    assert!(err.to_string().contains("signature carries a"), "{err}");
}
