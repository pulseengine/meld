//! SR-149 (#731): a component that imports a core module or a component is
//! refused. A fused core module cannot import either, and before the fix
//! fusion dropped the import and every export built on it at exit 0, with a
//! valid output. A function-shaped loading interface (`wasi:compile`) is the
//! control: it stays a named, unresolved import of the fused module.
use meld_core::{Fuser, FuserConfig, MemoryStrategy};

fn fuse(wat: &str) -> meld_core::Result<Vec<u8>> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&wat::parse_str(wat).expect("fixture parses"))?;
    fuser.fuse()
}

fn assert_refused(wat: &str, kind: &str) {
    let err = fuse(wat).expect_err("a module or component import must be refused");
    let msg = err.to_string();
    assert!(msg.contains("\"loader\""), "{msg}");
    assert!(msg.contains(kind), "{msg}");
    assert!(msg.contains("#731"), "{msg}");
}

// rivet: verifies SWV-159
#[test]
fn a_core_module_import_is_refused_not_dropped() {
    // On 5cdaabb this fused at exit 0 with `g` as the only export.
    assert_refused(
        r#"(component
             (import "loader" (core module $m (export "f" (func (result i32)))))
             (core module $own (func (export "g") (result i32) i32.const 7))
             (core instance $i (instantiate $m))
             (core instance $j (instantiate $own))
             (core func $f (alias core export $i "f"))
             (core func $g (alias core export $j "g"))
             (func (export "run") (result u32) (canon lift (core func $f)))
             (func (export "run2") (result u32) (canon lift (core func $g))))"#,
        "core module",
    );
}

// rivet: verifies SWV-159
#[test]
fn a_component_import_is_refused_not_dropped() {
    assert_refused(
        r#"(component
             (import "loader" (component $c (export "f" (func (result u32)))))
             (core module $own (func (export "g") (result i32) i32.const 7))
             (core instance $j (instantiate $own))
             (core func $g (alias core export $j "g"))
             (func (export "run2") (result u32) (canon lift (core func $g))))"#,
        "component",
    );
}

/// Control: a function-shaped loading interface is an ordinary import. It
/// stays in the fused module under its own name, and nothing satisfies it.
// rivet: verifies SWV-159
#[test]
fn a_function_shaped_loading_import_stays_visible() {
    let out = fuse(
        r#"(component
             (import "wasi:compile/loader" (instance $i
               (export "compile" (func (param "n" u32) (result u32)))))
             (alias export $i "compile" (func $c))
             (core func $cl (canon lower (func $c)))
             (core module $m
               (import "wasi:compile/loader" "compile" (func $c (param i32) (result i32)))
               (func (export "run") (result i32) (call $c (i32.const 1))))
             (core instance $ii (export "compile" (func $cl)))
             (core instance $mi (instantiate $m (with "wasi:compile/loader" (instance $ii))))
             (func (export "run") (result u32) (canon lift (core func $mi "run"))))"#,
    )
    .expect("a function import fuses");
    let imports: Vec<(String, String)> = wasmparser::Parser::new(0)
        .parse_all(&out)
        .filter_map(|p| match p.expect("fused output parses") {
            wasmparser::Payload::ImportSection(r) => Some(
                r.into_imports()
                    .map(|i| {
                        let i = i.expect("import");
                        (i.module.to_string(), i.name.to_string())
                    })
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
        .flatten()
        .collect();
    assert!(
        imports
            .iter()
            .any(|(m, n)| m == "wasi:compile/loader" && n == "compile"),
        "{imports:?}"
    );
}

/// Not instantiated, and no input exports a module under that name: it is
/// still refused, not dropped (the resolver half of the fix).
// rivet: verifies SWV-159
#[test]
fn an_unsatisfied_module_import_is_refused_even_when_not_instantiated() {
    assert_refused(
        r#"(component
             (import "loader" (core module (export "f" (func (result i32)))))
             (core module $own (func (export "g") (result i32) i32.const 7))
             (core instance $j (instantiate $own))
             (func (export "run2") (result u32) (canon lift (core func $j "g"))))"#,
        "core module",
    );
}

/// A function export with the same name does not satisfy a module import.
// rivet: verifies SWV-159
#[test]
fn a_function_export_does_not_satisfy_a_module_import() {
    let consumer = wat::parse_str(
        r#"(component
             (import "loader" (core module (export "f" (func (result i32)))))
             (core module (func (export "h") (result i32) i32.const 2)))"#,
    )
    .unwrap();
    let provider = wat::parse_str(
        r#"(component
             (core module $m (func (export "f") (result i32) i32.const 1))
             (core instance $i (instantiate $m))
             (func (export "loader") (result u32) (canon lift (core func $i "f"))))"#,
    )
    .unwrap();
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(&provider).unwrap();
    fuser.add_component(&consumer).unwrap();
    let msg = fuser.fuse().expect_err("kinds differ").to_string();
    assert!(msg.contains("\"loader\"") && msg.contains("#731"), "{msg}");
}

/// Satisfied by another input's module export, but instantiated: meld cannot
/// instantiate an imported module, and reads the index as a defined module
/// (the parser half of the fix).
// rivet: verifies SWV-159
#[test]
fn an_instantiated_module_import_is_refused_even_when_an_input_exports_it() {
    let provider = wat::parse_str(
        r#"(component
             (core module $m (func (export "f") (result i32) i32.const 1))
             (export "loader" (core module $m)))"#,
    )
    .unwrap();
    let consumer = wat::parse_str(
        r#"(component
             (import "loader" (core module $m (export "f" (func (result i32)))))
             (core module $own (func (export "g") (result i32) i32.const 7))
             (core instance $i (instantiate $m))
             (core instance $j (instantiate $own))
             (func (export "run") (result u32) (canon lift (core func $i "f")))
             (func (export "run2") (result u32) (canon lift (core func $j "g"))))"#,
    )
    .unwrap();
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    let msg = fuser
        .add_component(&provider)
        .and_then(|_| fuser.add_component(&consumer))
        .and_then(|_| fuser.fuse())
        .expect_err("an instantiated module import is refused")
        .to_string();
    assert!(
        msg.contains("\"loader\"") && msg.contains("instantiates") && msg.contains("#731"),
        "{msg}"
    );
}
