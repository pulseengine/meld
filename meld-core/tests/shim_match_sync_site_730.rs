//! SR-148 (Mythos finding on #730): the shim-routed display-name match in
//! `refuse_async_lowered_edges` must not claim a SYNC lowering's call site.
//! A module that lowers the call itself is its caller, even when its core
//! import names equal another module's async lowering's display names; the
//! first cut took that site as the async edge and left the sync call as a
//! dangling host import, at exit 0.
use meld_core::{Fuser, FuserConfig, MemoryStrategy};

const CALLEE: &str = r#"
(component
  (core module $m
    (import "" "[task-return]add" (func $tr (param i32)))
    (func (export "[async-lift]local:t/i#add") (param i32 i32) (result i32)
      (call $tr (i32.add (local.get 0) (local.get 1)))
      i32.const 0)
    (func (export "[callback][async-lift]local:t/i#add")
      (param i32 i32 i32) (result i32) i32.const 0))
  (core func $tr (canon task.return (result u32)))
  (core instance $trs (export "[task-return]add" (func $tr)))
  (core instance $ci (instantiate $m (with "" (instance $trs))))
  (type $ft (func async (param "a" u32) (param "b" u32) (result u32)))
  (func $f (type $ft)
    (canon lift (core func $ci "[async-lift]local:t/i#add") async
      (callback (core func $ci "[callback][async-lift]local:t/i#add"))))
  (instance $inst (export "add" (func $f)))
  (export "local:t/i" (instance $inst)))
"#;

/// Caller with three core modules: `$m0` lowers `add` SYNC (core-named
/// `sync_name`), `$m1` lowers it ASYNC (`[async-lower]add`), `$mp` imports
/// `waitable-set.poll` so the sync-to-async trampoline can be built.
fn caller(sync_name: &str) -> String {
    format!(
        r#"
(component
  (import "local:t/i" (instance $i
    (export "add" (func async (param "a" u32) (param "b" u32) (result u32)))))
  (alias export $i "add" (func $f))
  (core module $mm (memory (export "mem") 1))
  (core instance $mi (instantiate $mm))
  (alias core export $mi "mem" (core memory $mem))
  (core func $lfa (canon lower (func $f) async (memory $mem)))
  (core func $lfs (canon lower (func $f)))
  (core func $poll (canon waitable-set.poll (memory $mem)))
  (core module $m0
    (import "local:t/i" "{sync_name}" (func $add (param i32 i32) (result i32)))
    (func (export "run-sync") (result i32) (call $add (i32.const 2) (i32.const 3))))
  (core module $m1
    (import "local:t/i" "[async-lower]add" (func (param i32 i32 i32) (result i32)))
    (import "env" "mem" (memory 1))
    (func (export "run")))
  (core module $mp
    (import "$root" "[waitable-set-poll]" (func (param i32 i32) (result i32))))
  (core instance $imps (export "{sync_name}" (func $lfs)))
  (core instance $impa (export "[async-lower]add" (func $lfa)))
  (core instance $env (export "mem" (memory $mem)))
  (core instance $c0 (instantiate $m0 (with "local:t/i" (instance $imps))))
  (core instance $c1 (instantiate $m1
    (with "local:t/i" (instance $impa))
    (with "env" (instance $env))))
  (core instance $cp (instantiate $mp
    (with "$root" (instance (export "[waitable-set-poll]" (func $poll)))))))
"#
    )
}

fn fuse(components: &[&str]) -> Result<Vec<u8>, String> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        attestation: false,
        ..Default::default()
    });
    for wat in components {
        let bytes = wat::parse_str(wat).expect("fixture parses");
        wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
            .validate_all(&bytes)
            .expect("fixture is a valid component");
        fuser.add_component(&bytes).map_err(|e| e.to_string())?;
    }
    fuser.fuse().map_err(|e| e.to_string())
}

fn imports(core: &[u8]) -> Vec<(String, String)> {
    let mut v = Vec::new();
    for p in wasmparser::Parser::new(0).parse_all(core) {
        if let Ok(wasmparser::Payload::ImportSection(s)) = p {
            for i in s.into_imports() {
                let i = i.unwrap();
                v.push((i.module.to_string(), i.name.to_string()));
            }
        }
    }
    v
}

fn graph(components: &[&str]) -> meld_core::resolver::DependencyGraph {
    let parsed: Vec<_> = components
        .iter()
        .map(|w| {
            meld_core::parser::ComponentParser::new()
                .parse(&wat::parse_str(w).unwrap())
                .unwrap()
        })
        .collect();
    meld_core::resolver::Resolver::new()
        .resolve(&parsed)
        .expect("resolves")
}

fn dump(g: &meld_core::resolver::DependencyGraph) {
    for s in &g.adapter_sites {
        eprintln!(
            "  site  c{}/m{} {}::{} -> c{} {}",
            s.from_component,
            s.from_module,
            s.import_module,
            s.import_name,
            s.to_component,
            s.export_name
        );
    }
    for e in &g.async_edges {
        eprintln!(
            "  edge  c{}/m{} {}::{} lower={}",
            e.site.from_component,
            e.site.from_module,
            e.site.import_module,
            e.site.import_name,
            e.lower_core_func
        );
    }
}

/// Control: the sync core import named `add`. The sync site (module 1 = $m0)
/// stays an adapter site and the async edge sits on module 2 ($m1).
// rivet: verifies SWV-158
#[test]
fn control_sync_site_named_add() {
    let caller = caller("add");
    let g = graph(&[&caller, CALLEE]);
    dump(&g);
    assert!(
        g.adapter_sites
            .iter()
            .any(|s| s.from_component == 0 && s.from_module == 1)
    );
    assert!(g.async_edges.iter().all(|e| e.site.from_module == 2));
    let core = fuse(&[&caller, CALLEE]).expect("control fuses");
    eprintln!("  imports {:?}", imports(&core));
}

/// The same component with the SYNC lowering's core import named
/// `[async-lower]add` (core names are arbitrary). Only the core import name
/// changed, so the graph and output must not change.
// rivet: verifies SWV-158
#[test]
fn sync_site_is_not_claimed_by_a_sibling_async_lowering() {
    let caller = caller("[async-lower]add");
    let g = graph(&[&caller, CALLEE]);
    dump(&g);
    assert!(
        g.adapter_sites
            .iter()
            .any(|s| s.from_component == 0 && s.from_module == 1),
        "the SYNC call site of module 1 was taken out of adapter_sites"
    );
    assert!(
        g.async_edges.iter().all(|e| e.site.from_module == 2),
        "an async edge was recorded on the SYNC call site of module 1"
    );
}

// rivet: verifies SWV-158
#[test]
fn fused_output_does_not_leave_the_sync_call_dangling() {
    // A loud refusal is acceptable; fusing at exit 0 with the sync call
    // turned into a host import is not.
    let core = match fuse(&[&caller("[async-lower]add"), CALLEE]) {
        Ok(core) => core,
        Err(e) => {
            eprintln!("  refused: {e}");
            return;
        }
    };
    let imps = imports(&core);
    let valid = wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::all())
        .validate_all(&core);
    eprintln!("  fused module validates: {:?}", valid.map(|_| ()));
    eprintln!("  imports {imps:?}");
    assert!(
        !imps.contains(&("local:t/i".to_string(), "add".to_string())),
        "the sync call to `add` is a dangling host import: {imps:?}"
    );
}
