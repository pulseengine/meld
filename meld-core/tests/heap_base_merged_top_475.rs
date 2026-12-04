//! #475 (owner decision 2026-12-04, `merged-top`): a fused module with one
//! shared memory exports `__heap_base` and `__data_end` as the end of the
//! memory's initial size. They named the first input's own markers
//! (1048592 here), which lie inside another component's region once the
//! inputs are rebased (the second component is placed at 1114112).

use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use wasmparser::{ConstExpr, Operator, Parser, Payload};

fn fixture(name: &str) -> Vec<u8> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/wit_bindgen/fixtures/domains_427")
        .join(format!("{name}.comp.wasm"));
    std::fs::read(&path).expect("tracked fixture")
}

fn fuse(config: FuserConfig) -> Vec<u8> {
    let mut fuser = Fuser::new(FuserConfig {
        attestation: false,
        ..config
    });
    fuser.add_component(&fixture("consumer")).unwrap();
    fuser.add_component(&fixture("provider")).unwrap();
    fuser.fuse().expect("fuses")
}

fn i32_of(expr: &ConstExpr) -> Option<i64> {
    match expr.get_operators_reader().read().ok()? {
        Operator::I32Const { value } => Some(i64::from(value as u32)),
        _ => None,
    }
}

/// (memory minimum in bytes, exported marker values by name, data segment
/// ends).
fn inspect(core: &[u8]) -> (u64, Vec<(String, i64)>, Vec<i64>) {
    let (mut min_bytes, mut globals, mut exports, mut data_ends) =
        (0u64, Vec::new(), Vec::new(), Vec::new());
    for payload in Parser::new(0).parse_all(core) {
        match payload.unwrap() {
            Payload::MemorySection(r) => {
                for m in r {
                    let m = m.unwrap();
                    min_bytes = m.initial << m.page_size_log2.unwrap_or(16);
                }
            }
            Payload::GlobalSection(r) => {
                for g in r {
                    globals.push(i32_of(&g.unwrap().init_expr));
                }
            }
            Payload::ExportSection(r) => {
                for e in r {
                    let e = e.unwrap();
                    if e.kind == wasmparser::ExternalKind::Global
                        && (e.name.starts_with("__heap_base") || e.name.starts_with("__data_end"))
                    {
                        exports.push((e.name.to_string(), e.index));
                    }
                }
            }
            Payload::DataSection(r) => {
                for d in r {
                    let d = d.unwrap();
                    if let wasmparser::DataKind::Active { offset_expr, .. } = d.kind {
                        let start = i32_of(&offset_expr).expect("const data offset");
                        data_ends.push(start + d.data.len() as i64);
                    }
                }
            }
            _ => {}
        }
    }
    let values = exports
        .into_iter()
        .map(|(n, i)| (n, globals[i as usize].expect("i32.const marker")))
        .collect();
    (min_bytes, values, data_ends)
}

// rivet: verifies SWV-166
#[test]
fn shared_memory_markers_name_the_top_of_the_merged_layout() {
    for (label, address_rebase, pack_rebase) in [
        ("address-rebase", true, false),
        ("pack-rebase", false, true),
    ] {
        let core = fuse(FuserConfig {
            memory_strategy: MemoryStrategy::SharedMemory,
            address_rebasing: address_rebase,
            pack_rebase,
            ..Default::default()
        });
        let (top, markers, data_ends) = inspect(&core);
        let names: Vec<&str> = markers.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(
            names.len(),
            2,
            "{label}: one __heap_base and one __data_end: {names:?}"
        );
        for (name, value) in &markers {
            assert_eq!(
                *value as u64, top,
                "{label}: {name} is the end of the initial memory"
            );
        }
        let highest = data_ends.iter().copied().max().unwrap();
        assert!(
            top as i64 >= highest,
            "{label}: the markers ({top}) must lie above every data segment (ends at {highest})"
        );
    }
}

// rivet: verifies SWV-166
#[test]
fn multi_memory_keeps_each_modules_own_markers() {
    let core = fuse(FuserConfig {
        memory_strategy: MemoryStrategy::MultiMemory,
        ..Default::default()
    });
    let (_, markers, _) = inspect(&core);
    let names: Vec<&str> = markers.iter().map(|(n, _)| n.as_str()).collect();
    assert!(
        names.contains(&"__heap_base") && names.contains(&"__heap_base$0"),
        "each memory's module keeps its own marker export: {names:?}"
    );
    assert!(
        markers.iter().all(|(_, v)| *v < 2 * 1024 * 1024),
        "per-module values are unchanged: {markers:?}"
    );
}
