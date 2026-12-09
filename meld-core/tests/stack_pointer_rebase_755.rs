//! #755: under `--memory shared --pack-rebase` (or `--address-rebase`) without
//! `--share-stack`, each component's `__stack_pointer` must move with its data.
//! meld v0.76.0 kept every initialiser unrebased, so a component placed above
//! base 0 had its shadow stack at the low addresses, over other components'
//! data. On cpetig's door-first composition temp's 12 KiB stack covered door's
//! and alert's state and the fused module returned wrong values.
//!
//! The oracle is the composed component itself under wasmtime's component
//! model, driven through the same deterministic call sequence as the fused
//! core module (see `tests/fixtures/issue_755/README.md`).

use std::path::Path;

use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use wasmtime::component::{Component, Linker, TypedFunc};
use wasmtime::{Config, Engine, Instance, Module, Store};

const IFACE: &str = "wasm-embedded:monitors/monitors@0.1.0";

fn fixture(name: &str) -> Vec<u8> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/issue_755")
        .join(name);
    std::fs::read(&p).unwrap_or_else(|e| panic!("fixture {}: {e}", p.display()))
}

fn fuse(bytes: &[u8], share_stack: bool) -> Vec<u8> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: MemoryStrategy::SharedMemory,
        address_rebasing: true,
        pack_rebase: true,
        share_stack,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(bytes).expect("parses");
    fuser.fuse().expect("fuses")
}

/// The initial values of the fused module's mutable i32 globals.
fn stack_pointer_inits(wasm: &[u8]) -> Vec<i32> {
    let mut out = Vec::new();
    for p in wasmparser::Parser::new(0).parse_all(wasm) {
        if let wasmparser::Payload::GlobalSection(r) = p.unwrap() {
            for g in r {
                let g = g.unwrap();
                if g.ty.mutable && g.ty.content_type == wasmparser::ValType::I32 {
                    let mut ops = g.init_expr.get_operators_reader();
                    if let wasmparser::Operator::I32Const { value } = ops.read().unwrap() {
                        out.push(value);
                    }
                }
            }
        }
    }
    out.sort_unstable();
    out
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Temp(i32, u32),
    Door(bool, u32),
    Tick(u32),
}

/// A deterministic mix of calls (an LCG; no external crate).
fn ops(n: usize) -> Vec<Op> {
    let mut s: u64 = 0x755;
    let mut next = || {
        s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (s >> 33) as u32
    };
    let mut t = 0u32;
    (0..n)
        .map(|_| {
            t += 1 + next() % 120;
            match next() % 3 {
                0 => Op::Temp((next() % 12000) as i32 - 2000, t),
                1 => Op::Door(next() % 2 == 0, t),
                _ => Op::Tick(t),
            }
        })
        .collect()
}

const CONFIGURE: (i32, i32, i32) = (200, 7000, 300);

fn run_component(bytes: &[u8], ops: &[Op]) -> Vec<u32> {
    let mut c = Config::new();
    c.wasm_component_model(true);
    let engine = Engine::new(&c).unwrap();
    let comp = Component::new(&engine, bytes).expect("component loads");
    let mut store = Store::new(&engine, ());
    let inst = Linker::<()>::new(&engine)
        .instantiate(&mut store, &comp)
        .expect("instantiates");
    let iface = inst
        .get_export_index(&mut store, None, IFACE)
        .expect("interface export");
    let idx = |store: &mut Store<()>, name: &str| {
        inst.get_export_index(&mut *store, Some(&iface), name)
            .unwrap_or_else(|| panic!("{name}"))
    };
    let configure: TypedFunc<(i32, i32, i32), (u32,)> = {
        let i = idx(&mut store, "configure");
        inst.get_typed_func(&mut store, i).unwrap()
    };
    let temp: TypedFunc<(i32, u32), (u32,)> = {
        let i = idx(&mut store, "temp");
        inst.get_typed_func(&mut store, i).unwrap()
    };
    let door: TypedFunc<(bool, u32), (u32,)> = {
        let i = idx(&mut store, "door");
        inst.get_typed_func(&mut store, i).unwrap()
    };
    let tick: TypedFunc<(u32,), (u32,)> = {
        let i = idx(&mut store, "tick");
        inst.get_typed_func(&mut store, i).unwrap()
    };
    let mut out = vec![configure.call(&mut store, CONFIGURE).unwrap().0];
    for op in ops {
        out.push(match *op {
            Op::Temp(v, t) => temp.call(&mut store, (v, t)).unwrap().0,
            Op::Door(o, t) => door.call(&mut store, (o, t)).unwrap().0,
            Op::Tick(t) => tick.call(&mut store, (t,)).unwrap().0,
        });
    }
    out
}

fn run_fused(wasm: &[u8], ops: &[Op]) -> Vec<u32> {
    let engine = Engine::default();
    let module = Module::new(&engine, wasm).expect("fused module loads");
    let mut store = Store::new(&engine, ());
    let inst = Instance::new(&mut store, &module, &[]).expect("no imports");
    let name = |f: &str| format!("{IFACE}#{f}");
    let configure = inst
        .get_typed_func::<(i32, i32, i32), i32>(&mut store, &name("configure"))
        .unwrap();
    let temp = inst
        .get_typed_func::<(i32, i32), i32>(&mut store, &name("temp"))
        .unwrap();
    let door = inst
        .get_typed_func::<(i32, i32), i32>(&mut store, &name("door"))
        .unwrap();
    let tick = inst
        .get_typed_func::<i32, i32>(&mut store, &name("tick"))
        .unwrap();
    let mut out = vec![configure.call(&mut store, CONFIGURE).unwrap() as u32];
    for op in ops {
        out.push(match *op {
            Op::Temp(v, t) => temp.call(&mut store, (v, t as i32)).unwrap(),
            Op::Door(o, t) => door.call(&mut store, (o as i32, t as i32)).unwrap(),
            Op::Tick(t) => tick.call(&mut store, t as i32).unwrap(),
        } as u32);
    }
    out
}

/// The first op index where the fused run differs from the component.
fn first_divergence(a: &[u32], b: &[u32]) -> Option<usize> {
    a.iter().zip(b).position(|(x, y)| x != y)
}

// rivet: verifies SR-161
// rivet: verifies SWV-171
#[test]
fn each_stack_pointer_is_rebased_with_its_component() {
    // Bases from the --pack-rebase placement (meld --explain): door-first
    // places door at 0, alert 3120, temp 6256, hub 28208; temp-first places
    // temp at 0, door 21952, alert 25072, hub 28208. Stack tops: door 2048,
    // temp 12288, hub 1024; alert is stackless.
    let cases = [
        (
            "composed-door-first.wasm",
            vec![2048, 6256 + 12288, 28208 + 1024],
        ),
        (
            "composed-temp-first.wasm",
            vec![12288, 21952 + 2048, 28208 + 1024],
        ),
    ];
    for (name, want) in cases {
        let fused = fuse(&fixture(name), false);
        assert_eq!(stack_pointer_inits(&fused), want, "{name}");
    }
}

// rivet: verifies SR-161
// rivet: verifies SWV-171
#[test]
fn a_fused_composition_computes_what_the_component_computes() {
    let ops = ops(30_000);
    for name in ["composed-door-first.wasm", "composed-temp-first.wasm"] {
        let bytes = fixture(name);
        let want = run_component(&bytes, &ops);
        for share_stack in [false, true] {
            let got = run_fused(&fuse(&bytes, share_stack), &ops);
            assert_eq!(
                first_divergence(&want, &got),
                None,
                "{name} share_stack={share_stack}: diverges at op {:?}",
                first_divergence(&want, &got).map(|i| (i, ops.get(i.wrapping_sub(1))))
            );
        }
    }
}
