# Proof Coverage Status

Implementation vs formal verification coverage for the Meld fusion pipeline.

The proofs are about models written by hand in Rocq. No proof is about meld's
Rust code, nor about its translation with rocq-of-rust: no proof file imports
the translated modules yet. "Covered" below means that a model of the stage is
proved. Tests and reading connect the model to the code.

## Numbers at a Glance

Counts refreshed 2026-10-14 (v0.62.0).

| Metric | Count |
|--------|-------|
| Rocq `.v` files | 28 |
| Rocq lines (total) | 14,640 |
| Closed proofs (Qed) | at least 357 (the floor in `.github/workflows/proofs.yml`) |
| Admitted proofs | 0 |
| Rust lines (`meld-core/src`, recursive, incl. inline tests) | 65,443 |
| Proof-to-code ratio | 0.22x |

Measurement method: Rocq counts via `find proofs -name "*.v"` (file
count, total `wc -l`, `grep -c "Qed."` summed; occurrences inside `(* ... *)` comments excluded, which changes no count). Rust lines via
`find meld-core/src -name "*.rs" | xargs wc -l` — this counts ALL
sources under `meld-core/src` including `adapter/` and the inline
`#[cfg(test)]` test modules (a large share of the total), so the
proof-to-code ratio is conservative and not comparable to the earlier
8,218 figure, which counted only top-level production files of a much
smaller codebase.

## Pipeline Coverage Matrix

| Stage | Rust source | Rust lines | Proof files | Proof lines | Status | What's proved |
|-------|-------------|------------|-------------|-------------|--------|---------------|
| Parser | `parser.rs` | 974 | `parser/parser.v` | 7 | Placeholder | — |
| Resolver | `resolver.rs` | 546 | `resolver/resolver.v`, `resolve/resolve_spec.v` | 1,447 | Covered | Topo sort correctness, dependency resolution soundness, adapter site identification |
| Merger | `merger.rs` | 2,189 | `merge/*.v` (6 files), `rust_verified/merger_core_proofs.v` | 4,364 | Covered | Index remap injectivity/completeness/boundedness, memory layout disjointness (whole declared memories, one module after the other without gaps; not stacks, packing, `--share-stack`, `--domain` or data alignment, which only tests cover), type/func/table/mem/global/elem/data merge correctness, import resolution refinement |
| Rewriter | `rewriter.rs` | 979 | `rewriter/rewriter.v` | 7 | Placeholder | — |
| Adapters | `adapter/*.rs` | 1,638 | `adapter/adapter.v`, `adapter/adapter_spec.v` | 806 | Covered | Canonical ABI specification, string encoding, adapter type correctness, lift/lower roundtrip for primitive types; the theorems on generated and crossing adapters assume that the adapter is right (see Known Model Gaps) |
| Segments | `segments.rs` | 624 | `segments/segments.v` | 25 | Placeholder | Offset map injectivity only |
| Orchestration | `lib.rs` | 773 | — | — | None | — |
| Attestation | `attestation.rs` | 411 | `attestation/attestation.v` | 7 | Placeholder | — |
| **Spec layer** | — | — | `spec/*.v` (6 files) | 4,392 | Covered | Wasm core types, component model, fusion types, instruction semantics, forward simulation, trap simulation (forward direction only; for the limits of both see Known Model Gaps) |

Proof file paths are relative to `proofs/` (e.g. `merge/*.v` means `proofs/transformations/merge/*.v`).

## Kani Layer (bounded model checking)

Alongside the Rocq proofs, `meld-core/src/abi_proofs.rs` carries Kani
harnesses for Canonical-ABI invariants (#218 inc 1, SR-40, v0.30.0):

| Harness | Invariant | Status |
|---------|-----------|--------|
| `flags_layout_matches_spec` | `flags<N>` follows the spec storage classes at every boundary N in {1, 8, 9, 16, 17, 32, 33, 64} | VERIFICATION SUCCESSFUL (local, 2026-06-11) |
| `total_flat_params_saturating_monotone` | `total_flat_params` is panic-free and monotone (LS-P-9) | VERIFICATION SUCCESSFUL (local, 2026-06-11) |
| `ring_cursor_invariant_inductive` | #141 stream-bridge ring-cursor model preserves `fill <= CAP` inductively under u32 wraparound, both wrapping-copy segments in-bounds (parameters compile-tied to the emitter's constants) | VERIFICATION SUCCESSFUL (local, 2026-06-11) |

Run via `cargo kani --harness <name>`; local evidence only — smithy CI
runners do not ship the Kani toolchain (CI wiring is follow-up under
#218). Honest CBMC scope cuts, recorded in-module: nondet
leaf/container and aggregate-padding harnesses for the
size-multiple-of-align contract do not converge against the current
`ParsedComponent` shape (heap-state explosion); that contract stays
pinned by the exhaustive unit tests
(`test_canonical_abi_element_size_*`, `test_sr17_alignment_*`) until
the layout core is factored allocation-free.

## What the Proofs Establish

### Merge transformation

The merge proofs (`merge_remap.v`, `merge_correctness.v`, `merge_layout.v`, `merge_bridge.v`, `merge_defs.v`) establish that index remapping is complete, injective, and bounded for all six Wasm index spaces (functions, tables, memories, globals, element segments, data segments). With one shared memory, every memory gets number 0, and injectivity holds for the other index spaces only. Space counts are preserved through merging. Memory layout is sequential and disjoint across components for whole declared memories placed one after another; the stack and packing aren't in it. Import resolution is proved as a refinement of flat import concatenation, bridged in `merge_resolution.v`.

### Resolver

The resolver proofs (`resolve_spec.v`, `resolver.v`) prove that topological sort produces a valid processing order, dependency resolution is sound and complete, and cycle detection terminates. Adapter call sites are correctly identified at component boundaries.

### Specification layer

The spec files (`fusion_spec.v`, `fusion_types.v`, `wasm_semantics.v`, `wasm_core.v`, `component_model.v`) define a forward simulation relation between composed and fused execution. Instruction-level correspondence is established for index-sensitive operations: `call`, `global.get`/`global.set`, `table.get`/`table.set`, `memory.load`/`memory.store`, `elem.drop`, and `data.drop`. Twenty-one rewrite rules are specified in `fusion_types.v` and connected to implementation-level index maps via bridge lemmas in `merge_bridge.v`.

`wasm_core_generated.v` was previously listed here. It is not part of this
argument: it is experimental output from `//tools/spec-sync`, contains 0 `Qed`
(definitions only), and does not currently compile. It is excluded from
`//proofs:verify_all` via `proofs/gate-exclusions.txt` and tracked in #449.

### Rust-verified (rocq-of-rust)

Offset computation monotonicity and summation correctness are proved over models written by hand in Rocq, which follow the simplified Rust extracts in `proofs/rust_verified/`. `rocq-of-rust` translates those extracts, but no proof uses the translation yet. Memory layout disjointness is proved for the model of `compute_memory_layout`, for whole declared memories placed one after another; the stack and packing aren't in it. That function is an extract in `proofs/rust_verified/`, not the code that meld-core uses to place memories.

## Proof Completion

All proofs are closed (`Qed`), with zero `Admitted`. Key resolutions:

### `lift_lower_roundtrip_primitive` — `adapter_spec.v`

Resolved by replacing axiomatized `Parameter lower_value` and `Parameter lift_values` with concrete `Definition`s that handle all 20 component value types. Compound types return `None` (making the roundtrip implication vacuously true), while primitive types (bool, integers, floats, char, handles) have explicit encoding/decoding with verified roundtrip via case analysis and `Nat2Z.id`.

### `fusion_trap_simulation` — `fusion_spec.v`

The unprovable backward direction of trap equivalence was dropped. The theorem was weakened to forward-only `trap_simulation` (composed traps → fused traps). The SharedMemory forward case was closed by strengthening `memory_corresponds` to include data-length equality. In the model, one trap rule applies to every fused state, so the trap result is true for any fused program and carries no information.

### `fusion_forward_simulation` — `fusion_spec.v`

The proof covers the CS_Instr and CS_CrossModuleCall cases:
- **CS_CrossModuleCall**: Constrained `ms_src'` to `set_stack ms_src new_src_stack` (preserving all index spaces) and added `ms_locals ms_tgt = ms_locals ms_src` hypothesis. Full 3-way case split proof for state correspondence.
- **CS_Instr surjectivity** (`sc_memory_surj`, `sc_table_surj`): Proved via `eval_instr_mems_length`/`eval_instr_tables_length` (list length preservation), old surjectivity recovery, and case split on source = active module using remap injectivity and frame conditions.

## Known Model Gaps

- Loads and stores are modelled without addresses and without values: the model checks that an instruction uses the right memory, not the right bytes.

- For components in one shared memory, the simulation theorem makes no statement. It requires that every memory keeps a number of its own (`injective_remaps`), and in one shared memory all of them get number 0. So it can apply only if a single memory goes into the shared one. The relation between the memories also compares their sizes only, not their contents. That components leave each other's data alone is tested, not proved.

- The proof model uses flat import concatenation; the Rust implementation resolves imports with priority ordering. `merge_resolution.v` bridges these but the connection is not end-to-end through the full pipeline.

- `generate_adapters_correct` and `crossing_adapter_preserves_semantics` take as assumptions what they state about the adapters (valid targets and bodies; equal results). They do not show that the adapters meld generates are right. Tests check that.

- `rocq-of-rust` translates only the simplified extracts in `proofs/rust_verified/`, and no proof uses the result yet. The larger merger functions (`merge_functions`, `build_index_maps_for_module`) are not yet translated.

- Instruction rewriting (`rewriter.rs`, 979 lines) has specification-level support in `fusion_types.v` (21 rewrite rules defined) and bridge lemmas in `merge_bridge.v`, but no direct implementation proof.

- Adapter generation (1,497 lines of Rust in `fact.rs`) has spec-level coverage but no connection to the FACT implementation.

- Parser (`parser.rs`, 974 lines) and attestation (`attestation.rs`, 411 lines) have placeholder proof files only.

## Next Targets

- Expand `rocq-of-rust` coverage to import resolution logic.
- Connect adapter spec to FACT implementation.
- Add rewriter implementation proofs linking `fusion_types.v` rewrite rules to `rewriter.rs`.
- Add parser and attestation proofs (currently placeholders).
- Add Kani bounded model checking harnesses for the merger.
