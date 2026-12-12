---
id: ADR-11
type: design-question
title: Who emits the lifting and lowering code between fused components -- meld's own adapter generator, or wasmtime-environ's FACT
status: open
gating-fixtures:
  # Run with `cargo test -p meld-core --features oracle --test poc_fact_static_link -- --nocapture`
  - poc_fact_static_link::fact_adapters_fuse_statically
  - poc_fact_static_link::census_of_fact_host_intrinsics
  - poc_fact_static_link::fact_async_adapters_run_on_a_mini_runtime
  - poc_fact_static_link::wit_bindgen_async_components_run_as_edges
  # Pins today's outcome per fixture; any path that closes refusals moves rows here.
  - abi_differential (tests/fixtures/abi_diff/outcomes.tsv)
design-paths:
  - path-F0 -- status quo -- meld keeps emitting every adapter itself (open)
  - path-F1 -- FACT as a backend for the edges meld refuses -- meld keeps its parser, resolver and merger, and calls wasmtime-environ's `fact::Module` for the adapter body (proposed, as a non-default experiment; needs an amendment to ADR-8)
  - path-F2 -- use wasmtime-environ for everything up to the adapters, as the proof of concept does (not proposed -- this is ADR-8 path-L, already rejected)
  - path-F3 -- shared crate -- extract canonical-ABI emission primitives used by both projects (open -- needs upstream interest)
---

# ADR-11 -- Who emits the code between fused components

**Status: open. This is a draft for the maintainers. Nothing here is decided.**

## Context

When component A calls component B, something has to lift the arguments out of
A's memory and lower them into B's. meld generates that code itself, in
`meld-core/src/adapter/fact.rs`, "in the style of" wasmtime's FACT (Fused
Adapter Compiler of Trampolines, `wasmtime_environ::fact`). FACT solves the
same problem and is maintained and fuzzed upstream.

Why meld does not simply use FACT was never recorded as a decision:

- [`docs/wasmtime-fact-reusability.md`](../../docs/wasmtime-fact-reusability.md)
  (April 2026) mostly asks the reverse question. It calls "meld imports
  wasmtime's FACT" possible but heavy (its Option B).
- [ADR-8](ADR-8-wasmtime-environ-differential-oracle.md) rejects
  wasmtime-environ as meld's component **resolver**. It does not discuss
  adapter generation, but its rule that the crate must never be a runtime
  dependency or produce meld output also excludes FACT.

The question is worth asking now because the two implementations have drifted
apart in coverage, and that gap can be measured.

## Proof of concept

`meld-core/tests/poc_fact_static_link.rs` (test-only, behind the `oracle`
feature) fuses a component without any meld code:

```mermaid
flowchart LR
  C[component] --> T[wasmtime-environ<br/>Translator]
  T --> S[source core modules]
  T --> F[FACT adapter modules]
  H[wasm helpers:<br/>transcoders, fuel, trap, flags] --> L
  S --> L[static linker]
  F --> L
  L --> O[one core module,<br/>no imports]
```

The linker and the helpers are the whole cost: FACT's output is ordinary wasm,
and what it imports is either a definition from the source modules or one of a
few intrinsics.

### Result 1: FACT adapters survive static fusion

On the 349 `abi_diff` fixtures, compared with the unfused run on wasmtime
(measured at 61b4a7e, wasmtime-environ 51.0.1):

| | FACT, linked statically | meld, `--memory multi` |
|---|---|---|
| same as unfused | 349 | 220 |
| refused | 0 | 127 |
| different | 0 | 2 |

- The 127 refusals by reason: 49 #545, 43 #602, 17 #582, 13 #600, 5 without
  an issue tag. meld refuses these on purpose instead of emitting a wrong
  adapter.
- The two differences are known. One is a deliberate trap that is stricter
  than the spec (#621), the other is an export naming problem (#597).

**How far this goes.** The unfused reference runs the same FACT code, so 349 of
349 shows that linking FACT's output statically, with wasm helpers in place of
the host, preserves its behaviour. It is not independent evidence that FACT is
correct. The fixtures were also partly built from meld's bug reports, so the
ratio says nothing about how often real components hit a refusal.

Over the 222 fixtures that both can fuse, total output size is 340,626 bytes
with FACT and 331,837 with meld (+2.6%). The PoC does not merge duplicate
types or helpers. Speed was not measured.

### Result 2: what FACT needs from its host

What FACT's modules import, over the 80 wit-bindgen fixtures that contain
component-to-component adapters:

| Needed from the host | all 80, concurrency on | 57 without async adapters, concurrency off |
|---|---|---|
| traps | 80 | 57 |
| string transcoders, fuel | 19 | 17 |
| `enter-sync-call` / `exit-sync-call` | 62 | 15 |
| resource transfer (own, borrow) | 19 | 18 |
| `context` get/set | 27 | 0 |
| `prepare-call` / `start-call` | 23 | 0 |
| stream / future transfer | 5 / 14 | 1 / 3 |
| **needs only the PoC's helpers** | **1** | **34** |

(Resource rows count the most common intrinsic of the group.)

- `concurrency_support: false` is what makes the sync case simple. It is not a
  free choice: FACT asserts the flag is on when it meets an async adapter, so
  sync-only components would have to be told apart first.
- The remaining rows are small when the host keeps one handle table for the
  whole module, as `--handle-table single` assumes: a stream, future or owned
  handle is passed on unchanged. A host with a table per instance has to move
  the entry instead.

### Result 3: async adapters work without wasmtime's runtime

An earlier version of this draft said FACT's async adapters need wasmtime's
task runtime and conflict with [ADR-10](ADR-10-p3-async-edges.md). That was
wrong. For each async call FACT emits two copy functions without control flow,
and leaves scheduling to whoever implements two imports:

| FACT | ADR-10 | difference |
|---|---|---|
| `[async-start]f`: copies the params, returns the callee's flat params | start adapter | ADR-10's also calls the lift and returns its packed code |
| `[async-return]f`: `(flat results..., retptr)` | return adapter | `retptr` is last, not first |
| `prepare-call`, `start-call` | kiln-async, through the edge table | function references instead of a table |

Small wrappers bridge the first two differences. They are exported as
`pulseengine:async-edge/<i>/{start,callback,return}` with ADR-10's signatures,
and then `prepare-call`, `start-call` and function references are not needed.
The proof of concept does not write the `pulseengine:async-edges` section.

Measured on a test runtime of about 570 lines of host functions, with one handle
table and no fibers:

- **One hand-written component**, both through `prepare-call`/`start-call` and as
  edges: an async resource method that takes an `option<string>` (utf8 to utf16)
  and returns a `stream<tuple<u32, u32>>`. The callee suspends twice. The answer
  is the unfused one.
- **wit-bindgen's async components**, as edges: 18 of the 23 that need FACT's
  async adapters run to the end, and these guests assert their own results. The
  other five stop in the test runtime or its scope: two print to stdout, one has
  a synchronous caller, one sends a `future<string>` (the runtime copies stream
  and future elements as bytes), and one was not looked into.

**This does not make FACT necessary for async.** With `--handle-table single`,
meld already fuses 21 of the same 23 components (8 without it; counted by exit
code, the fused modules were not run). What FACT adds is value types: meld's
async edges refuse variants, options, results, nested lists and owned resources
today, which is why it refuses `rust-spawn-and-await`; that one runs with FACT.

Two things stay with the runtime on every path: elements of streams and futures
that contain pointers need a copy adapter per type (FACT emits none, wasmtime
copies them in its host), and backpressure, error contexts and stackful callees
were not covered here.

### Result 4: what the dependency costs

| Claim in the 2026-04 memo or ADR-8 | Measured on 51.0.1 |
|---|---|
| "would bring Cranelift transitively" | Overstated. It brings `cranelift-entity`, `-bitset` and `-bforest` (data structures), not `cranelift-codegen`. |
| "heavy" | 17 crates on top of meld-core's 49-package normal dependency tree, among them `gimli`, `object` and `wasmprinter`. |
| FACT "may rely on host-side trampolines" | True. Every string goes through the host, even between equal encodings. The helpers replace that. |
| needs a translation into `ComponentTypesBuilder` | True for F1, and it is the main work. The types are public: driving `fact::Module` without `Translator` compiles. That path has been type-checked, not run. |
| "the internal API changes every release" | True, but so far small for this surface: the 50 -> 51 upgrade changed 11 lines of the oracle harness. |

The crate also builds for `wasm32-wasip2`, which meld ships. The Bazel build was
not tried.

For scale, `adapter/fact.rs` has about 14,900 lines before its test module;
wasmtime's `fact` has about 6,100. The numbers are not like for like, since
meld's file also covers transcoding, async edges and its shared-memory mode.

## Options

**F0: keep meld's generator.** No new dependency. meld stays independent of
wasmtime, so the unfused comparison remains a real cross-check. The refused
shapes have to be implemented one by one, and upstream fixes have to be
noticed and repeated.

**F1: FACT as a backend.** meld still decides what is
connected to what, so ADR-8's reasons for owning resolution stand. Per edge,
it hands FACT the types and options and merges the adapter it gets back, plus
helpers.

- For: closes most or all of the refused synchronous shapes at once, and
  inherits upstream fixes.
- For: the same path widens async edges to all parameter and result types, behind
  ADR-10's edge table (Result 3). It does not help with stream elements.
- Against: contradicts ADR-8's rule as written, so that rule would have to be
  narrowed to resolution.
- Against: **the cross-check loses its value for these edges.** Today the
  reference (FACT) and the output (meld) are independent. With F1 both are
  FACT, and a FACT bug passes every differential test.
- Against: an unstable API and wasmtime's security releases become part of
  the shipped tool.
- Against: the safety case. SR-/LS- evidence for adapters (for example LS-A-7
  and the byte-scan in `realloc_safety.rs`) is about code meld emits, and would
  have to be redone for emitted code meld does not control.
- Unknown: shared-memory mode, attestation and DWARF line attribution of
  foreign adapters.

**F2: wasmtime-environ all the way.** What the PoC does. Rejected by ADR-8, and
this ADR sees no reason to reopen that. It is useful as a test vehicle only.

**F3: shared crate.** The memo's preferred option. Keeps both projects in
control, but needs wasmtime maintainers to want it. This repository records no
request to them.

## Recommendation (proposed)

Keep F0 as the default. Try F1 as an experiment behind a non-default feature,
limited to edges **that meld refuses today**, synchronous ones first:

- It can only turn a refusal into an answer. No adapter meld emits today
  changes, and neither do their evidence and cross-check.
- Output records which adapters came from FACT, so a safety profile can refuse
  them.
- ADR-8's rule is narrowed to "must not decide resolution" in the same change,
  with the default build still free of the dependency.

ADR-10 stays as decided: meld emits the edge table and adapters, the runtime
owns tasks. Only the origin of the copy code would change.

The first step is small: one edge shape (#602, the largest open group) driven
from meld's resolver through `fact::Module`, with the matching `outcomes.tsv`
rows as the pass criterion. If translating meld's types into
`ComponentTypesBuilder` proves harder than fixing #602 directly, stop and keep
F0.

## Questions for the maintainers

1. Is a FACT-emitted adapter acceptable in shipped output at all, given the
   safety case?
2. Is losing the independent cross-check acceptable for shapes that are
   refused today?
3. Should upstream be asked about F3, or about a stable FACT entry point?

## References

- `meld-core/tests/poc_fact_static_link.rs`: the proof of concept.
- `meld-core/tests/abi_differential.rs` and `abi_diff/outcomes.tsv`: the corpus
  and today's outcomes.
- wasmtime-environ 51.0.1: `src/fact.rs`, `src/fact/trampoline.rs`,
  `src/fact/transcode.rs`, `src/component/translate/adapt.rs`.
- Open issues behind the refusals: #600, #602.
