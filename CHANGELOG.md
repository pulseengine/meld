# Changelog

All notable changes to this project will be documented in this file.

## [Unreleased]

### Security

- wasmtime, wasmtime-wasi and wasmtime-environ 51.0.1 -> 51.0.2 (cranelift 0.138.2) for RUSTSEC-2026-0691 (a nested Wasm entry on an async fiber gets a fresh stack limit, so a guest can abort the host), -0692 (Winch `table.copy`/`table.fill`/`table.init` desynchronise the native stack pointer) and -0693 (GC on another thread misses Wasm stack roots). They are dev-dependencies of meld-core only, so the exposure is test and CI hosts. `cargo audit` on the lockfile: 3 vulnerabilities before, 0 after. Default features are identical in 51.0.1 and 51.0.2, so the feature list is unchanged.
- The `varve.toml` toolchain pin moves from covalent 2026.11.16 to 2026.12.5 (sha256:c132d2edadac835f12e8d718f854085b324e169a009e1dda3c003eb8a1a6c455), whose dispatched wasmtime CLI is 51.0.2. `varve install` verified the layer against the realm trust root, and `varve inspect` lists wasmtime 51.0.2 on all four platforms. CI does not use varve, so the pin changes local tool dispatch only; the layer also moves rivet 0.42.2 -> 0.43.3, witness 0.46.0 -> 0.46.2, wsc 0.12.1 -> 0.13.0 and kiln 0.7.3 -> 0.9.1 (`varve diff 2026.11.16 2026.12.5`).

### Fixed

- A call with more than 16 flat parameter values now copies a list or string inside an `option`, `result` or `variant` together with the parameter block (SR-178).
- An adapter that copies a list nested inside another list's elements asks the destination's realloc for the alignment of the inner list's element, as the Canonical ABI does (#514). For a `list<list<u32>>` the callee realloc saw alignments 4, 1, 1 where the unfused component asks for 4, 4, 4, so an allocator that honours the argument exactly could hand back a misaligned `list<u32>` buffer. Top-level list copies were fixed in v0.71.0 (SR-136).
- A call that passes a variant whose payload slot is joined to `i64`, such as `variant { a(u64), b(list<string>) }`, now fuses and gives the unfused answer (#517). The adapter read the list pointer and length (or an inner `option` discriminant) from the `i64` slot as `i32`, so the fused module failed validation (`expected i32, found i64`) and `fuse` refused it as a meld defect. It now wraps the slot to `i32` as `lift_flat_variant` does, writes the copied pointer back zero-extended, and leaves a `u64` payload untouched.
- A call with more than 16 flat params (a params area) that needs a string transcoded and returns a string or list is refused at fuse time, naming #602 (#602). It used to fuse: the return-area transcoding adapter took the caller's `(params_ptr, retptr)` for a string's `(ptr, len)`, and under `--memory multi` the fused module trapped where the unfused component returns. The same call with a flat result was already refused; its error now names #602 instead of #600. Transcoding inside a params area is still not implemented.
- Under `--memory multi`, a call between components with different string encodings now transcodes a string that is a field of a flat record behind another field (#603), several string params, and each string of a `list<string>` (#600), in all six directions between utf8, utf16 and latin1+utf16. These were refused since v0.70.0 (and gave wrong answers or trapped before). Under `--memory shared` they are still refused. A list is transcoded only when it is a `list<string>`; a list whose elements hold a string any other way (a record, a tuple, an inner list, an `option`) is refused.
- A cross-encoding call that returns a string or list and passes a `list<string>` next to another list whose elements hold strings is refused at fuse time (#600). It used to fuse and hand the callee the second list's strings at the caller's addresses, in the caller's encoding: `f(a: list<string>, b: list<record { s: string, n: u32 }>) -> string` from utf16 to utf8 gave 986920292 where the unfused component gives 568732098, at exit 0 under `--memory multi`. The `list<string>` made the check pass for the whole call; it is now made for each param.
- A cross-encoding call that also passes a string or list inside an `option`, `result` or `variant` param is refused at fuse time (#600). It used to fuse and hand the callee the caller's pointer: `f(s: string, o: option<string>)` from utf16 to utf8 gave 33555009 where the unfused component gives 37945921, and `f(o: option<string>) -> string` gave 1002 against 1069, both at exit 0 under `--memory multi`.
- A `[resource-rep]` or `[resource-new]` import that meld adds itself is always typed `(i32) -> i32` (#772). When the component's first core module declared no such type, for example a module that only provides memory and realloc, the import took that module's type 0, and fusing stopped with an output validation error (with `--no-validate` it wrote the invalid module).
- A borrowed resource reaches a fused callee as its representation when the callee's core module imports `resource.new` or `resource.rep` under a name other than wit-component's `[resource-new]x`. meld found the conversion by that name only and passed the caller's handle on, at exit 0, where the callee expects the representation. Such an import is now emitted under the wit-component name of the exported resource, and the call is refused if meld finds no name for it.
- A call between two fused components is matched through the caller's `canon lower` and the callee's `canon lift` when the core names are not wit-component's (#597). Such a call used to stay a host import that no host provides, at exit 0, and an async or stream call that meld refuses under the usual names was not refused. A call whose callee meld can trace neither way, or whose types it cannot resolve, is now refused. 12 components of the vendored component-model suite that used to fuse with such an import left are refused; 10 assertions of that suite that could not run now pass.

### Added

- The `meld.signature-manifest` section (`fuse --emit-manifest`) now also describes the imports the fused module leaves to the host (SR-174). A new `imports` list sits beside `exports` and has one entry per residual function import the guest lowered. Each entry gives the core `module` and `field`, the `interface` as the guest imported it (no `$N` suffix) and the `function`, the WIT signature with named types written out and handles as `own<R>` or `borrow<R>` naming the resource, and the `core` type read back from the emitted import section. It also gives `flat_param_count`, `flat_result_count`, `retptr`, `async`, `callback`, and the `memory`, `string_encoding` and `realloc` export names. Those three come from the same resolution as `--emit-import-map`. A lowered import meld cannot describe, for example one whose type goes through a WIT `use` across interfaces, is listed in `omitted_imports` with the reason. Both keys are always present, even when empty. The manifest stays at `version` 1, and export entries are unchanged. With `--emit-manifest`, an allocator a residual import's lower names is now exported as `meld:realloc/<N>` when the module does not already export it, so the entry can name it.
- ADR-11 (open, draft): should meld use wasmtime's FACT for lifting and lowering code between fused components? With it, a test-only proof of concept (`meld-core/tests/poc_fact_static_link.rs`, `oracle` feature) that links FACT's adapters statically into one core module, and runs its async adapters as ADR-10 edges on a small host-side task runtime. The shipped tool does not change.
- `docs-inventory.json` for the site (#743 follow-up, docs-contribution): `cargo run -p meld-cli --example docs_inventory` lists every page under `docs/{tutorials,how-to,reference,explanation}/` with its title, Diátaxis type, `## ` anchors, sha256 and the tested snippets it quotes. Pages quote a snippet with `<!-- snippet:<id> command -->` and `<!-- snippet:<id> output -->` markers, and `docs_snippets` fails when a quoted block differs from `docs/snippets/<id>.cmd` or `.out`, or when a snippet lacks its output block. Attaching it to releases is a separate workflow change.

### Changed

- The kiln execution test (`tier_c_fused_executes_on_kiln`, #297, still ignored for kiln#375) runs `kiln`, which replaced `kilnd` in kiln 0.9: it takes the binary from `MELD_KILN`, then `varve which kiln` under the project pin, then `../../kiln/target/debug/kiln`, and judges each run by kiln's exit status. Run with `--ignored` and no kiln binary, it now fails instead of passing without executing anything. On kiln 0.9.1 the unfused fixtures exit 0 and the fused ones exit 1 with `[Runtime][E0BBB] Export not found`.

## [0.77.0] - 2026-12-10

### Security

- wasmtime, wasmtime-wasi and wasmtime-environ 50.0.3 -> 51.0.1 (cranelift 0.138.1) for RUSTSEC-2026-0633..0648 (memory corruption on component instantiation, Cranelift overflows, a table.grow segfault). They are dev-dependencies of meld-core only: the meld binaries do not link wasmtime, so the exposure was test and CI hosts.
- serde_json 1.0.157 in every lockfile for RUSTSEC-2026-0649, -0650 and -0659 (#759). Lock-only.
- The wasmtime CLI that CI and the release workflow install moves from 41.0.0 to 51.0.1, outside the 2026-12-04 advisory ranges; the release workflow runs it to check meld.wasm (#760).
- serde, serde_core and serde_derive 1.0.229 -> 1.0.230 (1.0.229 was yanked). Lock-only.

### Fixed

- Under `--memory shared --address-rebase` or `--pack-rebase` without `--share-stack`, each component's `__stack_pointer` now starts at its rebased address, so its shadow stack stays in its own region (#755, reported by cpetig). meld kept every stack pointer at its unrebased value, so a component placed above base 0 put its stack over other components' data: on cpetig's door-first composition the fused module returned wrong results from call 7, at exit 0. A stack meld cannot move soundly is now refused.
- A flat `bool`, `u8`, `u16`, `s8`, `s16`, `flags` or `char` result is lifted as the Canonical ABI's `lift_flat` does before the fused caller sees it (#599). A callee returning 300 for a `u8` result gave the fused caller 300 under multi and shared memory, where the unfused component gives 44; likewise bool 2 -> 1, u16 65536 -> 0, s8 200 -> -56, s16 40000 -> -25536, and a `char` 0xD800 now traps as unfused. Params were fixed in v0.70.0 (#625); results that go through the return area were already checked.

### Added

- Under `--memory shared`, a call to a host-provided import that wit-component routed through its shim (a trampoline doing `call_indirect` on a constant table slot) becomes a direct call to the import when the slot provably cannot change, and the shim's `"0"` keep-alive export is dropped (#729). On the gust:hal 0.1.1 world, `log.write-bytes` (`list<u8>`) went through the shim; the fused `run` now calls the import directly.
- A test that a single pure synchronous component (one memory, no imports, no async) fuses into a core module with one memory, no imports and its exports unchanged, the shape synth compiles (#749, zwinger-core). Measured by hand: synth 0.90.0 compiles the fused module for Cortex-M.

### Changed

- `rivet validate` runs clean on the meld trace again: the 43 `cited-source` lists are now the schema's single mapping under `fields:` (#752), and the compliance report is generated with rivet 0.43.3 (#753).
- The Rocq proofs job pins nixpkgs to f13cc22 (Rocq 9.3.0) instead of following nixos-unstable (#762).

## [0.76.0] - 2026-12-04

### Added

- Tested docs snippets (#743): `docs/snippets/fuse-pack-rebase` and `fuse-reproducible` (a command and its expected output each) and the how-to page `docs/how-to/fuse-compact-reproducible.md` that shows them. `meld-cli/tests/docs_snippets.rs` runs every snippet against the `meld` binary of the commit on the tracked `domains_427` fixtures, compares the output after two declared normalisations (version banner, timing line), and checks that the page shows each snippet verbatim.

### Changed

- The `pulseengine:async-edges` section is version 3 (#692, #726, owner decision 2026-12-04, `layout-plus-adapter`). After the edges it lists one type entry per (component, stream or future type) that an emitted built-in names: kind, owning component, element size and alignment (0 and 1 when untyped), the fused memory its read and write built-ins name, an adapter name (always empty in v3: copy the bytes as-is), and the module and field of each such built-in import. The section is now also written when there are only type entries. A type whose element is not copyable as bytes (anything but integers, `f32`, `f64`, and padding-free records, tuples and fixed-length lists of those), or that meld cannot resolve, gets no entry and fuses as before (owner decision 2026-12-04: skip, don't refuse; refusing would have dropped the spec test `same-component-stream-future.wast` and the #665 multi-memory fixture, which fuse today). A reader of v2 must accept version 3 before it loads a module from this release. kiln has no reader yet (its SR-84 reader targets v3), and synth 0.91.0 objects are byte-identical with and without the section.
- A fused module with one shared memory exports `__heap_base` and `__data_end` as the end of the memory's initial size, the top of everything meld laid out (#475, owner decision 2026-12-04). It exported the first input's own unrebased markers, which lie inside another component's region once the inputs are rebased: for the `domains_427` fixtures under `--address-rebase`, 1048592 while the second component sits at 1114112; now 2228224 (34 pages). Each module's own marker globals are unchanged; the exports name a new immutable global. Multi-memory output, several `--domain` memories, an imported or 64-bit memory, and `--exports world` (which drops the markers) are unchanged.

## [0.75.0] - 2026-12-04

### Added

- Async edges carry parameters through the caller's params pointer (#548). Over four flat values an async lowering passes its parameters as one pointer into the caller's memory, while the callee's async lift still takes up to 16 flat (both limits measured with wasm-tools 1.263.0). The start adapter now takes that pointer, loads each value from the params area at its Canonical ABI tuple offset, normalises a bool to 0 or 1, copies strings and lists into the callee's memory, and calls the lift with flat values. The edge is recorded with `param_kind` 1 and `param_count` 1. Parameters over 16 flat values are still refused.

### Fixed

- `--component` refuses an exported interface whose function the fused module does not export as `{interface}#{function}` (#486). meld found interface functions only by that core export name, so an interface whose core function had any other name (for example plainly `len`) was dropped from the output: the source exported `my:i/api`, the fused component exported nothing, validated, and meld exited 0. A partly matched interface lost its unmatched functions the same way, and a world function whose core export has another name (two modules each exporting `run`, lifted as `ra` and `rb`) was dropped from the bare-export path. wit-bindgen output always uses the qualified name and is unchanged. `meld-core/tests/component_iface_export_drop.rs` covers both names under `--memory multi` and `shared`.

### Added

- Records and tuples cross an async edge (#548). A record or tuple parameter is passed as its fields in flattening order (primitives unchanged, strings and lists of primitives copied into the callee's memory), within the four flat values an async call passes flat. A record or tuple result is stored field by field into the caller's return area at its Canonical ABI offset, nested members aligned to their widest field (in `tuple<u8, tuple<u8, u64>>` the inner u8 lands at 8 and the u64 at 16), with strings and lists copied into the caller's memory. A result of more than 16 flat values, which `task.return` passes through a pointer, is refused. Variants, options, results, nested lists and owned resources are still refused on an async edge. Tests in `meld-core/tests/p3_async_edges_548.rs` run the start and return adapters under wasmtime.

## [0.74.0] - 2026-12-03

### Added

- `--handle-table single` (`FuserConfig::handle_table`, #666): stream and future handles cross fused calls raw, as in 0.67.0, for a runtime that keeps one handle table for the whole fused module. The default, `per-instance`, still refuses them. Sync adapters and async edges pass the handle as one i32. The output carries the `pulseengine:async-edges` section with flags bit 0, even when there are no async edges, so a runtime with per-instance tables (kiln, gust) refuses it at load; the attestation records `handle_table: single`. An async edge now also carries a `borrow` of a resource the callee defines, converted with the callee's `[resource-rep]`.

### Changed

- The `pulseengine:async-edges` section is version 2: a `flags` uleb32 follows the version (bit 0 = single handle table; other bits reserved). The section is written whenever there are async edges or a flag is set. Readers of version 1 refuse it under the unknown-version rule; kiln and gale agreed the layout on #548.

### Fixed

- A component that imports a core module or a component is refused, naming the import. Fusion used to drop the import and every export built on it, at exit 0 (#731).
- An async call between fused components that wit-component routes through its shim (the `canon lower ... async` imported by the fixup module) is fused as an async edge (#666). meld looked for the lowering only in the calling module, missed it, and left the call to the legacy sync-to-async trampoline, which refused it or needed a `[waitable-set-poll]` import. `rust-lowered-send.wasm` from the test corpus now fuses.

- `--component` output lifts a bare (world-level) export with the `memory`, string encoding and `realloc` its source lift names (#486). The bare-export path added `memory` only with a post-return and never `realloc`, so an export taking a string or list was lifted with no options; meld refused its own output with "canonical option `memory` is required". The interface and bare paths now share one realloc resolver.
- The `--component` wrapper counts every type in the component's leading type, import and alias sections (those before its first core module or nested component). The old count skipped outer type aliases (`alias outer 0 ... (type)`), and lost its place after a `(sub resource)` type import that another type import followed. A lift could then name an earlier type. When that type had the same core signature, the output still validated, at exit 0: an export `func() -> u32` became `func() -> s32`. The count now reads the sections with wasmparser, and a section it cannot read is an error. A component whose export uses a type defined after an outer type alias also needs the parser to give that alias a type index. `meld-core/tests/component_replayed_type_count.rs` runs the fused components.
- `--emit-import-map` reports the memory that `waitable-set.wait` and `waitable-set.poll` write their event record to (#691). They name it as a bare field rather than in canonical options, so the map said `null`. The map's schema and `version` are unchanged. `meld-core/tests/import_map_513.rs` covers both, with a decoy memory placed first.
- The #666 refusal now also finds a `stream` or `future` whose type the callee imports, such as a WIT `use` of a type from another interface, including through a second `use` or inside a record. meld did not follow these types, so a sync call that carried one was fused and passed the sender's raw handle index, at exit 0. Type imports (`(import "t" (type (eq N)))`) are followed too. When meld cannot resolve part of a signature, it no longer assumes there is no stream or future. If any fused component has one, it refuses the call. Examples are a type from an instance the callee creates itself, and any type in a component with an outer type alias, which shifts meld's type numbering. This also refuses such a call when the type is an ordinary one, such as a record, if any fused component has a stream or future; it fused before. `meld-core/tests/stream_future_edge_666.rs` covers the three `use` cases and the unresolved types, with controls that still fuse.
- An `[async-lower]` call between fused components that reaches its `canon lower` through wit-component's shim and fixup modules is now an async edge (#680). wit-component takes that route whenever the lowering needs the caller's memory, for example for a result. meld looked for the lowering only on the calling module's own import, missed it, and generated the adapter for a sync caller, so the caller read the callee's result as its subtask status and nothing was written to its return pointer. When the callee had one `i32` result and some component imported `[waitable-set-poll]`, as wit-bindgen guests do, this validated at exit 0; otherwise a later check usually refused it. In the wit-bindgen fixture `simple-import-params-results`, three of five async calls were wired this way; all five are now edges. `rust-lowered-send` now fuses, and `rust-spawn-and-await` is refused for the types its call carries. A cross-component call whose import is named `[async-lower]...` but whose lowering meld cannot trace is now refused. `meld-core/tests/async_lower_shim_680.rs` runs both shim layouts (wit-component 0.243 and 0.263): `run()` gives status 2 and result 42, where it gave status 42 and no result before.
- A type alias to an outer component (`alias outer ... (type)`) declared directly in a component now takes a type index when parsed. It got none, so each later type index in that component resolved to the wrong type, and size queries answered for that type and called the answer exact. The alias itself is not resolved and counts as unknown. Such aliases inside instance types were already counted. No test fixture had one directly in a component; `an_outer_type_alias_keeps_its_type_index` in `parser.rs` covers it.

## [0.73.0] - 2026-11-28

### Changed

- A fused module records each input by file name only, in the attestation (`inputs[].artifact.name`) and in `component-provenance` (`component_id`) (#711). meld-cli passed the command-line path, so an absolute input path wrote the build machine's home or volume directory into every fused module unless `--reproducible` was set. The name is split on `/` and `\` on every host; `--reproducible` still records `component-{i}`.
- The `resource_floats_opaque.wasm` test fixture no longer carries a local build path: its DWARF sections are removed (11.9 MB to 242 KB), and three panic-location strings are overwritten with a neutral path of the same length. `rivet.yaml` names the kiln and synth externals by sibling path (`../kiln`, `../synth`) instead of an absolute local path.
- The attestation section is written in wsc-attestation 0.13's `TransformationAttestation` schema with `transformation_type: "fusion"` (#709). It records every field the previous schema recorded: the fusion parameters under `tool.parameters`, the fusion metadata under `metadata`, and each input's `module_count` under `metadata.inputs`, in input order. It is built as a conversion of one record, so the two schemas cannot drift apart; the old optional wsc path dropped `profile`, `reproducible`, `pack_rebase`, `share_stack`, `domains` and the module counts, and called the transformation `composition`. The section name and `output.hash` are unchanged; the attestation bytes of every output change. Building meld-core without its default `attestation` feature still writes meld's own schema.
- `release.yml` uploads into the release for the tag by listing all releases, drafts included, and creates a draft when none exists; it no longer publishes a release itself (#706). For v0.70.0 and v0.72.0 its by-tag lookup missed the maintainer's draft and it published a second release before the assets were verified.
- meld no longer adds `pulseengine:async` imports for P3 stream and future built-ins (#693, ADR-10 section 6). No fused code called them: core modules reach those built-ins through their own producer-named imports. A host still had to bind all of them; kiln 0.7.3 listed 7 of them among the unresolved imports when it refused relay's falcon cascade. On the test corpus 9 of 61 fused outputs carried them (up to 6 each); now none do. The import map loses those entries; its schema and `version` are unchanged. An input module that imports `pulseengine:async` itself keeps that import.

### Fixed

- `--component` output exports the lifted function when the source component aliases a function from an imported instance before its first core module (#485). The wrapper replays those aliases but numbered its own functions from 0, so the export named the imported function one slot below the lift; the output validated, and wasmtime refused it ("component export `run` is a reexport of an imported function which is not implemented").

## [0.72.0] - 2026-11-27

### Added

- CI job `meld.wasm component`: builds meld-cli for wasm32-wasip2 and runs it under wasmtime 41. meld.wasm fuses five wit-bindgen fixtures and itself with `--reproducible`, and each output must equal native meld's byte for byte. Two planted controls (different inputs; one flipped byte) must compare unequal, and exit codes must match native (0 / 2 / 1). meld.wasm is uploaded as a build artifact.
- `meld docs ci`: how to call meld in CI. It covers pinning meld through a varve layer (`varve which meld` names the layer and manifest digest), `--reproducible` with an explicit `--memory`, checking that two fusions are byte-identical, checking the attestation with `wsc verify-chain`, running `meld.wasm` under wasmtime, and running the result on kiln 0.9.0 or later.
- Releases carry `meld-<tag>-wasm32-wasip2.wasm`, meld built as a WASI 0.2 component (#697). It is smoke-tested under wasmtime 41 (`--version` must print the tag), listed in the cosign-signed `SHA256SUMS.txt`, covered by the SLSA provenance, and required by the release-assets gate.

### Changed

- The attestation's `output.hash` now covers every byte of the output except the attestation section itself (#699, sigil#396). Before, it covered the module without `component-provenance` and `meld.signature-manifest` as well, so `wsc verify-chain` could not bind a meld output and nothing bound the two sections that kiln, scry and hosts read. meld now builds provenance and the signature manifest first, hashes the module with them, and appends one `wsc.transformation.attestation` section last. Removing that section gives back exactly the hashed bytes, which is how wsc recomputes the hash. This changes `output.hash`, `output.size` and the attestation bytes of every output. Provenance's `fused_module_sha256` is unchanged and still covers the module without meld's metadata sections.

### Fixed

- `component-provenance` no longer depends on the host word size. A fully synthetic function's sentinel index was formatted as `usize`, so meld.wasm wrote `component-4294967295` where native meld writes `component-18446744073709551615`, and `--reproducible` gave different bytes on 32- and 64-bit hosts. It is now always the `u64::MAX` form; 64-bit output is byte-identical to v0.71.0.

## [0.71.0] - 2026-11-27

### Security

- wasmtime, wasmtime-wasi and the dev-only wasmtime-environ oracle move from 50.0.2 to 50.0.3, fixing RUSTSEC-2026-0587 (WASI filesystem sandbox escape on Windows through a drive-prefixed path component). All three are dev-dependencies of meld-core; the shipped `meld` binary does not link wasmtime (`cargo tree -p meld-cli -e normal` has no wasmtime crate). `cargo audit` now reports 0 vulnerabilities.
- url 2.5.8 → 2.5.9 for RUSTSEC-2026-0592 (stack overflow in `Url::origin()` on nested `blob:` URLs), lockfile only. url reaches meld only through the dev-dependency wasmtime-wasi; the shipped binary does not link it (`cargo tree -i url -e normal` is empty).

### Added

- ADR-10 step 3, increments 1 and 2 (#548): an async-lower call between fused components is now fused as an async edge instead of being refused. The caller's `[async-lower]` import stays an import. meld adds a start adapter and a return adapter and exports them, with the callee's `[callback]`, as `pulseengine:async-edge/<i>/{start,callback,return}`. It describes each edge in a new `pulseengine:async-edges` custom section (v1, LEB128 version first, layout agreed with kiln on #548), which sits inside the bytes the attestation and provenance hashes cover. New flags `--async-subtasks`, `--async-waitable-sets` and `--async-events` (defaults 8, 4, 16; 0 is refused) set the capacities in the section header. Strings (UTF-8 on both sides) and lists of primitives are copied between the two components' memories with each side's realloc. Scope: interface functions whose parameters take at most four flat values and that return at most one value, where every value is a primitive, a string or a list of primitives, in one `--domain`, lifted with `async` and a callback. Other edges are still refused, citing #548. The runtime side is kiln SR-84; wasmtime cannot run these edges.
- `--emit-import-map` entries for canonical built-ins carry a `builtin` object: `kind` (the producer-name family, e.g. `stream-write`), `element` (`{size, align}` of the stream or future element type, Canonical ABI) and `async`. Their `memory`, `realloc` and `encoding` now come from the built-in's own canonical options instead of `unknown` (#662). The map stays version 2; the field is additive.

### Changed

- Dependencies: gimli 0.33 → 0.34, thiserror 1 → 2, ordeal 0.22.1 → 0.37.0; clap 4.6.8 and serde_json 1.0.154 in tools/spec-sync. gimli 0.34 refuses a range or location list of offset pairs when the unit's `low_pc` is the constant 0, which is every wasm CU. meld's rewritten `DW_AT_ranges` and `DW_AT_location` lists now start with an explicit base-address entry equal to the output CU base, so the write succeeds instead of meld stripping all DWARF from a multi-source fusion.
- `cm_wast_ratchet` now fails on any meld-invalid, fused-invalid, panic or invalid-fused fuse row, and any no-trap, trap or wrong: exec row, whatever the checked-in baseline says, also under `MELD_BLESS=1`. So meld-invalid 0 and no-trap 0 can no longer be blessed back in. It runs in the required Test check (`cargo test --all`). `planted_bug_rows_fail_the_guard` is the negative control: a planted no-trap row fails the guard.
- Runtime floor for components built with Rust 1.100: **wasmtime 46.0.0 or later** (owner decision 2026-11-21, fleet-wide). Rust 1.100's std makes every wasip2 component import `wasi:cli/exit@0.2.12` `exit-with-code`, hello-world included, and wasmtime 45.0.0 and older refuse such a component at instantiation (measured in ordeal#309; the wasmtime 41.0.0 CLI reports "instance export `exit-with-code` has the wrong type"). Fusion keeps that import: `meld-core/tests/wasip2_exit_import_1100.rs` fuses a Rust 1.100 fixture, checks that the output still imports `exit-with-code`, and runs it under wasmtime 50.0.3 with the original's stdout and exit code 7. meld's own wasmtime uses are above the floor: the dev-only test oracles at 50.0.3, and the fixtures CLI at 49.0.2.
- CI builds with exact Rust 1.100.0 instead of floating `stable`. Every `dtolnay/rust-toolchain` step names `toolchain: 1.100.0` on a SHA-pinned action, and the four `actions-rs/toolchain` steps (archived upstream) are replaced. The fuzz job stays on nightly, which `cargo fuzz` requires.

### Removed

- No x86_64-apple-darwin (Intel macOS) assets or wheels from this release on. Intel Mac users: build from source. The npm launcher reports darwin/x64 as an unsupported platform (owner decision 2026-11-20, fleet-wide).

### Fixed

- `--exports world` refused every async guest that `--exports all` fuses: it treated a canonical built-in import (`[task-return]`, `[subtask-cancel]`, `[waitable-set-poll]`, ...) as an untraced canon lower (#684). The memory and realloc each such built-in names are now kept. That exposed a silent drop: an async-lifted world function was exported under its bare name and its `[callback][async-lift]` export removed, so an embedder would call it as a sync function. It is now exported as `[async-lift]<name>` with its callback, or `[async-lift-stackful]<name>` (SR-100 amended). `meld-core/tests/exports_world_463.rs` covers both halves.
- `--emit-import-map` gave a canonical built-in imported from an interface (`[export]<iface>`, not `$root`) the entry-level `kind` `"function"`, because the kind was guessed from the name prefix. An entry with a `builtin` object now always says `"p3-builtin"`; the map stays version 2. `meld-cli/tests/import_map_schema_692.rs` pins the map's JSON spellings against a golden file (#692).
- The #662 fix did not find the shim table in components built by wit-component 0.263, which passes the fixup module its actual, shim and main arguments separately and folds the start in. meld now follows that shape too (#687).
- `stream.read`/`stream.write`/`future.read`/`future.write` routed through wit-component's indirect-call shim were refused since 0.68 (#558), because the fixup module imports them as `"" "<n>"` (or `"actual" "<n>"`), a name no host can serve (#662). meld now recovers the producer name from the component: the fixup is instantiated with the shim module's `$imports` table, and the real module imports the shim's export `"<n>"` under the producer name (`[async-lower][stream-write-0]get`). The built-in is emitted under that name when it names the same built-in family as the wired canonical function, otherwise the #558 refusal stands. The reporter's component fuses again under `--memory multi` and `--memory shared`. `meld-core/tests/stream_builtin_names_662.rs` covers it, with a misnamed variant that stays refused.
- A `stream` or `future` handle crossing a fused cross-component call was passed as the sender's table index; the Canonical ABI transfers it into the receiver's table under a new index, so the receiver's built-ins named the wrong handle, at exit 0 (#666). meld now refuses a fused call whose signature, read from the callee's `canon lift` type, carries a stream or future anywhere (params, results, nested composite types), until per-type copy adapters exist (ADR-10 step 6). `meld-core/tests/stream_future_edge_666.rs` covers a stream returned by a world-level function and a future passed to an interface function, with a scalar control (fuses, `run()` = 42).
- A core import wired to a canonical built-in that meld cannot name (stream, future and error-context built-ins) kept the module's own field name, and when that name was another built-in's producer name the host and the import dedup bound it as that built-in: in the #552 fixture `stream.drop-readable` and `waitable-set.drop` reached the single import `$root::[waitable-set-drop]`, at exit 0. meld now refuses an import whose own field name names a different built-in family than the one wired to it, when it has no producer name to rename it to (built-ins it can name are still renamed, #547). `meld-core/tests/builtin_binding_552.rs` covers the swapped fixture and a matching control (two imports kept).
- Under `--memory shared`, the per-instance P3 built-ins (streams, futures, waitable sets, task and subtask built-ins) of different components were merged into one import, so a host could not tell which instance or element type a call was for; exit 0, output valid (#665). meld now refuses two or more components that use them under `--memory shared`, as ADR-9 already does for the cooperative-thread built-ins; one such component still fuses. `meld-core/tests/shared_memory_p3_builtins_665.rs` covers the refusal (with and without `--address-rebase`), the single-component case, and `--memory multi` as the control (one import per component).
- A cross-component callee was matched by its core export name (`iface#f`) even when the component's `canon lift` names a different core function, such as wasm32-wasip3's `hook0` task-hook wrapper. The fused call skipped the wrapper: in the #565 fixture `go()` returned 3 where the lift gives 1003, at exit 0. meld now refuses a cross-component site whose core function no `canon lift` of the callee reaches (compared by module and function index). `meld-core/tests/lift_core_func_565.rs` covers it, with a control whose lift names the raw export (fuses, `go()` = 3). No upstream component-model ratchet row changes.
- A callee export lifted with `canon lift ... async` from a plainly named core export (no `[async-lift]` prefix) was wired as a direct call, so a sync caller received the callback status code (0) as its result at exit 0 instead of the value passed to task.return (#664). meld still picks the adapter from the export name, so it now refuses any adapter site where the `canon lift` options and the name disagree, in both directions: plain name with `async`, and `[async-lift]` name without it. `meld-core/tests/async_lift_option_664.rs` covers both, with an agreeing fixture as the control (fuses, `go()` returns 107). Upstream `test/async/zero-length.wast` component 7, which fused before, is now refused.
- A sync caller fused to an `[async-lift]` callee got the result 0 at exit 0 when the callee's first core module was not the one importing `[task-return]f`, for example when a memory-only module came first (#663). The task.return shim name was recovered from module 0 only, and with no match the adapter returned zeros. Every core module is now searched, and an async adapter that still finds no shim for a call with a result refuses at fuse time. A callee that imports task.return under another name (`task.return` rather than `[task-return]f`) is refused rather than answered with 0.
- Six upstream component-model components that meld fused into an invalid module, and then refused (meld-invalid), now fuse and validate: meld-invalid 6 → 0, the v0.71.0 bet 3 target. Three were in linking/unit.wast (lines 179, 1230, 1318). When two modules of one component exported the same name, the collision suffix `name$<component>` was taken twice; the second now gets the module index, then a counter. Three were async/empty-wait, zero-length and switch-to-ready-callback. Their start wrapper, which calls every input start function, kept pre-shift indices after the P3 import shift prepended the `pulseengine:async` stream built-ins, so it called those imports instead. It is now rebuilt after the shift. The library's refusal of its own invalid output (SR-114) is now tested with a component built to be invalid, since empty-wait was its last real reproducer.
- A cross-memory adapter now checks pointer alignment as the Canonical ABI requires ("unaligned pointer"). A `realloc` result must be aligned to the alignment it was asked for, and a non-string list now asks for its element's alignment instead of 1, so a `list<u32>` copy requests 4. The callee's return-area pointer and the caller's retptr must be aligned to the results tuple, and the caller's spilled-params pointer to the params tuple. Upstream component-model WAST execution baseline: no-trap 9 → 0 and pass 36 → 41 (alignment.wast lines 27, 52, 82 and 111, realloc.wast line 94). The other 4 no-trap rows (strings.wast lines 69, 85, 101 and 135) were not meld's to raise. Each expects a trap when the host lifts an exported string result, and meld's core-module output leaves that outer boundary to the embedder. The harness already classified `assert_return` on those exports as `unsupported`, so it now classifies their `assert_trap` the same way.
- Under `--memory shared`, a call that passes or returns a string or list now calls the callee's `realloc` and copies within the one memory, as the Canonical ABI and `--memory multi` do. Before, the callee received the caller's own buffer, and an out-of-bounds realloc result was never seen (#622, owner decision 2026-11-20). A latin1+utf16 string copied this way is now deflated as across memories (#601), and the shapes `--memory multi` refuses under #582 are refused under shared too. Five differential rows that were refused under shared now run and give a wrong answer. In each, both components' bump allocators start at address 1024 in the one memory, so the callee's buffer aliases caller data, and moving the callee heap makes the row match. That is the general limit of `--memory shared` without address rebasing, now visible in the ledger.
- A string that is not valid in its declared encoding (a lone UTF-16 surrogate, or invalid, truncated or overlong UTF-8) is now a trap when it crosses a fused boundary, as `load_string_from_range` in the Canonical ABI specifies and wasmtime does. meld used to substitute U+FFFD and return a value, and LS-P-16, LS-P-19 and LS-P-20 wrongly said the spec required that. A variant whose type is imported with an `(eq N)` bound now gets its case-index check (meld resolved the import to nothing and skipped it). A string or list pointer returned in a return area is now checked for alignment and bounds, as `load_string_from_range` and `load_list_from_range` do. Bounds checks probe the last byte instead of reading `memory.size`, so they hold for `--memory-page-size 1`. A same-encoding string (copied unchanged, or passed through under `--memory shared`) is now decoded and discarded at the boundary, so invalid bytes trap there too. Differential ledger: accepts-invalid 29 → 1, 28 rows → match-trap. The remaining row is #622.
- A UTF-16 string copied between two memories (`--memory multi`) moved one byte per code unit instead of two, so its second half arrived as zeros at exit 0 (#598). The copy now sizes UTF-16 strings at two bytes per unit, top level and nested in lists, records and variant payloads, and asks `cabi_realloc` for 2-byte alignment. Differential ledger: wrong 20 → 2, accepts-invalid 30 → 29.

### Falsified

- v0.71.0 bet 3's pass target (upstream component-model WAST, 36 → at least 150 passing) was falsified at planning. The 266 commands not executed today come from 83 fused modules whose imports are Canonical ABI async, stream, future and thread builtins. Executing them needs a component runtime, not a test harness (#638). The target moves to v0.72 with P3. Bet 3 keeps meld-invalid 6 → 0, no-trap 9 → 0 and the required check.

## [0.70.0] - 2026-11-19

### Security

- Self-hosted CI runners are chosen only through the fail-closed same-repo form. A PR whose fork head was deleted (null `head.repo`) no longer reaches them (#628). `scripts/check-selfhosted-fork-guard.rs` runs in the required Format check, with a planted plain self-hosted job as its negative control.

### Fixed

Canonical ABI checks the fused adapters skipped, found by the 297-fixture differential (SR-122). Each fix moved ledger rows to `match` or `match-trap`, and no row left `match`.

- A `realloc` that answers a 0-byte request with 0 no longer traps; only a 0 result for a nonzero request does (#621, SR-125). This covers every transcoder.
- Flat `bool`, `u8`, `u16`, `s8`, `s16` and `flags` params are normalised as `lift_flat` does (#619, SR-126).
- A call whose types cannot carry a string fuses without the string transcoder, whatever the `string-encoding` options say (#620, SR-127). Before, a char-only call between a utf8 and a utf16 component produced an invalid module.
- A cross-encoding call that passes strings in a shape the transcoder does not handle is refused instead of handing the callee the caller's pointers (#600, #603, SR-128). That covers `list<string>`, a string inside a record, a second string, and a spilled params area.
- An out-of-range variant, enum, option or result case index in flat params traps (#586, SR-129).
- An invalid `char` or case index in a callee's returned area traps (#599, SR-130).
- An invalid `char` or case index in a list element, or in the params area, traps before the call (#599, SR-131).
- A misaligned or out-of-bounds list or string pointer traps before any copy (#599, SR-132). Upstream `alignment.wast` lines 139, 171 and 173 now pass.
- A `bool` or `flags` value held in memory is normalised under `--memory multi`. Under `--memory shared` the adapter does not write into the caller's bytes; a malformed value traps instead, which is stricter than the spec (#599, SR-133).

### Changed

- Hosted CI jobs are pinned to `ubuntu-24.04` (#627).
- The scry and witness gate checkouts are pinned to commit SHAs, and the covalent toolchain layer is 2026.11.16, which carries loom 1.5.4 (#632, #633).
- wasmtime 50.0.2 (#624); gimli 0.33, sha2 0.11 and criterion 0.8 (#630).

### API

- `parser::FlatParamLift` gains `Discriminant`, `List` and `String`. The new `parser::MemCheck` and `parser::ParamCheck` describe value checks in memory. An exhaustive `match` on `FlatParamLift` must add the new arms (0.x minor).
- `resolver::AdapterRequirements` gains `carries_no_string`, `result_memory_checks` and `param_value_checks`.
- `ParsedComponent` gains `may_carry_string`, `result_memory_checks` and `param_value_checks`.

## [0.69.0] - 2026-11-13

### Fixed

- An adapter traps on an invalid `char` a caller passes in flat params, as the Canonical ABI's lift does (#586, SR-121). Before, the value crossed the boundary.
- `--component` keeps types a component uses from an imported interface named, and lifts spilled params (#476, SR-123). Before, the wrapper lost the type (`get_type_definition` returned `None` for an instance-export alias) and could not lift >16 flat params.
- `--component` exports the types an exported interface defines under their WIT names, and keeps enums as enums instead of variants (#605 in part, SR-124). Fusing relay's split/estimator/control with `--memory multi` matches the wac composition on all 6 calls. Still open on #605: `use`d types are not re-exported in the exported instance type, and `--memory shared --rebase` on that fuse cannot reach the callee's realloc.

### Added

- A Canonical ABI differential test: 297 fixtures, each run unfused on wasmtime and fused by meld under `--memory multi` and `--memory shared`, with every outcome pinned in `meld-core/tests/fixtures/abi_diff/outcomes.tsv` (SR-122). The ledger records the known wrong answers (#597..#603) so a fix or a regression shows as a diff. `MELD_BLESS=1` re-blesses.
- The Rocq proofs are kernel-checked with coqchk in CI, and every trust escape (Axiom, Admitted, `external_body`, `assume`, positivity bypass) in the Rocq and Verus trees is listed in a ledger the tests compare against (SR-120).

### Changed

- The Mythos gate passes on a complete NO FINDINGS verdict for the head commit (#595).
- The LS-N verification gate fails closed and blocks merges (#608): a cargo error, a scenario with no `ls_<id>_` test outside the `safety/stpa/ls-missing-tests.txt` ledger, a stale ledger line, or zero checked scenarios each fail it; `implemented` and `verified` scenarios are checked as well as `approved`.
- Release darwin targets build on macos-15; GitHub retired macos-14 (#592).

### API

- `ParsedComponent` (public fields, no `Default`) gains `enum_types`; code that builds one with a struct literal must set it (0.x minor).

## [0.68.0] - 2026-11-12

### Added

- The attestation names the varve toolchain layer meld ran from (SR-116).
  - Under a varve shim, the `tool` object gains `toolchain` (`VARVE_LAYER`) and `toolchain_manifest_digest` (`VARVE_LAYER_MANIFEST_DIGEST`). These are the same field names wsc-attestation 0.12 uses.
  - Outside varve, or when the values are empty, the keys are absent.
  - Under `--reproducible` they are always absent, so the output bytes don't depend on the environment.
- The reference-suite assertions now run on the fused output (SR-118).
  - The ratchet replays each WAST command in order on wasmtime and compares the outcome with `tests/spec/component-model-exec-baseline.tsv`.
  - Covered: scalar values, on exports the fused core module keeps.
  - On main it records 25 passes, 15 missing validation traps (#586), and the #582 trap.
- The upstream Component Model reference tests are now a fusion oracle (#562, SR-113).
  - `tests/spec/component-model/` vendors upstream `test/` at c818a1925e (78 WASTs), with its licence and a SHA-256 list. `MODULE.bazel` pins the same commit; it was deb0b0ac35, which predates the async and re-entrance tests.
  - `meld-core/tests/cm_wast_ratchet.rs` fuses each of the 859 components on its own and compares the outcome with `tests/spec/component-model-fuse-baseline.tsv`. A difference in either direction fails the test.
  - Every component in `assert_invalid`/`assert_malformed` is refused.
  - `MELD_CM_WAST_OUT=<dir>` writes the inputs, the fused modules and a manifest. kiln uses the manifest to run the WAST assertions on fused output.
- The baseline records 13 components that meld fuses into invalid output: 10 under #545, 3 under #492. The CLI's default validation refuses all 13 (exit 1).

### Changed
- **P3 async calls meld cannot fuse are refused at fuse time instead of exiting
  0 (SR-111, ADR-10, #548, #557, #558).** Maintainer decision until the ADR-10
  adapters land:
  - **#548:** a caller that lowers with the async option (`[async-lower]f`)
    and whose callee is another fused component is refused. The error names
    the caller import, the callee export, #548 and ADR-10.
  - **#557:** an async lowering left to the host keeps the producer's
    `[async-lower]` prefix. v0.67.0 emitted it as plain `f` with the async core
    type, so a host would bind it as a sync call.
  - **#558:** `stream.read`/`write` and `future.read`/`write` reached through
    wit-component's shim, which meld cannot name, are refused, naming the
    built-in. v0.67.0 emitted them under the shim-internal `actual::N`, which
    no host serves. Ones the module imports under their producer name still
    pass through.

  Corpus effect (`--memory multi`, against the v0.67.0 release):
  - of 906 single-component inputs, 506 fuse byte-identically;
  - 28 change only in import names (the `[async-lower]` prefix);
  - 157 are newly refused, all citing #558.

  - **#548, by the async option (SR-112).** An async lowering is recognised
    from its `canon lower` options, not from the `[async-lower]` text in the
    core import name. The wasmtime and component-model test producers name
    the import plainly, and 23 corpus inputs had such an edge wired straight to
    a sibling's `[async-lift]` export at exit 0 (also on v0.67.0). They are now
    refused, citing #548.
  - **#560:** an async lowering of a world-level func import that would be left
    to the host as `(import "f" "")` with the async core type is refused, until
    its host-side name is settled under ADR-10.

  Every P3 caller/callee pair in the corpus is now refused (43), and all 42
  non-P3 pairs fuse byte-identically. kiln already refused all of these modules
  at load (E21A0). The #545 validation tests now use `reentrance-m6.wasm`,
  because `empty-wait.wasm` is refused before validation runs.

  In the reference-suite baseline (SR-113), 10 async rows now refuse citing #548:
  - 4 that fused: `cross-abi-calls` 0, `deadlock` 0, `dtor-context-is-zero` 2 and `sync-streams` 0;
  - 3 that fused into invalid output (`partial-stream-copies` 0, `reentrance` 13 and 15), which leaves 10 such rows;
  - 3 refusals that cited #390.

- `--reproducible` is now byte-reproducible in builds with meld-core's optional `attestation` (wsc) feature. Release builds don't use this feature. Before, the attestation's parameters were written in per-process hash order, so the output differed on every run.
- The fuzz smoke job fails on a crash (#562). Before, it was `continue-on-error`. Only the #168 runner build flake is excused, matched by its exact log signature.
- The library refuses its own invalid output, as the CLI already did (#545, SR-114).
  - Before, `Fuser::fuse` and `Fuser::fuse_with_stats` returned output that fails validation as `Ok`.
  - Now they return `Error::InvalidOutput`. Set `FuserConfig::validate_output = false` (the CLI's `--no-validate`) to get the bytes unchecked.
  - `meld_core::validate_output` is the one validation predicate, and the CLI uses it rather than keeping its own copy.
  - In the reference-suite baseline the 13 rows above are now `meld-invalid`, and `fused-invalid` is 0.
  - The adapter defects behind them are still open on #545 and #492.
- Cross-encoding calls that return a string or list now fuse and run correctly (#545, SR-115).
  - Before, meld built an adapter the caller couldn't call. It used the callee's core type and transcoded only the parameters.
  - The adapter now transcodes the parameters, calls the callee, and transcodes the result back from the callee's return area into the caller's memory and encoding.
  - It reuses the async adapters' emitters for each direction.
  - Covered pairs: utf16→utf8, utf8→utf16, latin1+utf16→utf8, and `list<string>`.
  - In the reference-suite baseline, the 4 `values/transcode.wast` rows are now `fused`. A wasmtime test checks that each returns its expected value.
- A latin1+utf16 string sent to a latin1+utf16 component in another memory is now deflated, not copied unchanged (#582, SR-117).
  - Following the Canonical ABI, a utf16-tagged string that fits latin1 now arrives as latin1.
  - Before, the bytes were copied unchanged. Upstream `values/transcode.wast` component 3 fused to a valid module whose callee trapped: a silent wrong answer.
  - This now covers top-level string parameters and a single string result.
  - Other latin1+utf16 shapes that carry a string are refused, citing #582: nested strings, params areas, and async calls.
- A change to a meld-core function that a Rocq proof extract models now fails Test until the extract is re-checked (#580, SR-119).
  - `proofs/rust_verified/extract-pins.tsv` maps each public extract function to the meld-core function(s) it models, with the sha256 of each one's text.
  - `meld-core/tests/proof_extract_pins_580.rs` fails on a changed, missing or duplicated pinned function, an unpinned extract function, or a pin naming no extract function. `MELD_BLESS=1` re-blesses.
  - Limit: a change inside a helper the pinned function calls is not seen.
- CI: every tag-pinned GitHub Action is pinned to a commit SHA, with the tag as a comment (#541). `dtolnay/rust-toolchain@stable`/`@nightly` and `taiki-e/install-action@cargo-llvm-cov` stay branch refs.
- CI: a failed `cargo-deny` install fails the LS-N gate instead of passing silently (#571).
- CI: temper's gate-probe runs report-only, pinned to temper 308848d1.
- ADR-10 (P3 async calls between fused components, #548) is accepted. This release ships its interim step: refuse at fuse time.

### Security
- Test-only: the wasmtime family goes 50.0.0 -> 50.0.1 and fastrand 2.4.0 -> 2.5.0 (RUSTSEC-2026-0420, -0422, -0423, -0424). wasmtime is a meld-core dev-dependency used by the test oracles; no meld binary links it.

## [0.67.0] - 2026-11-04

### Added
- **P3 cooperative threads pass through to the host (SR-110, ADR-9, #547).**
  The nine built-ins (`thread.new-indirect`, `.index`, `.yield`, `.suspend`,
  `.resume-later`, `.suspend-then-resume`, `.yield-then-resume`,
  `.suspend-then-promote`, `.yield-then-promote`) become core imports of the
  fused module under the names and types the producers emit (`$root`,
  `[thread-new-indirect-v0]` `(i32 i32) -> i32`, `[thread-index]` `() -> i32`,
  and so on; identical to the table in kiln#620). meld does not lower them: the
  host implements them. The funcref table that `thread.new-indirect`'s `fn_idx`
  indexes is exported as `__meld_thread_table`, recorded on the new-indirect
  entry of `--emit-import-map` (`thread_table`) and in the attestation
  (`metadata.thread_table`, absent when no thread is created). Two different
  start-function tables are refused. The parser now enables `CM_THREADING`
  and nothing else for this. On the 504-component P3 corpus (`--memory multi`,
  vs origin/main): the 333 components that fused still do, byte-identical, none
  that fused is refused, and 48 that were refused for threading now fuse and
  validate; 19 stay refused for another named reason. Shared memories,
  `thread.spawn-*` and `thread.available-parallelism` stay refused (ADR-9).
  The host must strip a `$N` suffix from a second component's import under
  `--memory multi`, as for every other built-in, and must take the owning
  component of each thread import from the import map's `component` field (the
  suffix alone does not identify it). `--memory shared` refuses a fusion in
  which more than one component uses a cooperative-thread built-in (other than
  `thread.yield`), because the shared fusion merges them into one host import
  and loses the instance each call comes from. `--component` output still
  refuses host built-ins.

### Changed
- **Unmodelled canonical built-ins are an error, not a logged placeholder
  (#547).** `CanonicalEntry::Unsupported` is deleted; `thread.spawn-*`,
  `thread.available-parallelism`, `stream.forward`/`future.forward`,
  `context.get`/`context.set` with a non-zero slot or non-i32 type, and any
  built-in a later wasmparser adds now fail the parse naming the built-in.
  Opening the threading gate made the placeholder a silent pass-through hazard.
  No component on the corpus that fused before is refused by this.
- **The `pulseengine:async` `thread_new` / `thread_switch_to` / `thread_yield`
  / `thread_exit` host intrinsics are retired (#547).** No producer emits them
  and nothing consumed them; cooperative threads use the producer ABI above.
- **wasmparser / wasm-encoder 0.246 -> 0.263 (#546).** This is the
  prerequisite for P3 cooperative threads. The old decoder read some current
  thread built-ins as different ones, for example `thread.suspend-then-resume`
  as `thread.resume-later`. Fused output is byte-identical on every fixture and
  on the 504-component P3 corpus. One input class changes, from silent to loud:
  a `thread.yield`, `waitable-set.wait` or `waitable-set.poll` with the legacy
  `cancellable` byte set is now refused at parse (component-model#716 removed
  it). meld 0.66.0 accepted it and dropped the flag.
- **Threaded inputs are refused (SR-108, ADR-9).** A core module that defines
  or imports a `shared` memory is now refused with an error citing ADR-9.
  wasi-threads (P1) and shared-everything threads are out of scope: the fused
  module assumes one thread (a shadow stack per module, adapters that are not
  reentrant, fixed placement). meld 0.66.0 fused a wasi-threads component at
  exit 0. P3 cooperative threads are in scope for kiln and are supported by
  pass-through (see Added, SR-110). Plain P3 async is unaffected.
- **Output is validated by default under every memory strategy (SR-109,
  #545).** Validation used to be implied only by `--memory shared`. Under
  `--memory multi`, 11 of 504 P3 corpus components fused at exit 0 into a
  module that fails validation, the defects in meld's own adapters. meld now
  validates before writing under every strategy and refuses instead of writing
  an invalid module. `--no-validate` opts out. On the same corpus no previously
  valid output is refused.

### Fixed
- **A built-in reached through an alias chain was named after the core module's
  own import (#547).** A non-lower canonical built-in (`thread.*`, `context.*`,
  `waitable*`, `subtask.*`, `backpressure.*`, `task.*`) wired into a core module
  through bag -> `alias core export` -> bag kept the module's import name; if
  that was another built-in's name, the host bound the wrong one (a
  `thread.yield` imported as `[thread-index]`, a `context.get` as
  `[waitable-set-new]`). The chain is now followed to its end. No corpus
  output changed.
- **zstd advisories removed from the dependency graph.** wasmtime's default
  `cache` feature pulled `wasmtime-internal-cache` -> zstd 0.13 / zstd-safe 7 /
  zstd-sys 2.0 (RUSTSEC-2026-0391, -0398, -0403, -0410, plus a run of unsound
  advisories), with no fix reachable on that line. meld never configures a
  module cache, so the (dev-only) wasmtime dependency now takes
  `default-features = false` and wasmtime 50.0.0's full default feature set
  minus `cache`; zstd is gone from `Cargo.lock`. tokio is bumped to 1.54.1
  (RUSTSEC-2026-0384) and crossbeam-epoch to 0.9.21 (RUSTSEC-2026-0204).

## [0.66.0] - 2026-10-29

### Added
- **`--memory-page-size 1` declares packed memories at their byte extent
  (SR-107, #530).** With `--pack-rebase` (or `--share-stack`), each packed
  memory (one per `--domain`, or the single shared memory) is declared with the
  custom-page-sizes proposal's `(pagesize 1)` and `minimum == maximum ==` the
  packed total in bytes (the placements' strides, including the pack guard),
  instead of being rounded up to whole 64 KiB pages. The default, `65536`,
  leaves the fused code and memories unchanged (for `--domain` the attestation
  gains the placement entries below). Opt-in because a `(pagesize 1)` module does
  not load in a runtime without custom-page-sizes. Refused (exit 2 on the CLI)
  for other values, without `--memory shared --pack-rebase`, and with
  `--component`; refused for an imported shared memory. Fusion fails, naming the function, if the
  output has `memory.size` or `memory.grow` on a byte-sized memory, or a data
  segment that does not fit the extent. Recorded in the attestation when not
  the default; `--explain` shows each memory with its unit. Also refused with
  resource re-exporters, whose handle tables are allocated in pages.

### Fixed
- **`--domain` now reports every domain's placements (#530).** The placement
  records in `--explain` and in the attestation came from the first domain's
  plan only, so the modules of every other domain were placed but missing from
  the record. The fused bytes are unchanged; an attested `--domain` build now
  lists every domain's entries, each with the `memory` it was placed in
  (omitted when 0, so single-memory records are unchanged): every domain's
  bases start at 0 in its own memory, and without the index two domains'
  entries read as an overlap.

## [0.65.1] - 2026-10-22

### Added
- **`pip install meld-cli` and `npm install @pulseengine/meld` (#442).**
  Platform wheels and npm packages repack the cosign-signed release binaries
  (byte-identical to the release tarballs, checked against `SHA256SUMS.txt`
  before packing) and put `meld` on PATH; nothing is downloaded at install
  time. Publishing runs only after a release is published, never from a
  draft, using trusted publishing (OIDC) with attestations. Until the
  maintainer switches it live, PyPI publishes to TestPyPI and npm runs as a
  dry run.

### Fixed
- **The adapter allocates with the caller's own memory and realloc, wherever
  they are defined (SR-106, #515).** When a component's `cabi_realloc` lived
  in a different core module from the code calling an adapted import, or the
  canon lower named another module's memory, the copy of a string or list
  into the caller was skipped and the caller read its own memory at the
  callee's address, at exit 0. Memory and realloc now come together from the
  canon lower (or lift) the module actually imports, traced through
  instantiation arguments and aliases. A copy whose allocator or memory
  cannot be resolved, or whose imports name conflicting ones, is an error
  instead of a skipped copy. Calls that copy nothing are unaffected, and the
  wit-bindgen corpus fuses byte-identically.

## [0.65.0] - 2026-10-22

### Added
- **`--emit-import-map` states each import's memory, realloc, string encoding
  and owning component (SR-105, #513).** A host implementing a fused
  module's imports can now see, per function import, the memory its pointer
  arguments refer to and the allocator for list and string results (fused
  index and export name), resolved from that import's own lower, plus the
  string encoding; resource intrinsics also name their resource and `[dtor]`
  export. `null` means the lower has no such option; `{"unknown": ...}` means
  it could not be traced. The map gains `"version": 2`; existing fields are
  unchanged. Requested by @o-murphy.

### Fixed
- **Nested lists and strings inside option, result and variant values are
  deep-copied across memories (SR-104, #512).** A `list<string>` behind an
  option, result or variant had its pointer array copied to the other
  component but not the strings it points to, so the receiver read its own
  memory at the other component's addresses: empty or garbage strings, or a
  trap, at exit 0. This affected results and arguments under `--memory
  multi` (reported for `option<record{..., tags: list<string>}>`). A call with
  both plain and optional pointer arguments also skipped copying the optional
  one. Reported by @o-murphy.
- **A re-exported adapted import reaches the adapter from every importer
  (SR-103, #504).** When one core module re-exported an import that crosses
  a component boundary through an adapter, and another module imported that
  re-export, the second module's resolution was copied before adapter wiring
  and never updated: its calls, table entries and the re-export itself
  bypassed the canonical-ABI adapter and returned a wrong result at exit 0.
  Aliased imports now follow every later redirect of the import they alias.


## [0.64.0] - 2026-10-21

### Added
- **`--exports world` limits the fused module's exports to the outer world
  of its inputs (SR-100, #463).** For a composed input, the fused core module
  exported every inner module's exports: interfaces the composition wires
  internally, `__heap_base`/`__data_end`, and toolchain allocators. With
  `--exports world` only the world's exports remain, plus the memory, realloc,
  post-return, destructors and start function they need; function bodies are
  untouched. World functions are found through their canon lifts and
  exported under their world names; exports that the remaining imports need
  are kept, and a needed allocator is exported as `meld:realloc/<n>`. A
  world function that cannot be mapped is an error. The default,
  `--exports all`, is unchanged, and the option is refused with `--component`,
  where the wrapper already exposes exactly the outer world.

### Changed
- **Differential oracle for component resolution (ADR-8, #505, #508).**
  meld's resolution of each exported lift and lowered host import (memory,
  realloc, post-return, callback, string encoding, async) is cross-checked
  against wasmtime-environ's component translator, pinned as a dev-only
  dependency under the `oracle` feature and run by every `--all-features`
  test run. It would have caught #481, #484 and #490. The dev-only wasmtime
  stack moves from 41 to 50.0.0; the lockfile moves `indexmap`, `hashbrown`
  and `libc` in the shipped binary, whose fused output is byte-identical
  before and after (measured across the fixture corpus).
- Tooling: the verification-matrix and loss-scenario scripts read rivet
  artifacts through `rivet list --format json` instead of parsing the YAML
  (#500), and the release-readiness gate runs on rivet 0.40.0; the compliance
  report stays on 0.22.0 until pulseengine/rivet#1106 (#502).

### Fixed
- **`--pack-rebase` leaves a 7-byte guard after each provider's data (SR-102,
  #479).** A provider's last data byte could sit a few bytes before the next
  provider's first segment. Translation validators that cannot prove an
  access's width treat it as up to 8 bytes, so synth's VCR-VER-003 refused a
  correct packed composite. Each placement now ends with at least 7 bytes that
  no segment writes, keeping the 16-byte stride; this costs 16 bytes per
  provider in practice. Output without `--pack-rebase` is unchanged.
- **A function table entry for an adapted import no longer bypasses the
  adapter (SR-101, #488).** Element segment items were remapped when their
  module was merged, before adapter wiring rewrote the import to its adapter,
  so a table slot kept the callee: a call through the table skipped the
  canonical-ABI copy and returned a wrong result at exit 0, and a declarative
  segment produced invalid output. Element items are now resolved from the
  final function map just before encoding, with global `ref.func`
  initialisers.

## [0.63.0] - 2026-10-15

### Fixed
- **A lowered import's realloc comes from its source lower in every memory
  strategy (SR-99, #484).** With a single fused memory, which includes every
  `--memory shared` fuse, a lowered host import fell back to `cabi_realloc`
  instead of the allocator its source lower names. Components adapted with
  the WASI preview1 adapter name the adapter's `cabi_import_realloc` for
  `get-environment` and stdin reads; a fused WASI program that read its
  environment received empty values and then failed an adapter assertion.
  An allocator that cannot be resolved is now an error.
- **`--component` lowers each import with the memory, realloc and string
  encoding its source lower names (SR-99, #484).** The wrapper took each
  lowered import's memory from a per-component default chosen in hash-map
  order, its realloc from that memory, and always used UTF-8. Under
  `--memory multi`, a component with more than one memory-owning core module
  could hand the host another module's bytes, and the same input fused to
  different outputs from run to run; a UTF-16 lower was emitted as UTF-8. Each
  lower now uses its source lower's options, and lowers that share one fused
  import but disagree are an error.
- **A global's `ref.func` initialiser names the fused function (SR-98,
  #482).** Global initialisers were converted before the module's function
  indices were assigned, so a `ref.func` initialiser kept its module-local
  index and, in the fused module, named another module's function: a call
  through the global ran the wrong code at exit 0. The conversion now happens
  after the function map is built, a missing mapping is an error, and the
  recorded target follows the P3 async index shift.
- **An unmapped function import is never resolved to an unrelated function
  (SR-96, #462).** When a component's lowered imports were resolved through an
  adapter, the wit-component fix-up module's matching imports were left
  unmapped, and its table entries silently took the identity index: whatever
  fused function carried that number. The trampolines reading those entries
  had no callers but were exported (`"0"`, `"1"`, `"0$0"`, ...), so a host
  calling one could reach an unrelated import. Such entries now hold a
  trapping stub of the import's own type, and a live call, `ref.func`, export
  or global initialiser naming an unmapped import is an error. Under
  `--memory shared`, the dead `"0"`, `"1"` and `"$imports"` exports are now
  dropped, so the fused module no longer carries wit-component scaffolding.
- **`--component` lifts each export with the memory its source lift names
  (SR-97, #481).** The wrapper lifted every export from fused memory 0, and
  indexed the `task.return` memory option by the source component's own
  memory index. Under `--memory multi`, memory 0 is whichever memory-owning
  module merged first, so a component with two memory-owning core modules
  could return another module's bytes from a string or list export, at exit
  0 with a valid component. The lift now maps the source memory through the
  merger's numbering, and a memory option that cannot be resolved is an
  error. Components with a single memory-owning module are unaffected
  (byte-identical output across the wit-bindgen corpus).
- **Fused output no longer varies between runs when two components qualify as
  a resource's definer (SR-95, #467).** A component and the component that
  re-exports it can both carry a resource representation. meld picked the
  definer in hash-map iteration order, and when it picked the re-exporter it
  then discarded it, leaving the real definer without a handle table. The same
  input could fuse to different bytes from run to run, even with
  `--reproducible`. The definer is now the candidate that survives
  re-exporter removal, with the lowest component index as tie-break.

### Changed
- Documentation brought in line with the code (#415, #474, #478): the README
  no longer claims `--memory auto` selects shared memory (it always selects
  multi-memory), the `--dwarf` help describes the multi-input merge, ADRs
  carry dated status updates, AGENTS.md artifact counts come from
  `rivet stats`, and the README documents the remaining `fuse` options.
- Tests: the resource-definer tie-break and all-removed branches are covered
  (#480).

## [0.62.0] - 2026-10-14

### Security
- **`--memory shared --address-rebase` could discard a component's address
  rebasing after the merge (#461).** Several passes run after the merge and
  rebuild a module's function bodies from its original bytes so that call
  instructions pick up changed function indices. The confirmed trigger is the
  adapter redirect: a component with an import routed through a generated
  adapter, which `wit-component` produces for any import that passes a pointer.
  The task.return, handle-table, stream-bridge and P3 async passes did the same.
  These rebuilds used a zero shared-memory base and no relocation plan. A
  component placed above 0 therefore ended up with code still using its
  pre-fusion absolute addresses while its data had moved, so at run time it
  read and wrote another component's memory. The fuse exited 0 and the output
  validated. Measured on released binaries 0.20.0 through 0.61.0, on inputs
  reported by cpetig. The default (`auto`, which always selects multi-memory)
  and `--memory multi` are not affected.

  Fixed in two steps. #466 corrected the adapter-redirect pass. #468 fixes the
  class: the merge now records every per-module rewrite decision
  (`MergedModule::rewrite_params`), and every pass that rebuilds bodies
  replays that record through `merger::index_maps_for_rerewrite`. The
  loose-parameter builder is now private to the merger, so no call site can
  pick a base of its own, and a module without a record is an error rather
  than base 0. Replaying the record reproduces every merged body byte for
  byte; the old parameters do not (SR-93 / SWV-105). Across the fixture corpus
  under all three memory modes, #468 changes no output relative to the build
  before it; the one apparent difference is a fixture whose output already
  varied between runs (#467).

### Added
- **Each return-area layout entry in the signature manifest now states its
  field's type (SR-94, #469, #471).** A layout entry carried an offset and a
  size, which cannot tell a 4-byte `f32` from a 4-byte `u32`, so kiln recovered
  field types by parsing the rendered WIT text. Every entry now has a `type`:
  the WIT primitive name for a scalar (`bool`, `s8` ... `u64`, `f32`, `f64`,
  `char`), otherwise the kind of the type (`string`, `list`, `fixed-size-list`,
  `record`, `flags`, `variant`, `tuple`, `option`, `result`, `own`, `borrow`),
  looking through type aliases. An `enum` is reported as `variant`, which is
  the shape meld parses. A compound field names only its kind; its own layout
  is not described. An export with a field type that does not resolve is
  omitted with a stated reason rather than given a guessed type. The addition
  is backward compatible, so the manifest version stays 1.

### Fixed
- The shared-memory warning about missing relocation metadata named a whole
  component when only one of its small generated shim modules lacked relocs.
  It now considers only modules that define a memory and carry no relocs
  (#464).
- Two rebuild paths failed a fuse they should have accepted under rebasing:
  `memory.size` in a module rebuilt by the task.return pass, and a `memory.grow`
  already proven dead under the #298 vestigial-allocator verdict. Both now
  follow the merge's own handling (#468).

### Changed
- `MergedModule::segment_bases` is replaced by `rewrite_params`, and
  `p3_bridge::emit_stream_bridge` no longer takes `memory_strategy` and
  `address_rebasing` (#468).
- CI: the traceability ratchet runs on every PR at `--fail-on info` (SR-91,
  #454) and now prints the diagnostics it fails on (#470). The Rocq proof gate
  is a required check (#456). The wit-bindgen fixture corpus is refreshed to
  v0.54.0 (#460). The auto-Mythos verdict table names the file each verdict
  is for (#457).
- The reproducibility promise is now caveated where it does not hold (the
  optional `wsc-attestation` feature), and that feature is linted in CI
  (SR-92, #455).


## [0.61.0] - 2026-10-08

### Added
- **`--share-stack` admits a stackless provider instead of refusing the fuse
  (SR-90, #446).** `--share-stack` required a `__stack_pointer` marker in EVERY
  fused provider, and `meld fuse --help` said so. The implementation matched its
  documentation, so the defect was the **contract**: `wasm-ld` drops the
  `__stack_pointer` global from a module whose code never touches the shadow
  stack — gale's thin seam forwarders, whose bodies are a handful of `call`s to
  imports — so the stated requirement is not satisfiable by a well-formed input.

  fathom's measurement is the argument for changing behaviour rather than
  documenting harder. Same sources, same meld, same `wasm-tools 1.245.1` and
  `wac-cli 0.10.1`; only rustc differs:

  | rustc | providers carrying the marker | result |
  |---|---|---|
  | 1.98.1 | 5 of 5 | fuses |
  | 1.99.0 | **1 of 5** | refuses at component 3 |

  The survivor was the one component owning a real executor, hence genuine
  stack traffic. Whether a module is stackless is a codegen decision, so a
  contract resting on it keeps breaking with no source change.

  A stackless provider is planned as `sp_i = 0` — the stack region it actually
  has, the empty `[0, 0)` — so every layout formula holds unchanged: it adds
  nothing to `max_i(sp_i)`, takes `base_i = next_base - 0`, strides by
  `align16(extent_i)`, and satisfies stack-firstness trivially. **Skipping the
  module would have been unsound:** on this path `bases` is populated only from
  these entries, so a skipped provider would receive no base and alias whatever
  sits at 0. Each admitted provider is recorded as `shared-stack-stackless` in
  the attestation and `--explain`, never folded into `shared-stack`.

  **Stackless requires two things, and the second is load-bearing:** nothing
  names a `__stack_pointer`, AND the module carries no defined mutable `i32`
  global with a constant initialiser. The name lookup reads only the export
  table and the `name` section, so a module can *have* a shadow stack while
  neither naming nor exporting its pointer — a stripped binary, or any
  toolchain not passing `-Wl,--export=__stack_pointer`. Calling that stackless
  would size the shared region without it, leave its pointer un-rewritten, and
  send its frames descending into a neighbour's data at exit 0; the previous
  contract refused such input, so admitting it would trade a loud failure for a
  silent wrong answer. The auto-Mythos delta-pass caught exactly that in this
  change's first cut. A module `wasm-ld` genuinely stripped has no such global,
  because the pointer is what was removed.

  Three cases still fail loud: a named `__stack_pointer` meld cannot read as a
  marker, an unnamed global shaped like one, and an all-stackless set, which
  leaves the flag nothing to collapse. SR-66/SR-67's envelope is untouched — a
  provider contributing no live stack state cannot widen it.

- **The Rocq proofs are re-checked by CI (SR-88, #447).** meld carries 14,640
  lines of Rocq across 28 files — **357 `Qed`, 0 `Admitted`** — and nothing had
  ever re-checked any of it.

  Doubly unreachable: all 16 `rocq_proof_test` targets are tagged `manual`, so
  `bazel test //...` skipped them, and **no workflow invoked bazel at all**, so
  nothing named them either. A proof nothing runs is a document, not evidence —
  and `proofs/STATUS.md` reads as a verification story, so the absence was
  actively misleading.

  `//proofs:verify_all` lists all 16 targets explicitly (`manual` suppresses
  wildcard expansion, not explicit reference, so wildcards stay fast and nix
  stays optional for everyone else), and `.github/workflows/proofs.yml` runs it.

  **A run that selects nothing fails.** `bazel test` returns **4** for
  NO TESTS MATCHED; tolerating that is how a proof gate passes while checking
  zero tests, which synth hit and documents (synth#945). There is no tolerance
  here, and exit 4 is reported distinctly from a broken proof because the two
  need different fixes. Exercised against a stub at each exit code rather than
  asserted: `0 → pass`, `4 → fail`, `3 → 3`, other → propagates.

  The census **enforces** floors rather than only printing counts — 28 files,
  357 `Qed`, 16 targets, 16 suite members, zero `Admitted`. Controls observed:
  dropping a suite member reports one fewer than the floor; injecting an `Admitted` names
  the file and line; deleting two spec files reports 26 files and 288 `Qed`.

  **The first runs were red, and that was the finding.** SIX `.v` files did not
  compile — every error pre-existing, with the files checkable against
  merge-base `875690b` byte-identical to it and reproducing their errors there.
  Nothing had ever built these proofs, so nothing had ever reported it:

  | file | error |
  |---|---|
  | `copy_layout_spec.v` | nested inductive needed an inner `fix`, not `Fixpoint … with` |
  | `copy_layout_proofs.v` | 3 tactic errors downstream of the above |
  | `fusion_spec.v` | `exists` committed to one witness *before* a 3-way case split |
  | `resolve_spec.v` | `intros` bound a `let`-definition instead of the premise |
  | `p1_adapter_spec.v` | 2 branches supplied for the 4 goals `destruct` produced |
  | `resolver_core_proofs.v` | **`decompose_aux_spec` was false as stated** |
  | `merge_resolution.v` | **had never compiled, in any version** |

  `decompose_aux_spec` claimed, for ANY `running`, that a successful decompose
  satisfies `running + prefix_sum … + local_idx = index`. But
  `decompose_aux [0] 0 5 0 = Some (0, 0)`: `0 <? 5 + 0` holds, so it returns
  `(i, index - running)` — and NAT SUBTRACTION TRUNCATES `0 - 5` to `0`. The
  conclusions then read `0 < nth 0 [0] 0` and `5 + 0 + 0 = 0`. The added
  `running <= index` is the loop invariant of the Rust it models, is already
  carried by the sibling `decompose_aux_total`, and is the condition under
  which that Rust is defined at all — there the subtraction is `u32`, which
  panics in debug or wraps in release. All three callers pass `running = 0` and
  discharge it with `Nat.le_0_l`, a closed proof term rather than an
  assumption, so the downstream theorem statements are byte-identical.

  `merge_resolution.v` had no `.vo` anywhere: a `rewrite !fold_left_add_shift`
  could never fail, because that lemma's RHS contains an instance of its own
  LHS, so the proof term grew without bound — killed at a 900s cap holding
  2.5 GB. Now 2 seconds. Its 19 `Qed` had been counted by the census and
  checked by nothing. The repository already warned about this exact tactic in
  `merge_correctness.v:31`; this file used the forbidden form three times
  anyway, because nothing built it. **A comment is not a gate.**

  **The gate had the hole it was built to close.** Three files were counted by
  the census while no `//proofs:verify_all` target depended on them —
  `alias_spec.v` (4 `Qed`, compiles), `p1_adapter_spec.v` (6 `Qed`, did not
  compile) and `wasm_core_generated.v` (0 `Qed`, does not compile). Found as a
  PATTERN, not as the instance in hand: a grep for the two broken names would
  have missed `alias_spec.v`. The first two are now in the suite; the third is
  excluded in `proofs/gate-exclusions.txt` with a written reason (#449),
  because `STATUS.md` had been citing a zero-proof non-compiling generator stub
  as one of the files establishing the forward-simulation relation.

  A coverage step now diffs `find proofs -name '*.v'` against
  `bazel query 'deps(//proofs:verify_all)'` and fails on anything uncovered
  and unexcused, with its own positive control so an empty query cannot read as
  "every file is an orphan". First green run on main: **16 of 16 tests pass,
  108 build actions, 27 of 28 .v files covered (1 excluded)**.

  Also fixed here: an under-indented comment in this workflow terminated a
  `run: |` block above four floor assertions, which GitHub rejected outright.
  It was loud only by luck — de-indent where the remainder still parses and the
  step runs a SHORTER script and PASSES, with a floor silently absent.
  `scripts/check_workflow_gates.py` now asserts the gate's own checks against
  the extracted block text, proven against seven mutations.

### Fixed
- **`--share-stack` with `--domain` is refused (#446, Mythos delta-pass).**
  `compute_shared_memory_plan` runs per domain, but the merger took
  `domain_plans.first()` as *the* plan, so `shared_stack_top` described domain 0
  and was then applied while coalescing every `__stack_pointer` across all
  domains — separate address spaces. Demonstrated rather than argued: with the
  guard disabled, fusing three providers under two domains succeeds and emits an
  attestation listing **one placement for three components**. Refused in the
  same shape as the existing `--component`-with-domains refusal. Pre-existing;
  SR-90 made it legible.

- **The weekly `Update wit-bindgen Fixtures` job had never succeeded (#429).**
  Five consecutive scheduled runs, never once green, so the corpus it
  regenerates against pinned `wit-bindgen 0.54.0` had been drifting silently —
  the same corpus where untracked fixtures once left 36 tests reporting `ok`
  without executing (#405). Five distinct faults, each found by dispatching the
  job rather than reading it: the wasmtime setup action composes
  `/home/<username>`, a path absent from the environment and unfixable by any
  variable (replaced with a pinned direct download); `wit-bindgen test` spawns
  the wasmtime CLI, which no step in the file reveals; upstream's own test
  sources deny warnings and abort on a deprecated `i64::max_value()`, and
  `RUSTFLAGS` never reaches them because the harness invokes rustc directly;
  `/tmp` persists between runs on a self-hosted runner; and a `grep` exiting 1
  on zero matches aborted the patch step **because the patch had worked**. It
  now runs green end to end and found **49 files** of drift. The final
  PR-creation step cannot be fixed in a workflow — `GitHub Actions is not
  permitted to create or approve pull requests` is a repository setting — so the
  job pushes the branch and prints the compare link instead.

- **A doc claim and two stale proof counts.** `proofs/STATUS.md` cited
  `wasm_core_generated.v` — 0 `Qed`, does not compile — as one of the files
  establishing the forward-simulation relation (#449).


## [0.60.0] - 2026-10-01

### Added
- **A CycloneDX VEX with every release (SR-87, #433).** An SBOM says what is in
  the product; it cannot say what an advisory *means* for it. A consumer pinned
  to a release asks one question nothing answered: **is RUSTSEC-XXXX-YYYY
  present in what I am actually running?**

  `meld-<version>.vex.json` ships beside the SBOM, generated **before** the
  checksum step so its digest enters `SHA256SUMS.txt` and the cosign signature
  covers it, and audited against the **tag's** committed lockfile rather than
  whatever `main` holds when the job runs.

  **Scope follows the SBOM.** `meld-<version>.cdx.json` carries shipped
  dependencies only — 60 components at v0.59.0. Auditing the whole lockfile
  reports 20 vulnerabilities, 19 of them in `wasmtime`/`wasmtime-wasi`, every
  one a dev-dependency used to *execute* fused modules in tests and never to
  fuse them. They are absent from the SBOM, so a consumer scanning it never
  matches them, so the VEX does not list them: emitting 19
  `component_not_present` entries about components the SBOM does not mention
  would bury any entry that mattered.

  **A judgement is never generated.** The match list is mechanical; the
  judgements are hand-authored in `safety/supply-chain/vex-judgements.yaml`.
  An advisory affecting an SBOM component with **no** judgement **fails the
  release** — it is not omitted and does not default to `not_affected`,
  because a generated justification is a false statement signed into a
  release.

  The judgements file is **empty of entries by result, not by default**: the
  one advisory matching the shipped graph when this was added —
  RUSTSEC-2026-0190, unsoundness in anyhow's `Error::downcast_mut()`, which
  meld never calls — was **fixed** (anyhow 1.0.102 → 1.0.104) rather than
  justified. A justification is a claim someone must re-check whenever the
  surrounding code changes; an upgrade is not.

### Changed
- **`anyhow` 1.0.102 → 1.0.104**, closing RUSTSEC-2026-0190 in the shipped
  dependency graph. Found by the new advisory gate on its first run.
- **`meld-cli` now declares a version requirement on `meld-core`.** It
  depended on it by path alone, which is a wildcard dependency that crates.io
  **rejects outright** — so the crate could never have been published (#442).
  `cargo deny check bans` found it before `cargo publish --dry-run` would have.
- The release assets gate now requires **`.cdx.json` and `.vex.json`**. The
  SBOM had shipped since v0.53.0 without ever being required, so it could have
  gone missing silently — which is the defect class the gate exists for (#395).
- A new required CI check, **"Shipped dependencies carry no known advisory"**,
  so an advisory landing between releases is assessed on the pull request
  rather than discovered by the release job mid-tag.
- **`ordeal` 0.18 → 0.22.1** for the soundness advisory
  [GHSA-xfxf-qxr3-435x](https://github.com/pulseengine/ordeal/issues/182) (#440),
  which mis-encoded `bvshl`/`bvlshr`/`bvashr` and rotations at bit-widths that
  are not a power of two — returning `Unsat` with a certificate that re-checks,
  because the certificate certified the wrong CNF.

  **meld was not affected**, on three independent grounds, each checked rather
  than assumed:

  | | |
  |---|---|
  | reachability | the only `ordeal` use is `segments.rs::ordeal_fold_proof`, a `#[cfg(test)]` module — `ordeal` is never in a shipped binary |
  | operators | the terms built are exactly `BvTerm::{Add, Const, Mul, Sub, Var}`; **no shift or rotate operator appears at all**, so the defective encoding is unreachable |
  | widths | `Sort::new(32)` and `Sort::new(64)` only, both powers of two, both named unaffected by the advisory |

  No cached `Unsat` verdicts exist to re-run: the proof is rebuilt from source
  on every test run. The nine fold-proof tests pass on 0.22.1, including the
  three negative controls that assert `Sat` for deliberately-wrong folds — so
  the harness still discriminates on the new version rather than having gone
  vacuously green.

  The upgrade is dependency hygiene, not a fix for a defect meld could reach.

### Removed
- **The Bazel build of meld itself (#406, #407).** It produced a second binary
  that disagreed with itself about its own provenance: `meld-cli/BUILD.bazel`
  hardcoded `CARGO_PKG_VERSION` as `0.1.0`, while `meld-core/BUILD.bazel` set
  no version so `rules_rust` defaulted it to `0.0.0`. So `meld --version`
  reported one value and the attestation embedded in **every fused artifact**
  reported another, and neither was the real version.

  | build path | `meld --version` | version stamped in each artifact |
  |---|---|---|
  | cargo | `0.59.0` | `0.59.0` |
  | Bazel (removed) | `0.1.0` | `0.0.0` |

  No CI built it and it could not compile the current tree, so a false record
  was the only thing it reliably produced. **cargo is now the only build for
  meld**, and no Bazel file sets a version at all.

  Two Bazel users are deliberately **kept**: `rules/meld.bzl`, the
  consumer-facing `meld_fuse` rule, and `proofs/**/BUILD.bazel`, the Rocq proof
  targets. `meld_fuse` now takes the meld binary and its version as
  **mandatory** attributes — they defaulted to the removed self-build and to
  `0.1.0`, the same false-version defect one file over, and a toolchain that
  cannot state its true version should refuse to guess one.


## [0.59.0] - 2026-09-30

### Added
- **`--domain`: fuse within a domain, keep the Canonical ABI between (SR-86, #427).**

  `fuse` took one global `--memory`, so fusion was all-or-nothing: every
  component in one memory, or every component in its own. An MCU privilege
  boundary needs a third shape — tenants fused with each other for size, and
  the copy kept between a tenant and its supervisor, because **the copy meld
  elides under shared memory *is* the boundary**.

  ```
  meld fuse a.wasm b.wasm c.wasm --memory shared --address-rebase \
       --domain tenant=a.wasm,b.wasm --domain supervisor=c.wasm
  ```

  Measured on a three-component fixture (two tenants calling one provider
  across an interface carrying `own<task>`, `borrow<task>` and a scalar):

  | invocation | boundaries | memories | |
  |---|---|---|---|
  | `--memory multi` | 8 memory-copy | 3 | isolated, **unfittable** |
  | `--memory shared --address-rebase` | 8 direct | 1 | fits, **unisolated** |
  | **with `--domain`** | **4 direct + 4 memory-copy** | **2** | what the boundary needs |

  The third row was previously unreachable. The same interface, from the same
  generated call sites, lowers `direct` inside a domain and `memory-copy`
  across one — the lowering is a function of the grouping alone.

  **A grouping is a trust decision, not a layout hint.** Handle tables are
  regions in linear memory reached through `memory_index_map`, so two
  components sharing a domain can address each other's — unforgeability is a
  property of the domain boundary, not of the handle. Grouping two mutually
  distrusting tenants to save space re-opens the hazard the boundary exists to
  close. meld therefore records the grouping in the attestation, states each
  boundary's domains in `--explain`, and **refuses** rather than infers:

  - a grouping that does not partition the inputs — a component in no domain,
    in two, or one that does not exist;
  - a grouping under `--memory multi`, where every component already has its
    own memory and the grouping would silently do nothing;
  - `--component` output with domains, because the wrapper names one memory in
    its lift options and would hand every export the first domain's memory.

  Without `--domain` the layout is byte-identical to before.

### Fixed
- **36 tests reported success in CI without executing anything (SR-85, #405).**
  The worst shape a test gap takes: the suite was green, and green because the
  tests never ran.

  Two independent mechanisms, both invisible. Eleven components under
  `tests/wit_bindgen/fixtures/release-0.2.0/` were matched by `.gitignore`'s
  `*.wasm` rule and never force-added, because `fixtures.yml` force-adds only
  `fixtures/*.wasm`, a glob that cannot match a subdirectory — while 57
  siblings at the top level were added. Twenty-two more under four `compose*`
  directories have tracked `.wat` sources and a `build.sh`, but **no workflow
  runs `build.sh`**, so the outputs existed only on a developer disk.

  Every affected test guarded on the file being readable and returned early.
  Measured by removing the 33 files and re-running:

  | | before | after |
  |---|---|---|
  | `cargo test --workspace` | **exit 0**, 914 passed | **exit 101** |
  | tests executing nothing | 36, across 11 binaries | 0 |

  The skip messages never appeared in CI at all — cargo captures stdout for
  passing tests, so the only trace was a `0.00s` duration next to `ok`.

  Among the dark tests were the regression tests for defects fixed this month:
  `allocator_reachable_81` (SR-81, v0.58.0), `signature_manifest_400` and
  `invoke_via_manifest_400` (#400), and `wide_used_params_423` (#423, v0.57.0).
  Also `dwarf_remap_witness`, the only address-correctness witness for
  `DwarfHandling::Remap` — the default since v0.25.0.

  All 33 fixtures are now tracked, the workflow's globs are recursive, and the
  50 guards fail instead of returning early. Recurrence is closed by the change
  itself rather than by a new checker: a fixture someone uses but does not
  commit now fails CI, because the test fails rather than skips.

- **An assertion that a weak case could satisfy (SR-85).** `golden_e2e`'s
  Tier A asserted `ran > 0` over a corpus its own source splits into nine
  fixtures that are a "run-ok signal; mostly empty stdout" and three that are
  "the strong differential: fused output must print byte-identical text". The
  three were the absent ones, so the assertion passed on the weak nine for as
  long as the strong three were missing. It now requires the whole corpus.

### Changed
- **Eight tests that cannot run here now say so.** Three `reloc` tests read
  `/tmp/spike326`, scratch from the #326 investigation that exists on no CI
  runner and no machine that has rebooted; five `osxcar` tests read
  third-party binaries `tests/osxcar/download.sh` fetches from osxcar.de.
  Neither can be satisfied from the repository, so they are `#[ignore]`d with
  the reason — visible as ignored rather than counted as passing evidence.


## [0.58.3] - 2026-09-23

### Added
- **Statically linked Linux binaries for x86_64 and aarch64 (SR-84, #432).**
  The Linux assets were gnu-only with a measured `GLIBC_2.34` floor, so they do
  not run on Alpine, distroless-static, RHEL 8 or Ubuntu 20.04. These binaries
  are ingested into a varve realm layer whose portability is the *maximum* floor
  across its payloads, which makes the floor a property of the toolchain a
  consumer installs rather than of this repo alone.

  `meld-<tag>-x86_64-unknown-linux-musl.tar.gz` and the aarch64 equivalent now
  ship beside the gnu ones. Naming is unchanged, so a consumer deriving asset
  names from the Rust triple picks them up without other changes.

  The usual musl caveats were checked rather than assumed: meld opens no shared
  libraries (no `dlopen`/`libloading` in the tree) and performs no name
  resolution, socket or user lookup, so neither NSS nor `dlopen` is reachable.
  Its dependencies are pure Rust.

  The claim was checked rather than assumed, at each level it could be. Read
  off the published archives:

  | asset | ELF type | interpreter | shared libs needed | `GLIBC_*` symbols |
  |---|---|---|---|---|
  | `x86_64-unknown-linux-musl` | `ET_DYN` (static-PIE) | none | 0 | none |
  | `aarch64-unknown-linux-musl` | `ET_EXEC` | none | no dynamic segment | none |
  | `x86_64-unknown-linux-gnu` | `ET_DYN` | `ld-linux-x86-64.so.2` | 2 | to `GLIBC_2.34` |

  The two musl assets are not the same ELF shape. The x86_64 one is a
  **static-PIE**: it keeps a `PT_DYNAMIC` segment so it can relocate itself,
  while needing no shared library at all. An earlier draft of this entry said
  the musl binaries have "no `PT_DYNAMIC`", which was true of the binaries
  linked locally while developing this and not of what the pipeline ships.
  The property that matters — no interpreter, nothing to load, no glibc symbol
  — holds for both, and the `alpine:3.20` run is what demonstrates it.

### Changed
- **The release workflow now runs what it builds.** It built, stripped,
  packaged and uploaded without ever executing a binary, so a start-up crash
  would have shipped. Each asset is now checked as far as its runner allows —
  **three of the six targets are executed** (`aarch64-apple-darwin`,
  `x86_64-unknown-linux-gnu`, and `x86_64-unknown-linux-musl`, the last also
  inside Alpine), and the three that no runner can execute
  (`x86_64-apple-darwin`, and both cross-built aarch64 Linux targets) are
  inspected instead: `readelf` reads foreign architectures, so the aarch64
  musl asset's static linkage is still checked even though it cannot be run.
- The release assets gate now **requires** both musl triples, so a build that
  silently stops shipping one fails the gate instead of publishing quietly.
- `tools/check_release_targets.py` holds the build matrix and the gate's
  required list in agreement, and runs on the pull request. They are two
  independent lists that a comment asked a human to keep in sync, and the gate
  that would notice a drift only runs *after* a release is published — so
  "built but not required" was invisible and "required but not built" was
  discovered in public.

## [0.58.2] - 2026-09-22

### Fixed
- **A 60-byte input could cost 95 seconds and gigabytes before failing anyway
  (SR-83, #426).** The per-module segment index map was sized from the count
  declared in a section header, which is read without parsing the entries and is
  therefore whatever the input claims. A fuzz input whose **9-byte** element
  section declared **134,069,110** segments made the merger insert one map entry
  per declared index — 94.8 seconds and gigabytes of allocation, and then it
  returned the parse error it could have returned immediately. libFuzzer reports
  that as an out-of-memory under its 2 GB limit, which is how it surfaced.

  A declared count is now clamped to what the section's bytes can encode: every
  segment costs at least one byte, so a count above the section length cannot
  describe real segments. **For a valid module this changes nothing** — its
  declared count never exceeds its bytes. The same input now merges in 187 µs
  and is still rejected, because it is still malformed.

  **Reachability, precisely:** `meld fuse` was never exposed — the CLI parses
  with validation, which rejects this input before the merger runs (measured at
  8 ms on both v0.58.1 and v0.58.2). The reachable paths are the public
  `ComponentParser::without_validation()` and the fuzz targets, which is where
  it surfaced. A library-API robustness fix, not an exploitable path in the
  shipped CLI. The input is committed to `fuzz/corpus/fuzz_merger_idempotent/`
  so the fuzzer replays it, and driven directly by a test so the property holds
  without a fuzz run.

## [0.58.1] - 2026-09-18

### Fixed
- **A runtime warning still told users that `auto` picks a single-memory form
  (SR-76, #409).** `meld fuse --memory multi` printed:

  > `--memory auto` (the default) picks a single-memory form when sound.

  `auto` has always resolved to multi-memory since #326, and v0.56.1 corrected
  the help text and the documentation topics on exactly that point. The warning
  went on saying the opposite for three releases, because #409's guard reads the
  rendered help and the doc topic bodies — not message literals in the source.
  A dead print arm describing auto producing "single-memory output" is removed
  in the same pass.

  The guard now also scans the crate's own source with test modules stripped,
  and its vocabulary was widened twice, each time by a control that passed when
  it should have failed:
  - neither claim contains the word "shared" — both spell it "single-memory" —
    so the check keys on the outcome however it is phrased;
  - a label can attribute an outcome to auto with no verb at all
    (`Memory strategy: shared … (auto: no memory.grow in inputs)`), which a
    sentence split on `.` had additionally fragmented.

  Both phrasings are now in the checker's verbatim fixture list. Found while
  measuring boundary strategies for #427.

## [0.58.0] - 2026-09-18

### Fixed
- **A fused export could need the guest's allocator and have none to call
  (SR-81, #400).** An export whose arguments exceed 16 flattened values is
  staged through an area the *callee's* allocator provides. Two independent
  paths left that allocator unreachable, so no host could invoke the export:

  1. **It was pruned.** #298 drops the vestigial `cabi_realloc*` exports so a
     downstream pass can eliminate `memory.grow`, gated on a check that treated
     "no parameter type *contains* a pointer" as "no allocator needed". A record
     of 17 floats contains no pointer and still needs one. `meld fuse
     provider.wasm --memory shared --address-rebase` emitted a module whose only
     function export was the lifted function itself.
  2. **It was never exported.** In shared memory every component names its
     allocator `cabi_realloc`, so only one can hold that name; the rest were
     absent. On a five-component cascade that left three of five exports with no
     reachable allocator.

  Now: the drop check also asks whether the flattened parameters exceed the
  limit, and where several components each need one, meld exports them under
  distinct names (`meld:realloc/<n>`). The signature manifest names whichever
  applies. **This changes which exports a fused module carries** on those paths:
  an allocator an export needs stays exported, and stays reachable for DCE.

### Added
- The manifest is now actionable end to end: a host reading only
  `meld.signature-manifest` can allocate the argument area with the allocator it
  names, write into the memory it names, invoke the export, and read the return
  area at the offsets it describes. Pinned by a test that does exactly that.

### Notes
- `tests/wit_bindgen/fixtures/compose_record_use_wide/build.sh` now exists. The
  v0.57.0 record said the fixture was built by it while it had in fact been
  built by hand with the same commands; the script reproduces the committed
  artifacts byte-identically, and the record entry (SWV-92) records the
  correction.

## [0.57.0] - 2026-09-18

### Fixed
- **A `use`d type counted as one flat value, so meld chose the wrong calling
  convention and the fused module returned a wrong answer at exit 0 (SR-79,
  #423).** #393 fixed the *size* of a type reached through `use` by routing the
  size paths through `resolve_defined_val_type`, which follows the
  instance-export alias a `use` compiles to. Sixteen other traversals still
  resolved through `get_type_definition`, which stops at that alias, so a `use`d
  record was reported as one flat value of four bytes, as containing no
  pointers, and as containing no resources.

  meld selects the calling convention from that flat count: over
  `MAX_FLAT_PARAMS = 16` the arguments travel through a pointer. jess's shape —
  `tick(state: 14 × f32, sp: 4 × f32)`, every record reached through `use` — is
  **18** flattened values and counted as **2**, so meld took the flat branch for
  a callee whose core signature is a single pointer. The fused module validated,
  ran without trapping, and returned the wrong value.

  Every `get_type_definition` call site in the workspace was classified: value-
  type traversals now use the resolver, function-type lookups were left alone.
  A new offline fixture (`compose_record_use_wide`, built from WAT with
  `wasm-tools` and `wac`) crosses the limit — the existing `use`d-type fixture
  has 4-wide records, where the wrong count and the right one are both under it.

### Added
- **`meld fuse --emit-manifest`: a `meld.signature-manifest` section saying how
  to invoke each export (SR-80, #400).** Fusing to a core module drops the WIT
  types, and a core signature does not say enough: `f(x: u32) -> u32` and an
  18-float `tick` both lower to `(i32) -> (i32)`, where the first `i32` is a
  value and the second a pointer. The Canonical ABI passes garbage rather than
  erroring, so a host that guesses wrong gets a clean-looking run and a wrong
  answer.

  Per export: the WIT signature, the core signature, `flat_param_count`,
  `needs.{memory,realloc}` (component-model#378's vocabulary), the exported
  memory / allocator / post-return to use, and the return area's size, alignment
  and top-level layout.

  `core` is **read back from the emitted bytes**, never derived from the WIT, so
  a consumer can cross-check its own lowering rather than trust meld. An export
  whose types do not fully resolve is listed under `omitted` with a reason
  instead of described by a fallback. `realloc` is resolved through fusion to
  the allocator that export's own lift names; where that function is not
  exported, the entry says `null` while `needs.realloc` stays `true` — a
  contradiction stated on purpose, because the export cannot be invoked as the
  ABI requires and a host should refuse rather than call a different allocator.

  Opt-in: the section adds bytes. New `meld docs signature-manifest` topic.

## [0.56.2] - 2026-09-17

### Fixed
- **`meld fuse --stats` printed a reduction of about 10^18 percent whenever the
  output was larger than the input (SR-77, #414).** `print_stats` subtracted two
  `usize` values before converting to floating point, so the subtraction wrapped.
  A release build printed `Reduction: 1033431040543952384.0%`; a debug build
  panicked. Output larger than input is the normal case for small compositions,
  because adapters, attestation and provenance all add bytes. The default summary
  of the same run, computed separately, printed the correct increase.

  The size change is now computed in one place (`meld_core::size_reduction_percent`),
  signed, and used by every surface that reports it: the `--stats` block, the
  default summary, the completion log line, and both attestation builders. Five
  sites had carried four separate formulas; only the `--stats` one was wrong.

  `--stats` now prints `Size increase: N%` or `Size reduction: N%`, the same label
  as the default summary. The completion log line reads "N% larger/smaller than
  input" instead of "N% of input". The attested `size_reduction_percent` is
  unchanged: byte-identical to v0.56.1 under `--reproducible`.

  First test coverage of the flag-to-output path: the new tests run the `meld`
  binary and check the printed change against the file sizes on disk.

## [0.56.1] - 2026-09-17

### Fixed
- **`--help` recommended the memory strategy the safety record forbids (SR-76,
  #409).** `meld fuse --help` said the default `--memory auto` "picks shared
  memory with address rebasing" for inputs without `memory.grow`, and `meld docs
  memory-strategies` called that "the sound single-memory form". SR-37 classifies
  it as a corrupting transform, and since v0.38.0 (#326) `auto` has never done
  it: it always selects multi-memory. The code was right; the text that ships
  was not. v0.50.0 corrected the internal doc comment and the log line and left
  the help and the topics saying the old thing.

  Corrected everywhere the claim appeared, found by searching for the pattern
  rather than the reported lines: the `--memory` and `--address-rebase` help, the
  error for `--address-rebase` with `auto`, the `memory-strategies`,
  `address-rebasing` and `fuse` topics, the `memory_probe` module doc (the probe
  feeds provenance and allocator analysis; it does not select shared memory),
  and the roadmap row. Behaviour is unchanged.

  A test now reads the rendered `fuse --help` and every embedded topic and fails
  on a sentence that says `auto` selects shared memory. Its list of the five
  phrasings that shipped caught two blind spots in the checker before it was
  trusted: "cannot" was read as a negation, and "default is `Auto` — shared+rebase
  when provably safe" states the choice without a selection verb. This guards
  this one claim. It is not a general check that the documentation agrees with
  the requirements; SR-64 still measures only that topics exist.

## [0.56.0] - 2026-09-16

### Fixed
- **The attestation recorded empty input hashes (SR-75, #413).** For a composed
  input — the `meld fuse composed.wasm` pipeline the README documents — every
  attested input carried `hash: ""` and `size: 0`, and the real input's sha256
  appeared nowhere in the artifact. The supply-chain record bound nothing while
  presenting as a well-formed attestation at exit 0. Two flat input files
  produced four entries, two of them phantoms with no hash.

  Both attestation builders iterated meld's *flattened* component list, which
  gains an entry per nested sub-component; those synthesized children carry no
  source bytes. Inputs are now the components the caller passed, with their real
  sha256, size and total core-module count — a nested input's modules are spread
  across its flattened children, so the count is summed rather than taken from
  one entry. Both builders read one shared source and cannot diverge again.

  This is the sibling v0.55.1 missed: it moved `components_fused` to the caller's
  count and left `inputs[]` on the flattened list, so one record could report two
  components beside four inputs.

- **`input_size` was 0 for a composed input**, for the same reason. Two plausible
  defaults then hid the zero instead of surfacing it: the attestation recorded
  `size_reduction_percent: 0.0`, and the completion log line reported
  `100% of input` via a `checked_div(...).unwrap_or(100)`. Both are now computed
  from the bytes the caller passed. (Found while measuring the above; not in the
  original report.)

### Changed — attested output for nested and composed inputs

**An attestation recorded by v0.56.0 will not match one recorded by an earlier
version for the same inputs**, whenever an input is composed or nested. This is
deliberate — the earlier content was wrong — but it matters to anyone comparing
attestations across releases, including under `--reproducible`, whose purpose is
exactly that comparison. Re-baseline recorded attestations when adopting v0.56.0.

What changes, for such an input:

- `inputs[]` has one entry per file the caller passed, instead of one per
  flattened sub-component (a single composed input: 1 entry, was 4).
- Each entry carries the input's real sha256 and size (was `""` and `0`).
- Under `--reproducible`, positional names count **inputs**: a single composed
  input is `component-0` only, instead of `component-0` through `component-3`.
- `size_reduction_percent` is the real ratio (was `0.0`). Fusion usually grows
  the module, so expect a **negative** value.

For inputs that are neither composed nor nested, `inputs[]` loses only its
phantom entries; the real entries, hashes and sizes are unchanged.

## [0.55.1] - 2026-09-09

### Fixed
- **The attestation reported a count the caller could not check (SR-74, #401).**
  `components_fused` read meld's *flattened* component list, which gains an
  entry per nested sub-component — five input files were attested as ten
  components. v0.55.0 corrected the console line and not this, which made it
  worse rather than better: for one run the tool printed one number and shipped
  another. As the reporter put it, two disagreeing numbers read as two
  independent facts rather than one number and one bug. `modules_merged` was
  correct throughout and continues to answer the separate question of internal
  structure.

### Documentation
- **`--reproducible` also replaces attested input names (#401).** The help text
  described only the attestation id and timestamp, but the flag additionally
  substitutes a positional identifier (`component-0`, ...) for each input name,
  because a caller-supplied path differs between checkouts and would otherwise
  change the output hash (#341). Input content stays pinned by its recorded
  sha256, but a provenance story that depends on the names themselves loses them
  under this flag. The behaviour is deliberate; the documentation was not.

## [0.55.0] - 2026-09-05

### Changed
- **`--memory shared` now validates its own output by default (#390, #391).**
  The single-address-space paths — `--memory shared`, and therefore
  `--address-rebase`, `--pack-rebase` and `--share-stack` — run the fused module
  through `wasmparser` before writing it. `--no-validate` opts out;
  `--validate` still forces it on any path.

  This is where meld rewrites most invasively: rebasing absolute addresses and
  bridging calling conventions inside one address space. It is also where both
  of the last two releases' defects surfaced — #390 emitted invalid wasm at exit
  0, and #393 emitted a module that validated but returned the wrong number.
  The consumer who reported both noted they would have caught the first months
  earlier had this been the default. The cost is one `wasmparser` pass over an
  artifact already in memory.

  A module that fails validation is **not written**. Previously an invalid
  artifact reached disk and only failed later, in whatever consumed it.

### Fixed
- **The shared+rebase warning named "inputs" it could not have meant (#390).**
  A consumer whose every input carried relocation metadata was still told an
  input lacked it, and went auditing artifacts that were fine. Both that warning
  and the `Fusing N components...` line read the *flattened* component list,
  which gains an entry per nested sub-component — so two input files printed
  "Fusing 4 components". The warning now names the components it means and says
  outright that an unrecognised name is not one of your files; `input_count()`
  reports what the caller passed.

- **Releases are no longer published before their artifacts exist (#395).**
  `release.yml` creates the GitHub release itself, so a manual `gh release
  create` after the tag push published an empty release that the pipeline filled
  minutes later — and `compliance.yml`, which triggers on publish, uploaded its
  report into that window. v0.53.0 was fetched in exactly that state. Releases
  are now created as drafts and published only after their assets are uploaded
  and verified, and `release-assets-gate.yml` fails loudly if a published
  release lacks its platform binaries, checksums or signature bundle.

## [0.54.0] - 2026-09-05

### Fixed
- **A type reached through `use` is now sized exactly, never guessed (SR-72,
  #393)** — and the guess it replaces was producing **silently wrong results**,
  not just a refusal.

  WIT's `use types.{torque}` compiles to an instance-export alias. meld's type
  resolution followed `Defined` and `ExportAlias` chains but stopped there, so
  every `use`d record was unresolvable — and an unresolvable type was sized as
  **4 bytes**. That number is plausible, which is exactly what made it
  dangerous. One guess, two very different symptoms:

  - **Cross-memory (`--memory multi`)**: the return-area size defaulted to 8, so
    a 16-byte record was copied as 8. The fused module **validated, ran without
    trapping, and returned a value with its later fields zeroed**. In the
    regression fixture that is 7 instead of 26.
  - **Same-memory (`--memory shared`)**: the resolver recorded a size only when
    it exceeded 4, so the size stayed unknown and the SR-71 bridge refused. That
    refusal is the only reason the defect was visible at all — the "never guess
    the size" guard added in v0.53.0 turned a silent corruption into a report.

  Instance types now have their exported value types captured at parse time,
  **including the local type index a type export itself allocates**. Omitting
  that allocation resolves the first exported type correctly and every later one
  wrongly; falcon's `types` interface exports two, which is what caught it.

  Sizes are now recorded when the type is *exactly sizeable* rather than inferred
  from the magnitude of a possibly-guessed result, and an unknown return-area
  size is a hard error on every adapter path — including the cross-memory one,
  where it was previously `unwrap_or(8)`.

  Reported by jess against falcon's cascade, where all five boundaries carry
  `use`d records. Those five now fuse and validate; before this they were
  silently truncating on the only path that appeared to work.

## [0.53.0] - 2026-09-02

### Fixed
- **A same-memory boundary whose calling conventions differ is now bridged
  (SR-71, #390)** — `meld fuse --memory shared` exited 0 while emitting a core
  module that failed `wasm-tools validate`, whenever a wired cross-component call
  carried a record through linear memory.

  `--memory shared` makes every boundary `Direct`, and the `Direct` lowering
  assumed "same memory" implied "same signature". It does not. The Canonical ABI
  switches a side to an indirect convention whenever a value exceeds a flattening
  limit, so a returned record leaves the two sides typed differently — the caller
  lowered to `(params..., retptr) -> ()`, the callee lifted to
  `(params...) -> i32`. meld typed the adapter from the **callee** and forwarded
  the params verbatim, and on top of that wired the caller straight to the callee
  (#304 inlining). Both emit a `call` whose operands do not match the callee,
  producing `values remaining on stack at end of block` or — where a flattened
  `f32` record met an `i32` pointer — `expected f32, found i32`.

  The `Direct` path now types the adapter from the **caller's** import and emits
  a bridge: call the callee, then `memory.copy` its return area to the caller's
  return-area pointer. Because both sides are in one memory this needs no
  `cabi_realloc` and no pointer fixup, so it is a much smaller emitter than the
  cross-memory `generate_retptr_adapter` — which already handled this shape, and
  is why `--memory multi` always validated. A bridge is no longer inline-eligible;
  the `#304 INVARIANT` required the inline guard to be a superset of the Direct
  generator's complex-branch trigger, and it was not.

  **This is on the call axis, not the memory axis.** The defect was reported
  against `--address-rebase` and `--pack-rebase`, but rebasing is not involved:
  `--memory shared` alone reproduces it. Those flags only appeared alongside it
  because SR-56 (overlapping data segments) and the path-F relocation gate
  require them on real inputs.

  A signature mismatch meld cannot bridge soundly — an indirection inside the
  results, a `post-return` that would free what they point at, resource handle
  conversions, or an unknown return-area size — is now a hard error naming the
  boundary and the reason, rather than an invalid module at exit 0. The
  return-area size is never guessed: it is unrecorded both when the area is small
  and when the callee's lift info was not found, and over- or under-copying are
  both memory bugs.

### Added
- As defense in depth, the wiring step refuses to rewrite a caller's import to
  any function whose type differs from that import, whenever the caller's type is
  known. The check is unreachable while the lowering seam is correct; its potency
  was established by disabling the bridge dispatch and observing the hard failure
  in its place.

## [0.52.0] - 2026-08-19

### Added
- **Per-module memory placement is attested and observable (SR-70, ADR-7)** —
  meld now records, for each module it places into a fused address space, where
  it landed (`base`), how much was reserved for it (`reserved`), and **by which
  rule**: `packed` (SR-57 used-extent compaction), `shared-stack` (SR-66) or
  `page-granular`. The records are carried in the fusion attestation and printed
  by `meld fuse --explain`. Together with the per-boundary call records added in
  v0.51.0, this completes ADR-7's requirement that each fused strategy be
  declared, attested and observable — on both the call and the memory axis.

  **The rule reported is the one that actually applied, not the one requested.**
  This matters for a case that was previously invisible: a module fused under
  `--pack-rebase` that cannot be compacted — because it publishes no
  authoritative `__heap_base` marker, or holds a passive/no-data region whose
  used extent cannot be measured (SR-65) — falls back to a page-granular stride.
  That fallback is sound, but until now a caller could request a compact
  single-address-space layout, receive full 64 KiB pages per module, and have no
  way to observe it from the artifact. This is not hypothetical: the marker was
  verified absent on published falcon 1.133.0 artifacts, so a supplier rebuild
  that drops it silently costs the compaction an MCU image depends on. Now both
  `--explain` and the attestation say `page-granular`, per module.

  Under `--memory multi` no placement records are produced: each module keeps its
  own memory, so there is no placement decision to record, and the attested
  `memory_strategy` already states which isolation model is in force.

Fusion behaviour is unchanged — the records are observation only, and like the
rest of the attestation they sit outside the bytes covered by the artifact hash.

## [0.51.0] - 2026-08-19

### Fixed
- **Shipped artifacts recorded almost no build configuration (SR-28 / SR-69)** —
  a traceability defect. SR-28 requires every `FuserConfig` field to be recorded
  in the fusion attestation so an auditor holding only the artifact can
  reconstruct how it was fused. The parameter-recording code, however, sat behind
  the optional `attestation` (wsc) Cargo feature, which **release builds do not
  enable** — so every published meld artifact recorded nothing beyond the memory
  strategy. In particular `--share-stack` (which carries a documented soundness
  envelope), `--pack-rebase`, `--address-rebase` and `--profile` were all
  **unattested**: an artifact could not be shown to have been built with, or
  without, them.

  **Artifacts produced by v0.50.0 and earlier therefore carry no configuration
  attestation.** If you rely on meld attestations as audit evidence, artifacts
  must be re-fused with v0.51.0 or later to record the build configuration.

  The build configuration is now recorded on the default (shipped) path as a
  typed `parameters` object — deliberately not a map, so its key order is fixed
  by declaration and stays byte-stable under `--reproducible`. SR-28 completeness
  is additionally enforced **at compile time**: the parameter-building function
  destructures `FuserConfig` exhaustively, so adding a config field fails the
  build until it is recorded or explicitly acknowledged as not a build parameter.
  The previous SR-28 sentinel asserted against a map it built inline in the test,
  which is why three fields had already slipped past it; it now asserts against
  the real serialized attestation.

### Added
- **Per-boundary strategy is attested and observable (SR-69, ADR-7)** — meld now
  records one entry per fused cross-component call: the caller/callee component
  and module, the callee function and interface, the call-lowering class chosen
  (`direct` / `memory-copy` / `transcode` / `async-lift`) and how the call was
  **actually wired** (`inlined-direct` / `widening-wrapper` / `thunk`). This
  satisfies ADR-7's requirement that each boundary's strategy be declared,
  attested and observable rather than inferable only from aggregate counts.

  The wiring field is captured at the wiring step rather than from the
  call-lowering seam's inline *eligibility*, because a widening wrapper takes
  precedence over inlining — eligibility alone would misreport what shipped.

- **`meld fuse --explain`** — prints those per-boundary decisions, with a tally of
  how many boundaries are direct / memory-copy / transcode / async-lift and how
  many were wired with nothing interposed. The same records are embedded in the
  attestation, so a shipped artifact can be audited after the fact.

Neither addition perturbs artifact hashes: the attestation hash is computed over
the module with the attestation and provenance sections stripped.

## [0.50.0] - 2026-08-19

### Added
- **`--profile safety`: refuse to infer safety-relevant properties (SR-68, #386)**
  — ADR-7 gave meld a dual identity (the generic RFC-46 reference fuser *and* a
  sealed-safety product, both first-class) and specified two attested profiles;
  this adds the signal that separates them. Under `--profile safety` every
  safety-relevant property must be **stated**, and inferring one is a hard error
  (`Error::SafetyProfileViolation`) rather than a warning. First enforced
  property (ADR-4, "explicit, not auto"): the **memory strategy** — `--memory
  auto` is refused, because it selects the inter-component isolation model, which
  decides whether a fault in one component can reach another component's state.
  The check runs *before* fusion, so a violation is a build-configuration error
  that cannot depend on input shape or leave a partial artifact.

  `--profile ecosystem` (the default) is **unchanged** — nothing breaks. The
  profile *gates*, it never transforms: a build that succeeds under `safety`
  emits byte-identical output to the same explicit invocation under `ecosystem`.
  A profile was needed rather than "strict when attested" because `attestation`
  defaults on and `--memory` defaults to `auto`, so "attested + auto" is the
  ordinary invocation. See `meld docs profiles`.

### Fixed
- **`--memory shared --address-rebase` no longer cries wolf (#386)** — it warned
  "UNSOUND" unconditionally, including for `--emit-relocs` inputs where it is
  not, and which is the path `--pack-rebase` (SR-57) and `--share-stack` (SR-66)
  are built on and that the falcon supplier validated on real components (#370).
  The text predated the reloc *consumer* (#326→#340): a reloc-covered input is
  rebased at the source point, so a pointer computed from it is correct by
  construction. The warning now fires only when an input actually lacks reloc
  metadata — where the residual risk is real and was already reported precisely,
  per-module, by the address strategy.
- **`MemoryStrategy::Auto` documentation contradicted the implementation (#386)**
  — the public rustdoc described Auto resolving to shared memory + rebasing,
  which it has never done since #326. Corrected, along with the module-level docs
  and a dangling reference to a function that does not exist.

### Changed
- `Auto` now **reports** the single-address-space build that the inputs would
  support (naming the explicit flags) instead of silently leaving it undiscovered
  — and still never escalates to it. Escalating on "inputs look reloc-covered"
  is ruled out permanently: the probe proves reloc *presence*, not *coverage*
  (undecidable in general, #339), and a safety tool should not move to the
  stricter-contract strategy on its own.

## [0.49.0] - 2026-08-14

### Added
- **`--share-stack` call-topology envelope gate (SR-67, #382)** — the shared
  shadow-stack region (SR-66/#380) is sized `max_i(sp_i)`, sound only while at
  most one stack is live at a time. Since `mcu_dissolve::coalesce_stack_pointers`
  collapses every `__stack_pointer` across all components *and modules* onto one
  survivor, the region is per-module and a call from one memory-bearing module
  into another chains their stacks in it. meld now analyses the fused-set call
  graph — nodes `(component, module)`, edges = every cross-module function call
  (`adapter_sites` ∪ function-kind `module_resolutions`), weighted by `sp` — and:
  no cross-module edges → sound, silent (the gale/F100 shape); an acyclic DAG
  whose worst root-to-leaf `sp`-sum exceeds the region → `log::warn` naming the
  chain and the required sum; a call **cycle** → hard-fail (unbounded live
  stack). This is the mechanical form of the self-check the falcon supplier
  proposed on #370 ("a seam that vanishes from the residual imports is a
  component now calling a sibling"), done more precisely than an external
  undefined-symbol diff. Not a blanket refuse — the orchestrator composition
  (sound at `max_i(orchestrator + driver_i)`) is warned, only a cycle is refused.
  A local Mythos delta-pass hardened it (per-module granularity; the pure graph
  engine verified against missed-cycle / undercount attacks). Known narrow gap
  (documented): a resource-destructor call routed via handle tables is not seen.

## [0.48.0] - 2026-08-14

### Added
- **`--share-stack`: collapse N per-provider shadow stacks into one shared
  region (SR-66, #380)** — the last MCU-fit gap after `--pack-rebase` (#370).
  Even packed to `align16(__heap_base)`, each fused provider still carried its
  own dead `[0, __stack_pointer)` shadow-stack reservation; N providers reserved
  N stacks for state only one uses at a time (gale's F100 8 KiB SRAM budget
  missed by ~140 B on exactly this). `--share-stack` reserves ONE region of
  `max_i(sp_i)` at fused base 0 and packs each provider's data (which begins at
  `sp_i` under a stack-first layout) directly above it — `base_i =
  align16(max sp) − sp_i` (a uniform `+base` shift, so the reloc rewriter is
  untouched), `stride = align16(extent_i − sp_i)` — coalescing every
  `__stack_pointer` onto one survivor whose init is rewritten to the region top.
  Measured on the F100 shape: the packed footprint of three thin drivers is
  8345 B (over budget) vs 4249 B shared (under, with margin). Builds on
  `--pack-rebase` (implies it, requires `--memory shared`).

  Hard-fails **loudly, never silently** unless every provider carries a
  `__stack_pointer` marker (mutable `i32` const, export table or name section)
  AND a `__heap_base` marker AND is stack-first (all active data `>= sp`) AND
  `sp <= extent` AND is not a bulk-memory-op provider lacking reloc metadata (a
  local Mythos delta-pass found that such a provider's sp-derived bulk operand
  would be silently mis-rebased under the shared un-rebased stack). Sound only
  under the documented envelope — providers non-reentrant, single-threaded,
  mutually-non-calling, one-live-at-a-time — and needs a stack-first supplier
  build (`-Wl,--stack-first`, plus the existing `-Wl,--export=__heap_base` /
  `--emit-relocs`). See `meld docs share-stack`.

## [0.47.0] - 2026-08-13

### Fixed
- **`--pack-rebase` no longer silently under-reserves `.bss` / static arenas
  (SR-65, #370)** — it packed by the active-data-segment extent only, so a
  component whose accessed memory (a zero-init `.bss` region or relay's bounded
  static arena) extends above its last data segment was under-reserved, and
  SR-56's overlap check is active-data-only so the cross-component collision
  wasn't caught — silent corruption (confirmed on the real falcon components: a
  65440-byte arena tail invisible to the data scan). Compaction below the
  declared page count now **requires an authoritative `__heap_base` marker**
  (defined immutable `i32` global, read from the export table or name section);
  absent it, meld **falls back to page-granular and warns** (`-Wl,--export=__heap_base`),
  never silently under-reserving. `declared` (initial pages) caps the extent only
  for a **defined** memory; for an **imported** memory it is a floor. A local
  Mythos delta-pass caught + closed an imported-memory under-reserve regression
  in the first cut. Compaction of published artifacts is gated on suppliers
  retaining `__heap_base` alongside `--emit-relocs`.

### Added
- **`meld docs` — embedded, queryable documentation (SR-64)** — topics compiled
  into the binary (offline). `meld docs` lists topics, `meld docs <topic>` shows
  one, `--grep <q>` searches, `--format json` for machine queries, and
  `meld docs check --coverage --strict` asserts every subcommand has a topic (a
  CI gate). Models `rivet docs` / varve's REQ-DOCS-001.

## [0.46.0] - 2026-08-13

Traceability close-out and verification depth. **No production behavior change** —
this release closes the V on the foundational requirements and deepens the
verification evidence.

### Added
- **Rich witness MC/DC gate (SR-62)** — a rustc-built leap-year fixture whose
  DWARF and short-circuit branch chain survive fusion, so the witness CI gate now
  recovers a genuine **2-condition MC/DC decision on the fused output** (masking +
  unique-cause), not just branch coverage. A `--dwarf strip` negative control
  (0/0 decisions) drives it red — the gate bites on decision *recovery*.
  *Correction, 2026-12-24:* withdrawn as MC/DC evidence (witness#358).
- **Direct tests for SR-8 / SR-14 / SR-18** — mutation-verified structural tests
  for the function base-offset calculation, adapter memory-index direction, and
  adapter instruction ordering (upgrading SR-18 from inspection to mechanically
  checked).

### Changed
- **Traceability V closed on the foundational requirements** — SR-1..18 and SR-36
  moved `implemented` → `verified`, each grounded in a real passing test or Rocq
  proof, and **all 63 sw-reqs now carry a typed `verifies` link** (SWV-54..75),
  machine-enforced by `rivet validate`. SR-44 (enforced req→verification trace)
  advanced to `implemented` — its verifies-trace part is complete; the STPA
  constraint-coverage remainder stays open.
- **Requirement-text corrections** (the new tests surfaced these) — SR-8's
  "(imports + defined) per-component block" wording (impossible in a flat wasm
  index space) and SR-14's over-broad argument-side load/store clause were amended
  to match the correct implementation.

### Tracker
- Closed #344 (ordeal, shipped v0.45.0); narrowed #302 / #301 to their remaining
  gaps.

## [0.45.0] - 2026-08-13

Verification-hardening release: wasm-level CI gates on fused output, an
SMT-proof harness for the const-expr folder, and a differential oracle for the
MCU embedder seam. No production behavior change — this release adds evidence.

### Added
- **`ordeal` SMT proof harness for const-expr folding (SR-60, #344)** — meld's
  shipped extended-const fold (`fold_extended_const_i32/i64`,
  `eval_ext_const_i32_with_base`) is now equivalence-checked against a
  certificate-checked QF_BV SMT reference (`ordeal`), closing the #338
  silent-miscompile class by proof: `prove_equiv` must return UNSAT with a
  re-checked LRAT certificate for every generated extended-const, and negative
  controls symbolically refute the #338 truncation. Discrimination proven by
  mutation (wrapping→saturating at each fold site turns the harness red).
- **scry abstract-interpretation CI gate (SR-61, #302)** — `scry-gate.yml` runs
  `scry-viz check` on a fused core module (well-formed program points + call
  edges), catching structural corruption the wasm validator does not.
- **witness MC/DC CI gate (SR-62, #302)** — `witness-gate.yml` instruments a
  fused import-free seam fixture and gates on 100% branch coverage with zero
  unresolved MC/DC gap rows. Day-one this is a pipeline + no-regression gate;
  rich multi-condition MC/DC needs a rustc-built fixture (follow-up).
  *Correction, 2026-12-24:* withdrawn as MC/DC evidence (witness#358).
- **Embedder-arena seam differential oracle (SR-63, #301)** — proves the
  `env::__cabi_arena_realloc` grow-free MCU seam survives fusion: the import is
  retained (deduped to one), and fused execution matches unfused on return
  values, pointer sequence, and in-memory placement (host arena via wasmtime
  `Linker`). Synthetic-WAT scope; the forked-toolchain artifact path is a
  documented follow-up.

## [0.44.0] - 2026-08-12

Two silent-corruption fixes in the cross-component adapter and the shared-memory
rebase path, both closing demonstrated divergences with hard runtime oracles.

### Fixed
- **Fixed-size / large-params calls returned all-zeros (SR-58, #371)** — a
  cross-component call with flat params > 16 AND flat results > 1 uses the
  combined `(params_ptr, retptr)` convention; it matched the retptr heuristic and
  was routed to an adapter that never copied the params buffer across memories,
  so the callee read its parameters from its own memory at the caller's address →
  all-zeros. The output validated (silent). The retptr adapter now performs the
  cross-memory params-area copy (with pointer-pair, inner-resource, and borrow
  fixups) in the combined convention. Shapes it cannot bridge (3-component borrow
  chains; nested `list<string>`/`list<list<_>>` inside a >16-param buffer) now
  **fail loud** instead of emitting silently-wrong code.
- **Static-PIC global initializers were emitted un-folded (SR-59, #339)** — a
  global initialized `__memory_base + N` (the real PIC toolchain shape) was not
  folded to the module's placed address after fusion, producing a module wasmtime
  rejects (`constant expression required: global.get of locally defined global`).
  `convert_init_expr` now applies the #353 base-fold to global initializers.

### Changed
- **Loud acceptance under `--memory shared --address-rebase` (SR-59, #339)** —
  when meld accepts a no-reloc, non-zero-base module with a code section (the
  path-F carve-out), it now warns that an absolute address used only as a value
  will not be rebased, and names `--emit-relocs`. This is observability, not a
  detector — a precise "is this const an address" test is undecidable without
  relocations. Corrects SR-48's overstated "shall HARD-ERROR" wording to match
  the shipped carve-out.
- **Clearer `memory.grow` rejection (#299)** — the diagnostic now names the
  remedies (grow-free embedder-arena build, or `--memory multi`).

### Known / residual (documented, not fixed)
- Bare no-reloc absolute-const globals, address-as-value under no relocs, and the
  operand-swapped `i32.add(N, global.get $defined_base)` PIC form remain
  undecidable-or-unobserved residuals (#339 stays open). The last fails loud at
  instantiation, never silently.

## [0.43.0] - 2026-08-12

Single-address-space (MCU) memory hardening for `--memory shared` (#370):
overlapping data segments become a loud error, and a new opt-in compact
rebasing mode makes thin components fit an MCU's SRAM.

### Added
- **`--pack-rebase` — compact used-extent rebasing (SR-57)** — an opt-in
  rebasing mode that places each fused component at its 16-byte-aligned used
  data extent (the max active data-segment end) instead of its declared page
  count, and sizes the merged memory to the packed total. Page-granular
  `--address-rebase` reserves ≥64 KiB per component, so three thin drivers need
  ≥3 wasm pages even though each uses a few hundred bytes — 16× too big for an
  8 KiB MCU. `--pack-rebase` packs them into one page, disjoint and smaller than
  today's overlapping `--memory shared` output. Implies `--address-rebase` and
  requires `--memory shared`. OPT-IN and sound only for components that address
  nothing above their last data segment (no separately-addressed `.bss`, no
  heap, no computed pointers) — the thin scalar-in / scalar-out driver case.
  Modules whose used region is invisible to a data-segment scan — passive
  segments (runtime `memory.init`) or a memory with no static data at all —
  fall back to page-granular placement (safe but not compacted).

### Fixed
- **Overlapping data segments in the fused output are now rejected (SR-56)** —
  `--memory shared` without `--address-rebase` merged memories but shifted no
  offsets, so every input's `.rodata`/`.data` at the wasm-ld base 1048576
  collided in one memory; active segments apply in declaration order, so the
  later silently overwrote the earlier — a clean exit 0 with corrupted data
  (#370). meld now detects overlapping active data-segment ranges in the
  EMITTED core module and hard-fails regardless of flags, naming
  `--address-rebase` / `--pack-rebase` as the remedy. The check is local to the
  output, so it catches any merge path that forgets to rebase.

### Safety / traceability
- LS-M-12 (loss scenario), SR-56 + SR-57 (verified), SWV-46 + SWV-47.
  Falsification: fuse two components with data at the same base under
  `--memory shared` — before, exit 0 with overlapping segments; now a hard
  `OverlappingDataSegments` error. Fuse three reloc-bearing thin components
  under `--pack-rebase` — the merged memory is 1 page (was 3) and each reads
  back its own data on wasmtime.

## [0.42.0] - 2026-07-23

ADR-7 path-H — the ABI/linking-strategy architecture — landed in full, plus two
new fusion capabilities and safety hardening.

### Added
- **Multiply-instantiated module support (RFC-46 Q1)** — a component that
  instantiates the same core module more than once now fuses (under explicit
  `--memory multi`) with each instance allocated independent
  functions/memory/tables/globals, instead of being rejected. A pre-resolve
  core-instance topology normalization turns N instantiations into N distinct
  modules, reusing the merger's proven per-module index-remapping (SR-55).
- **Static-PIC data/element offset folding** — meld consumes PIC /
  shared-everything inputs and statically folds a `__memory_base`-relative
  segment offset (`global.get $base` and the extended-const `base + N` shape)
  to a concrete `i32.const` once the base becomes a defined constant after
  fusion, so the output is valid for wasmtime, not just wasm-tools (#353).
- **Same-memory string transcoding** — a mixed-encoding call under
  `--memory shared` now transcodes correctly within the one shared memory,
  instead of hard-failing (#361).

### Changed
- **ADR-7 path-H architecture** — the merger's per-boundary decisions are now
  pluggable seams: the address strategy (`address_strategy`, inc 1) and the
  call lowering + inline decision (`adapter::call_lowering`, inc 2), each
  extracted behavior-preservingly and unit-tested as a truth table (#354).

### Fixed
- **Multiply-instantiated safety-claim gap (#364)** — support is gated to the
  execution-verified `MultiMemory` case; `SharedMemory`/`Auto` reject (their
  independence is unverified), so shipped behavior matches SR-31/SR-55.
- **Silent same-memory cross-encoding miscompile (#360/#361)** — the sync twin
  of the async cross-encoding guard: mixed-encoding same-memory calls no longer
  deliver bytes in the wrong encoding.

**Falsification:** if a multiply-instantiated module fused under `--memory multi`
shared mutable state between instances, `multiply_instantiated_runtime` fails
(the second instance's counter would observe the first's writes); if a static-PIC
`base + N` data offset were left un-folded, `pic_extended_const_353` fails
(wasmtime rejects the fused module); if a same-memory UTF-8→UTF-16 call skipped
transcoding, `adapter_safety::test_361_same_memory_utf8_to_utf16_transcoding`
returns the wrong sum.

## [0.41.3] - 2026-07-17

Correctness patch for the `--component` output path.

**Falsification:** if a bare world export lifted with the wrong (or empty)
signature again, `component_bare_export_355.rs` fails (invalid component /
wrong arity); if a component exporting ≥2 interfaces mis-bound an export,
`component_multi_interface_instance_idx.rs` fails.

### Fixed
- **`fuse --component` emitted an invalid component for non-empty export
  signatures (#355).** Bare *world* exports (e.g. `world root { export get-b:
  func(i: s32) -> u32 }`) were all lifted with an empty `(func)` component type,
  so `wasm-tools validate` rejected the output ("lowered parameter types [] do
  not match the core function") — silently, after printing "Fusion complete!".
  Three latent defects underlay it: the parser did not record func export-aliases
  (compacting the component-function index space so lookups mis-resolved); the
  wrapper never terminated a no-result func type (truncating it); and the
  bare-export emitter advanced the func index by 1 per export while each export
  also binds an export-alias, shifting every export onto the previous one's type.
  Now each export lifts with its real signature and the output validates.
  **Falsification:** `component_bare_export_355.rs` fuses the exact fixtures and
  asserts a valid component + correct per-export arities (get-b (1,1), set-b
  (2,0), ptr-b (0,1)); the standard interface-export path is unaffected.
- **A component exporting ≥2 interfaces bound the wrong instance to the 2nd+
  export (found by the #355 Mythos pass).** The interface-export loop advanced
  the component-instance index by 1 per exported interface, but exporting an
  instance also binds an export-alias index — so the second and later interface
  exports referenced the previous interface's alias and silently exported the
  wrong functions (the output still validated). Now advances by 2.
  **Falsification:** `component_multi_interface_instance_idx.rs` fuses a
  two-interface component and asserts each exported interface resolves to its own
  functions.

## [0.41.2] - 2026-07-16

Soundness patch: stale relocation metadata can no longer silently miscompile
shared-memory fusion.

**Falsification:** if a producer's drifted `reloc.CODE` site slipped through
un-rebased again, `test_351_stale_reloc_offsets_hard_error` fails — it fuses the
exact reproducing components and asserts the hard `MisalignedReloc` at code
offset 42, while the consistent-reloc oracle still rebases correctly.

### Fixed

- **Stale `reloc.CODE` offsets no longer silently miscompile shared-memory
  fusion (#351, soundness backstop).** A producer that relaxes address
  immediates from 5-byte-padded to minimal LEB128 without rewriting `reloc.*`
  offsets in lockstep (clang 22.1.4 + wit-component 0.245.1; upstream
  pulseengine/wasm-tools#3) leaves each reloc site drifted by +2 bytes per
  preceding memory-address reloc. Under `--memory shared --address-rebase` a
  drifted site could land past its operator and be silently skipped — e.g. a
  `ptr = &data[0]` `i32.const` left un-rebased, aliasing another component's
  memory (grounded runtime bug on v0.41.1: `ptr-b` returned `65536` instead of
  the rebased `196608`). meld now verifies every `R_WASM_MEMORY_ADDR_*` site
  lands on a rebasable immediate and hard-fails with `MisalignedReloc` rather
  than emit a plausible-but-wrong module. **Falsification:**
  `test_351_stale_reloc_offsets_hard_error` fuses the exact reproducing
  components and asserts the hard error at code offset 42; the working-path
  oracle (consistent relocs) still rebases correctly. Drift-tolerant *correct*
  rebasing (so such inputs fuse rather than fail) is tracked as a follow-up.

## [0.41.1] - 2026-07-15

Reproducibility patch: `--reproducible` output no longer depends on the input
file path.

**Falsification:** if the input path leaked into the output again,
`test_reproducible_attestation_is_byte_stable` fails — it now asserts that
byte-identical input under two different paths fuses to the same sha, while the
non-reproducible control still differs.

### Fixed

- **`--reproducible` was still path-dependent (#341).** #325 removed the
  random-UUID/wall-clock nondeterminism, but the caller-supplied component name
  (the CLI passes the input file *path*) still leaked into the output via the
  attestation input descriptor and the provenance `component_id`, so
  byte-identical components at different paths fused to different sha256s. Under
  `--reproducible`, the input identifier is now the positional `component-{index}`
  (path/filename-independent); the input's content stays pinned by its sha256.
  Two CI checkouts / temp dirs fusing the same component now agree — restoring
  the re-verifiable, sigil-signable attestation the jess/Pixhawk first-flash
  image set needs.

## [0.41.0] - 2026-07-15

MCU-dissolve completion + a const-expr correctness fix. v0.40.0 made
`--memory shared` *correct* (addresses rebased, #326); this release makes the
fused node *cleanly dissolvable* on a real MCU and fixes a silent miscompile of
the position-independent const-expr shape that lowering relies on. Together with
#326, gale's gust:os node fuses **and** dissolves with no hand WAT surgery.

**Falsification:** if SP-coalescing regressed, `shared_stack_pointer_runtime_non_clobber`
(two providers' frames alias) fails. If the `cabi_realloc` drop deferred a *live*
grow, `live_internal_grow_keeps_realloc_and_hard_errors` fails. If the const-expr
truncation returned, `test_338_multimodule_const_first_embedded_globalget_remaps`
(reads the un-remapped base 5100 instead of 1100) fails.

### Added

- **`--memory shared` MCU-dissolve fixups (#334).** A post-merge pass coalesces
  the N per-component `__stack_pointer` globals into one shared shadow stack
  (leaving them separate is unsound — providers clobber each other's frames) and
  drops the dead wac lowered-import shim trampoline's keep-alive export so synth
  DCEs it. The fused node now lowers with zero closed-world/shadow-stack
  warnings. SP detection uses only the authoritative `__stack_pointer` name (an
  init-value heuristic was rejected — it could mis-coalesce unrelated globals).
- **Vestigial `cabi_realloc` drop (#298).** When a component boundary is fully
  internalised (core output, no adapters, all lifts scalar) AND the allocator is
  provably dead, `meld fuse` drops the `cabi_realloc*` exports and defers the
  dead `memory.grow` — unblocking the lean `--memory shared --address-rebase`
  fuse (which otherwise hard-errors on `memory.grow`). A call-graph reachability
  gate ensures a component that allocates internally keeps its allocator and the
  clean compile error rather than trapping at runtime.

### Fixed

- **Silent miscompile of `global.get` extended-const exprs (#338).** `meld fuse`
  truncated any wasm-2.0 extended-const expression containing a `global.get`
  (both `base + N` and `N + base`) to just `global.get $base`, dropping the
  arithmetic — corrupting global initializers and data/element-segment offsets
  (the PIE `__memory_base + N` shape). The full expression is now preserved and
  re-emitted with global indices remapped; a load-bearing ordering fix ensures
  the imported-global remap is populated before init-exprs are converted.

## [0.40.0] - 2026-07-11

MCU-lowering release: `fuse --memory shared` is now **sound** for relocatable
inputs. This is the address-rebasing keystone that the v0.38.0 soundness gate
was holding the line for — single-address-space fusion no longer silently
corrupts memory (#326).

**What changed:** when meld places a component's linear memory at a non-zero
base in a shared address space, it now consumes that module's relocation
metadata (`linking` + `reloc.CODE`/`reloc.DATA`, as produced by `-C
link-arg=--emit-relocs`) and rebases every `R_WASM_MEMORY_ADDR_*` site — code
address literals and inline data pointers — by the module's base. A `--memory
shared` input that lacks the metadata and performs direct memory access now
hard-errors instead of emitting a colliding module. The input contract is
**relocatable**, not PIC: a Component-Model core may import only functions, so
`wasm-tools component new` rejects a PIC/dylink core (ADR-6).

**Falsification:** if the rebasing regressed, `test_326_reloc_const_rebasing_end_to_end`
(fuses two components and asserts, via wasmtime, that an absolute address
literal resolves to `base + addr` at runtime) would fail. If the hard-error gate
regressed, `test_326_shared_rebase_without_relocs_hard_errors` would fail. If the
legacy bulk-only dynamic rebasing regressed, `test_address_rebasing_end_to_end`
would fail.

### Added

- **Sound `fuse --memory shared` via relocation-metadata consumption (#326).**
  New `reloc` module hand-parses `linking` v2 + `reloc.CODE`/`reloc.DATA` (the
  wasmparser readers were dropped upstream). The rewriter rebases flagged
  `i32.const`/`i64.const` address literals and inline data pointers through the
  per-function offset map; consumed reloc sections are stripped from the output.
  memarg-offset rebasing moved from blanket to reloc-driven, which also fixes a
  latent over-rebasing of genuine struct-field offsets.

### Fixed

- **`fuse --memory shared` no longer silently corrupts memory (#326).** Absolute
  addresses in a relocated component (heap/shadow-stack pointers, `static mut`
  data, canonical-ABI buffer copies) are rebased into the shared window; the
  runtime datapoints that motivated this (a `list<u8>` buffer reading wrong
  bytes, a `static mut` store not persisting) are corrected for `--emit-relocs`
  inputs.

### Known limitations

- A **no-reloc** module that references an absolute address purely as a *value*
  (no load/store) still slips the hard-error gate (#339, Mythos Finding A — a
  sound fix needs data-flow analysis). This does not affect the supported
  `--emit-relocs` path. `memory64` shared inputs with 8-byte inline data
  pointers are rejected rather than mis-rebased.

## [0.39.0] - 2026-07-11

Debug-info fidelity release: two independent correctness fixes to what the
fused module reports about itself — the DWARF `.debug_line` table and the Wasm
`name` section. Both close the "point at the right function/line or drop the
entry, never point at the wrong one" invariant (SYS-7). No behaviour change to
the executable core; only the debug/observability sections are corrected.

This is the first slice of the v0.39.x line; the remaining MCU-lowering items
(#326 dynamic-address rebasing, #299, #298, #334) are deferred to a following
release.

**Falsification:** if the `.debug_line` relocation regressed, every emitted row
would no longer be guaranteed inside the fused code section —
`dwarf_331_line_rows_within_code_section_multi_source` asserts on a real
two-component fusion that every row address is `<=` the fused code-section end
and the row set is non-empty; it would fail. If the `name` section were copied
verbatim instead of index-remapped,
`accumulate_remapped_function_names_remaps_and_drops_unmapped` would fail — it
asserts a mapped entry is renumbered to its fused index and an unmapped entry is
dropped.

### Fixed

- **DWARF `.debug_line` row addresses are now rebased through the offset map
  (#331).** `DwarfHandling::Remap` previously relocated the DIE
  `DW_AT_low_pc`/high-pc/range/location attributes (the #319 trilogy) but
  carried each unit's line program over with *input-relative* row addresses, so
  a debugger or `pulseengine/witness` MC/DC map resolved instructions to the
  wrong source line (LS-D-1). `correct_line_programs` now rebuilds each unit's
  line program, running every row address through the same
  `AddressRemap::translate`, dropping any untranslatable row, and replicating
  the file/directory table in gimli's add-order so `FileId`s stay aligned with
  the DIE `decl_file` (including the DWARF v5 `file(0)`/`directory(0)` header
  seeding). On the repro, the max `.debug_line` row moved from `0xF8` (past the
  code) to `0xEC` (inside it) and `meld fuse --verify` is clean.
- **`name` custom section is coalesced and index-remapped under
  `--preserve-names` (#328).** Each input's `name` section was previously copied
  verbatim, so `Name::Function` entries carried the input's local indices and
  collided across inputs against the fused index space. The fuser now remaps
  every function-name entry through `MergedModule::function_index_map`, drops
  entries whose source index has no fused mapping, and emits a single coalesced
  `name` section (deterministically ordered via a `BTreeMap`).

## [0.38.0] - 2026-07-10

Correctness release: a **soundness fix** to the default memory strategy, a
**reproducible-build** flag, and the completion of the DWARF-verify trilogy.

**⚠ Default-behaviour change (#326):** `meld fuse --memory auto` (the default)
**no longer selects shared memory + address rebasing** — it always resolves to
multi-memory. The shared+rebase path was silently corrupting memory for any
component that addresses memory via computed pointers (see below). This
**supersedes ADR-4's prior "`Auto` is not flipped" decision** (that decision
assumed shared+rebase was a sound alternative isolation model; #326 proved it
corrupts). Consequence: default fused output now needs `wasm-opt
--enable-multimemory` and loses single-address-space (MCU) lowering until the
correct-rebasing follow-up lands; use explicit `--memory shared --address-rebase`
(now warns loudly) if you knowingly want the old behaviour.

**Falsification:** if `--memory auto` still selected shared+rebase for a
grow-free multi-memory input, `ls_m_11_auto_gates_unsound_shared_rebase` would
fail — it asserts multi-memory + two separate memories. If `--reproducible`
fusion were not byte-stable, `test_reproducible_attestation_is_byte_stable`
would fail (and its control asserts non-reproducible output *does* differ, so
the flag can't silently no-op). If the DWARF remap emitted a wrong length,
range, or location, `llvm-dwarfdump --verify` would report it — instead the
records+variants fixtures go from 1049 errors to 0.

### Added

- **`--reproducible` flag for byte-stable output (#325).** `meld fuse
  --reproducible` derives the attestation id from the output content and takes
  the timestamp from `SOURCE_DATE_EPOCH` (default epoch 0) instead of a random
  UUID + wall clock, so identical input yields an identical sha256 — a
  prerequisite for reproducible-build / supply-chain attestation. (Root cause of
  the nondeterminism was the attestation section, not fusion; the fused module
  was already deterministic.)

### Fixed

- **Shared-memory fusion silently corrupted memory (#326, LS-M-11) — GATED.**
  Address rebasing only relocated the static memarg offset (and bulk-memory
  ops), never the dynamic address operand of ordinary loads/stores, so
  computed-pointer access collided across components with no trap or error.
  `Auto` now gates this unsound path (→ multi-memory); explicit shared+rebase
  warns. SR-37 corrected (it had *required* the unsound preference); ADR-4
  superseded; the correct runtime dynamic-address rebasing in `rewriter.rs` is a
  tracked follow-up.
- **DWARF-verify trilogy complete (#319, #320/#321/#322).** `--dwarf remap` now
  rewrites `DW_AT_high_pc` lengths, `DW_AT_ranges` lists, and `DW_AT_location`
  lists to the fused layout — `llvm-dwarfdump --verify` goes from 1049 errors to
  0 on the records+variants fixtures.

### Changed

- **Tier-C meld→kiln execution seam (#297)** tracked to the current kiln-side
  blocker (E0BBB on kiln#375; kiln#364 + kiln#382/E5DC2 resolved upstream);
  meld's fused output is spec-valid throughout (runs on wasmtime 41). Test stays
  `#[ignore]`d pending kiln.
- Adopted rivet v0.22.0 release-handling as the pre-tag readiness gate (#318).

## [0.37.0] - 2026-06-26

Downstream-boundary release: meld now (a) emits machine-checkable **fusion
premises** for scry's abstract interpreter and (b) **explicitly recognizes**
embedder-provided passthrough imports for the gale#89 single-address-space MCU
lowering. Both are inc-1 producer-side increments; the heavy analysis (scry's
value-range work) and the component-wrap exposure stay downstream / tracked.

**Falsification:** if meld's `component-provenance` section diverged from the
SCPV v3 wire format scry consumes, scry's decoder would reject it — instead
scry v2.0.0 decodes it byte-for-byte (scry#63), and the previously-dead
meld↔scry boundary is live end-to-end. If `closed_world` were ever over-asserted
(claimed for a core that still imports), scry's soundness assumption would break;
it is the provably-sound zero-imports tautology, hardened through three
adversarial Mythos findings. If an embedder seam in the `pulseengine:embedder`
namespace were bound to a coincidental provider or rejected under strict
resolution, `ls_r_17_*` would fail — it passes.

### Added

- **SCPV v3 fusion premises for scry (#313 inc 1, #314).** The
  `component-provenance` custom section now carries `bounded_memory`
  (`!uses(memory.grow)`) and `closed_world` (zero imports) premises in a
  no_std/no-alloc-decodable binary format (43-byte header, little-endian).
  scry's fixpoint tightens with these fusion-unique facts; meld does **not**
  compute value ranges / constant args / dead params — those remain scry's
  abstract interpretation (SR-45). scry v2.0.0 ships the matching consumer.
- **Explicit embedder-passthrough recognition (#301 inc 1, #315).**
  `EMBEDDER_PASSTHROUGH_NAMESPACE` (`pulseengine:embedder`) +
  `is_embedder_passthrough()` — package-namespace match, version-tolerant, no
  prefix false-positives. The resolver recognizes these embedder-provided seams
  (e.g. `pulseengine:embedder/arena`'s `__cabi_arena_realloc`) as intentional
  passthrough: never bound to a fusion-set provider, exempt from the strict-mode
  unresolved-import error, preserved into the fused core for the embedder to bind
  at native link / synth dissolve (gale#89). LS-R-17.

### Changed

- `provenance::to_bytes()` is now infallible (`Vec<u8>`) — the SCPV v3 binary
  encoder cannot fail, so the fusion path no longer threads a serialization
  `Result`.

### Fixed

- **SCPV decoder DoS (Mythos #314).** `from_bytes` bounds the entry-count
  allocation by remaining input length, so a hostile `count = u32::MAX` can no
  longer force a multi-GiB `Vec::with_capacity`.

### Safety

- **LS-R-17** (approved): embedder-provided import mis-bound or rejected during
  fusion (UCA-R-3, H-1/H-3.1) — mitigated by explicit namespace recognition,
  pinned by `ls_r_17_embedder_passthrough_survives_strict_resolution`.
- `closed_world` reduced to the provably-sound zero-imports tautology after
  three adversarial Mythos findings (two soundness over-assertions + the DoS).
- **Carried gap:** `fuse --output component` (P2 wrap) still *rejects* embedder
  passthrough imports at `component_wrap.rs:1084`; #301 inc 2 (an
  `EmbedderPassthrough` arm) is tracked and needs a `wasm-tools#2`
  `--import-passthrough` fixture to gate end-to-end. The core-module path
  (the gale#89 lowering target) preserves them correctly.

## [0.36.0] - 2026-06-25

Traceability-enforcement release (catches up the planned v0.35.0 — its SR-43
opaque-rep work ships here). No library code change: this release closes the
ASPICE V-model so requirement→verification is a typed, mechanically-enforced
trace rather than a rendered matrix. `rivet validate` goes from 77 errors to
**PASS (0 errors)** on the #570-fixed rivet (shipped in rivet v0.19.0).

**Falsification:** if any requirement lacked a typed verification backlink, or
any STPA/derives-from link pointed at a wrong-typed or missing target, `rivet
validate` would FAIL. It passes — every one of the 44 sw-reqs and 11
system-reqs carries a `verifies` backlink, 0 requirement-verification gaps.

### Added

- **Full ASPICE SWE/SYS tier migration (SR-44, #311).** New upstream tier —
  2 stakeholder-reqs + 11 system-reqs (`safety/requirements/system-requirements.yaml`).
  All 44 safety requirements flipped `requirement`→`sw-req`, each `derived-from`
  its system-req. STPA trace preserved on the sw-reqs (ADR-5 option A):
  `LS-*`→`mitigates`, `CC-*/SC-*`→`addresses-constraint` (declared in the new
  `schemas/meld-local.yaml`), GitHub-issue refs→`cited-source`.
- **Typed verification layer.** 44 `sw-verification` (SWE.6) +
  11 `sys-verification` (SYS.5) artifacts, each `verifies` its requirement,
  grounded in the existing tests/proofs (and the `golden_e2e` behavioural-
  equivalence harness for the system tier).
- **ADR-5** records the migration plan; **SR-43 opaque-rep drop oracle (#309)**
  and the **verification matrix (#308)** / **multi-memory lowering contract
  (#310, #300)** ship in this release.
- **3 STPA UCAs authored** (`UCA-F-2`/`UCA-F-3`/`UCA-CP-1`) that loss scenarios
  referenced but were never defined.

### Changed

- `compliance.yml` rivet pin bumped v0.15.0→v0.19.0 (carries the #570 parser
  fix + aspice@0.2.0) so the release compliance report consumes the new schema.

### Dependencies

- Requires rivet ≥ v0.19.0 to validate the artifact graph (the #570 YAML-parser
  fix; before it, `rivet validate` silently dropped trace edges and reported a
  false PASS).

## [0.34.0] - 2026-06-23

Adapter-inlining + isolation-model release. Honors the previously-dead
`inline_adapters` flag and commits meld to multi-memory structural isolation as
the dissolved-MCU path. The #304 Tier-5 change was clean-room adversarially
verified (SOUND) and passed the PR-time Mythos delta-pass gate (4/4 files NO
FINDINGS). Release plan landed in rivet (SR-42/43/44).

**Falsification:** if meld inlined a *non-identity* adapter (one that transcodes,
converts resources, or runs post-return), the cross-component runtime suites
would mis-execute or trap. They pass — including `golden_e2e` Tier-B behavioural
equivalence on the real wac-composed consumer→provider fixture, where ≥1 identity
adapter is inlined.

### Added

- **#304 — identity-trampoline adapter inlining (SR-42).** When a cross-component
  call edge resolves to a pure identity `Direct` adapter (`local.get*; call
  target; end` — no transcoding, resource conversion, or post-return), the
  caller's import is wired directly to the target instead of through the
  forwarding thunk; the dead thunk is left for loom to DCE. No re-index (all
  adapter index maps preserved). Fail-safe guard: `Direct && no resource ops &&
  callee_post_return.is_none()`. New `FusionStats.adapters_inlined`.
- **Release plan (rivet):** SR-42 [v0.34.0], SR-43 [v0.35.0, opaque-rep drop fix
  #305], SR-44 [v0.36.0, enforced requirement→test traceability #303].

### Changed

- **#300 — multi-memory structural isolation committed as the dissolved-MCU
  model (ADR-4).** `Auto` is unchanged but now emits a warning when it resolves a
  memory strategy on an attested build ("explicit, not auto" for functional
  safety). Multi-memory isolation verified to scale to N=3 components.
  `#298`/`#299` (shared-memory de-export) reclassified secondary; their
  oracle/verdict foundation rides along (inert, sound).

## [0.33.0] - 2026-06-17

Depth-2 nested-string transcoding release: closes the last gap of the #272
async cross-encoding campaign by implementing `list<list<string>>`
cross-encoding transcoding (#286), corrects an understated traceability claim
(#289), and fixes the recurring fuzz-CI runner-drift flake (#168). 5 PRs since
v0.32.0; each Tier-5 change adversarially Mythos-gated (REFUTED), no admin merge.

### Added

- **#286 — depth-2 `list<list<string>>` async cross-encoding transcoding**
  (#290 5d-pre, #291 RESULT, #292 PARAM). The async-lift nested-indirection
  patchers now recurse one level at codegen time: a `list<list<string>>` param
  or result is deep-copied/relocated and its *deepest* strings transcoded
  across the encoding boundary, in all 6 directions × {callback, stackful},
  instead of failing loud. Implemented as a type-carrying `Indirection`
  descriptor (5d-pre, behaviour-preserving) + per-depth disjoint local blocks
  with a shared transcode-scratch (only the deepest leaf transcodes, so the
  feared `l_new_ptr` collision is avoided structurally). Each increment was
  verified by a runtime-differential oracle (following the doubly relocated
  pointers) + a REAL-adapter `wasmparser::Validator` budget test, and an
  adversarial Mythos delta-pass (REFUTED across directions, aliasing, and
  empty-inner-list edges). This **closes #286** and completes the #272 campaign
  (all 6 directions × {flat, one-level, depth-2} × {params, results}).

### Fixed

- **#168 — fuzz-CI runner cargo-config drift.** The Fuzz-smoke jobs failed
  intermittently per-runner with `ToolNotFound: x86_64-linux-musl-g++`. Root
  cause: cargo-fuzz *derives* its target from a drifted runner's
  `[build] target = musl` cargo config and passes it as an explicit `--target`,
  which beats the `CARGO_BUILD_TARGET` env override (cargo precedence). Fixed by
  pinning `cargo fuzz run --target x86_64-unknown-linux-gnu` (highest-precedence
  slot), forcing the host gnu target on every runner. The infra root-cause
  (re-image the rust-cpu runners) remains tracked on #168 (smithy's domain).

### Changed (traceability)

- **SR-41** description + verification updated: coverage now explicitly includes
  two-level list nesting (`list<list<string>>`, #286); the residual fail-loud
  boundary moved to deeper-than-two-level nesting. Cites the new `d5d_*` depth-2
  runtime + real-adapter budget oracles.
- **LS-F-27** de-staled: the async fail-loud guard's residual set narrowed from
  `list<list<string>>` (now transcoded) to `list<list<list<string>>>` (depth-3+).
- **SR-17** (#289): corrected an *understated* gap — the UTF-16→UTF-8 reverse
  direction and lone-surrogate U+FFFD substitution were already covered by
  passing runtime oracles (closed during #272), but the SR text still listed
  them as a carried gap. Now cites the closing oracles. (Understated, not
  overstated — the safe direction, but still a traceability defect.)

### Falsification

This release's central claim — depth-2 `list<list<string>>` cross-encoding
transcodes correctly and only depth-2 is allowed — would be falsified by: a
fused depth-2 nested-string param/result whose deepest string reads back under
the wrong encoding or via a pointer still aimed into the source memory; a
generated callback/stackful adapter referencing an out-of-budget or wrong local
(rejected by `wasmparser::Validator`); or a `list<list<u8>>` / depth-3 site that
is *allowed* (transcoded/raw-copied) rather than failing loud. The `d5d_*`
oracles + guard boundary tests exercise each; all pass, none falsify.

### Known gaps (disclosed)

- **Depth-3+ list nesting** (`list<list<list<string>>>`) fails loud (LS-F-27),
  not transcoded — bounded by the emitter's one-level recursion + the
  async-adapter local budget. Extends to depth-N straightforwardly if needed.
- **Async-lift e2e** remains fuse-only/structural in this repo's tests; the full
  trampoline run is kiln-gated (out of scope here). The REAL-adapter budget
  validator tests are the compensating control.
- **Kani proofs not in CI** (runners lack the toolchain); run locally. The #286
  equivalence proofs are additionally intractable under CBMC (allocation-heavy
  recursive `cabi_size_align`) — the differential runtime oracle is the
  load-bearing check there.
- **#168 fuzz fix** is a meld-side mitigation verified by contract + ongoing CI
  observation (the drifted runner is not locally reproducible); the infra
  re-imaging root-cause stays open.
- 16 baseline SRs remain `implemented` (not yet `verified`) — unchanged from
  v0.32.0; not regressed by this release.

## [0.32.0] - 2026-06-15

String-transcoding correctness release: completes spec-faithful
`latin1+utf16` (#253), implements **async cross-encoding string
transcoding** end-to-end (#272), closes a Tier-5 missing-guard bug class
(the sweep), and closes a confirmed dangling-pointer bug (#281). 33 commits
since v0.31.0, each Tier-5 change adversarially Mythos-gated.

### Added

- **SR-41 — Async cross-encoding string transcoding** (#272). Async-lift FACT
  adapters now transcode string params **and** results that cross a
  string-encoding boundary, instead of raw-copying them under the wrong
  encoding. Coverage: all 6 ordered directions over utf8 / utf16 /
  latin1+utf16 (CompactUTF16, the `UTF16_TAG = 1<<31` tagged-length form),
  at the top level **and** one level of list/record/tuple nesting, in both
  the callback and stackful async variants. A nested `list<u8>` is
  deep-copied verbatim and never transcoded (string-vs-byte-list
  disambiguation via the WIT type). Shipped as 12 oracle-gated increments
  (inc 1–5c-b); the adversarial Mythos passes caught four real
  silent-corruption bugs before merge (a callback local-budget overflow, the
  nested `list<u8>` corruption blocker, a `param_wit_types` per-pointer-pair
  index misalignment, and a same-encoding UTF-16 nested deep-copy under-copy).

### Fixed

- **Spec-faithful `latin1+utf16` (CompactUTF16) transcoding** (#253).
  meld's `StringEncoding::Latin1` is the canonical-ABI `latin1+utf16`
  encoding; the read side now honors the `UTF16_TAG` length bit, the write
  side encodes into the tagged latin1-or-utf16 form, and the cross-memory
  copy machinery sizes buffers tag-aware (was silently corrupting / OOB).
  `alignment_for_encoding(Latin1)` corrected 1→2.
- **#281 — async nested-string param pointers no longer dangle.** The async
  param path had no nested-indirection copy at all, so a `list<string>`
  param's inner string pointers were bulk-copied verbatim and left pointing
  into caller memory; they are now deep-copied/transcoded into callee memory.
- **Tier-5 missing-guard sweep** — a recurring "a correctness guard / index
  relocation present in one arm but missing from its siblings" bug class,
  fixed across the fusion pipeline: element/data segment index relocation
  (LS-M-8), `ref.func` in expression-form element segments (LS-M-9),
  global/table import type-compatibility dedup (LS-M-10), `FixedSizeList`
  copy-layout descent (LS-R-15), cross-component stream pairing on a stable
  structural key (LS-R-16, #264), reference-type fidelity through fusion
  (LS-A-21/22), nested resource detection (LS-A-23), and func-import
  mixed-kind import-slot mapping (LS-W-2).
- Malformed-UTF-8 / lone-surrogate → U+FFFD hardening in the sync
  transcoders (#248/#249/#251, LS-P-16).

### Changed (traceability)

- SR-17 extended to cover the `latin1+utf16` tagged form; **LS-P-21** added
  (tag mis-read/mis-write). **LS-F-27** de-staled: the async fail-loud guard
  is now the *residual* fallback (its allow-set narrowed in lockstep to the
  emitter's transcode-set) for the only unimplemented shape — deeper list
  nesting (#286). GAP-8 closed. The Tier-5 sweep's loss scenarios are all
  LS-N-gate-covered (gate 57/0/0).

### Falsification statement

The central claim of this release — *an async-lift adapter joining two
components with a different string-encoding boundary transcodes string
payloads to the destination encoding's exact bytes (and the correct
`UTF16_TAG` length for latin1+utf16), while a `list<u8>` is deep-copied
verbatim* — is falsified by the `tests/async_cross_encoding.rs` suite (44
byte-exact differential oracles under wasmtime): a raw-copy instead of a
transcode would render `"café"` (utf8→utf16) as bytes `63 61 66 C3 A9`
rather than code units `0x0063 0x0061 0x0066 0x00E9`, mispair a
supplementary `😀`, drop/corrupt the `1<<31` length tag, or corrupt a
`list<u8>` — any of which flips one of the 44 oracles to failing. All 44
pass.

### Known gaps (disclosed)

- **Deeper list nesting** (`list<list<string>>`, #286) is **not** transcoded
  — it fails loud (the LS-F-27 guard), never silently mis-transcodes. A
  recursive-copy restructure, tracked low-priority.
- **Async-lift e2e is kiln-gated.** SR-41's transcode loops are
  runtime-verified under wasmtime via synthetic two-memory modules; the real
  callback/stackful adapter integration is verified by the `*_within_budget`
  local-index tests (the compensating control), since full async-lift e2e
  runs on the kiln runtime (out of scope for this repo's tests).
- **Kani not in CI** — the SR-40 layout proofs verify locally
  (`VERIFICATION SUCCESSFUL`) but smithy runners lack the toolchain
  (follow-up); some CBMC aggregate-padding harnesses stay pinned by
  exhaustive unit tests. 16 core SRs (SR-1..11, SR-14, SR-16, SR-18, SR-36)
  remain `implemented`, unchanged from the v0.31.0 baseline (none in this
  release's new scope).

## [0.31.0] - 2026-06-13

### Changed (traceability audit — closes the campaign V)

- **Full rivet-V audit, v0.22→v0.30** (#96 campaign tail; PR follows).
  A clean-room read-only audit walked every SR-1…SR-40 and every
  approved loss scenario against executed oracles, then this PR
  applied the corrections:
  - **Restored SR-37** (auto-memory soundness) — silently dropped by a
    prior bulk YAML edit (PR #226); now present and `verified`.
  - **Authored SR-27…SR-30** — had traceability + passing attestation
    tests but no requirement artifacts; now defined and `verified`.
  - **16 status upgrades to `verified`** where named oracles
    demonstrably pass (SR-12/13/15, SR-19–26, SR-31, SR-32, SR-33,
    SR-39, SR-40), each anchored to executed tests/harnesses.
  - **SR-34 disposition**: the never-produced Kani cycle harness is
    accepted on its test oracle (recorded in-artifact, not silent).
  - **Stale-reference fixes**: SR-35 impl path (dwarf_remap.rs →
    dwarf.rs), SR-6 proof path, SR-40 proof count (286 → 350),
    traceability notes for SR-17/25/31, resource-handle draft id
    collisions renumbered to SR-RH-1…8, proofs/STATUS.md metrics
    (28 files / 14,487 lines / 350 Qed / 0 admitted + Kani layer).
  - **LS gate closure**: lib-scope pins added for LS-R-13 and LS-M-6 —
    `run_ls_verification.py` now reports 45 approved / 45 passed /
    **0 missing** (was 2 discovery gaps).
  - **No honest downgrades required**: no SR status was found to
    overstate reality — the 2026-06-10 SR-33 emitter-gap class of
    defect does not recur anywhere.
- **Issues closed**: #218 (formal soundness inc 1, shipped v0.30.0),
  #139 (smithy reliability — admin-bypass policy lifted and enforced).

### Pre-release Mythos note

No Tier-5 files changed (safety YAML, proofs/STATUS.md, and lib.rs
test-module additions only).

### Falsification statement

Claim: for every `verified` requirement in scope, the named
verification oracle exists and passes today. Refute by running the
named test/harness or `python3 tools/run_ls_verification.py` (exit 0,
0 missing) and finding a discrepancy.

## [0.30.0] - 2026-06-11

### Added

- **Machine-checked Canonical-ABI invariants** (#218 inc 1, SR-40;
  PR #241). Three Kani harnesses, each VERIFICATION SUCCESSFUL:
  flags<N> storage classes at every class boundary (LS-A-20),
  total_flat_params saturating monotonicity (LS-P-9), and the #141
  stream-bridge ring-cursor invariant under u32 wraparound (model
  compile-tied to the emitter's constants). Honest scope cuts
  recorded in-module and in SR-40: nondet leaf/container and
  aggregate-padding harnesses do not converge in CBMC against the
  current ParsedComponent heap shape — those contracts remain pinned
  by the exhaustive unit tests; tractable post allocation-free
  layout-core refactor. Kani CI wiring is follow-up (runners lack the
  toolchain); the local invocation is pinned in abi_proofs.rs.

### Pre-release Mythos note

No Tier-5 files changed since v0.29.0 (abi_proofs.rs is
cfg(kani)-gated; one module-registration line in lib.rs).

### Falsification statement

Claim: the three stated invariants hold for all inputs within the
harness bounds. Refute by `cargo kani --harness <name>` returning
FAILED on any of ring_cursor_invariant_inductive,
total_flat_params_saturating_monotone, flags_layout_matches_spec.

## [0.29.0] - 2026-06-11

### Added

- **Cross-component stream-bridge emitter** (#141, closes #141 and the
  #94 deliverable-A audit gap; SR-33 → implemented, LS-ST-1; PRs
  #238/#239). When the fused module's `StreamPairGraph` is non-empty,
  meld emits a bridge memory (slot headers + 8×4096-byte rings),
  per-component shims for the five stream intrinsics (memory index
  hardwired per component), and rewires intrinsic call sites to the
  shims. Locally-minted handles (bit 31 tagged) take the in-module
  ring — NO host crossing; foreign handles route to the retained
  `pulseengine:async` imports; slot exhaustion degrades gracefully to
  host streams. ADR-2 contract preserved: write returns accepted count
  (0 = backpressure; Closed after either end drops), read returns
  bytes (0 = EOF only after writer-drop AND drain; Pending while open
  and empty, including zero-length probes). Five runtime oracles
  execute fused output under wasmtime with host stubs that TRAP on
  any tagged handle. ADR-3 amendment recorded: "zero-copy" is
  "no host crossing, single copy" (the ABI's caller-buffer contract
  requires the copy).

### Pre-release Mythos note

Tier-5 files changed since v0.28.0: `p3_bridge.rs` (new, registered
in #238 ahead of the code per the workflow-separation constraint),
plus merger/dwarf/lib wiring. Clean-room pass: NO PROVABLE FINDING
across ring arithmetic, memory immediates (including a shared-memory
PoC covering the config the oracles omit), dispatch, and the slot
state machine; two contract suspicions (zero-length-read sentinel,
write-after-drop) fixed defensively in-PR; the module-wide
`stream_new` takeover is the documented static-pairing
over-approximation, carried in SR-33.

### Falsification statement

Claim: a stream minted and consumed between two fused components
never crosses the host. Refute via the trap-stub oracles in
`tests/p3_bridge_runtime.rs` (`ls_st_1_*`): any host stream call
with a tagged handle traps the test.

## [0.28.0] - 2026-06-11

### Added

- **Separate-input cross-component linking** (#212.1, closes #212;
  SR-39, LS-CP-6; PR #236). `meld fuse consumer.wasm provider.wasm
  --component` now produces a SELF-CONTAINED component: the wrapped
  output's import surface is derived from the fused core module's
  REMAINING imports, so interfaces the resolver satisfied internally
  are dropped from the component-level declarations (with surviving
  instance indices renumbered consistently); WASI and other external
  imports remain by construction. The formerly `#[ignore]`d golden-e2e
  acceptance (`tier_b_separate_inputs_internalise_link`) is un-ignored
  and passing: the fused composition instantiates standalone with zero
  linker definitions, `compute()==42 ∧ greet()==7` equal to the
  host-linked golden.

### Pre-release Mythos note

Tier-5 file changed since v0.27.0: `component_wrap.rs` (PR #236).
Clean-room pass: NO PROVABLE FINDING; the pass additionally verified
the drop-one-keep-one renumber path with its own 2-import fixture, and
its two latent-fragility observations are pinned as an INVARIANT
comment in code. `mythos-pass-done` applied.

### Falsification statement

Claim: fusing two separate components where one's instance import
matches the other's export yields a component that instantiates with
NO linker definitions and behaves identically to the host-linked
composition. Refute via `ls_cp_6_separate_inputs_internalise_link`.

## [0.27.0] - 2026-06-11

### Added

- **Multi-source DWARF merge: string-pool dedup + abbrev reuse**
  (#208 inc 2, closes #208; SR-38 → verified; PR #234). The merged
  `.debug_str` is a deduped content-addressed pool (per-string `strp`
  relocation map), and byte-identical `.debug_abbrev` tables are
  reused rather than appended. `.debug_ranges`/`.debug_loc` need no
  dedup (address-pair contents, already converted per source).

### Pre-release Mythos note

No Tier-5 files changed since v0.26.0 (dwarf.rs only).

### Falsification statement

Claim: the deduped merge preserves the full unit/file/line/strp
round-trip while making merged abbrev strictly smaller than naive
concatenation and pooling shared strings. Refute via the extended
`ls_d_3_multi_source_merge_round_trips_both_units`.

## [0.26.0] - 2026-06-11

### Added

- **Multi-source DWARF merge** (#208 inc 1, SR-38, LS-D-3; PR #232).
  `DwarfHandling::Remap` no longer drops source DWARF when more than
  one input module carries it: each source is converted and
  address-remapped independently, and the written section sets are
  merged by a bounded relocator patching the closed cross-section
  reference list (CU abbrev offset, `strp`, `stmt_list`/`ranges`/
  location `sec_offset`s, `ref_addr`) on every set after the first.
  Abort-don't-guess: inputs outside the DWARF32-v4 repertoire fall
  back to synthetic-only emission; a source whose remap fails is
  dropped individually. Real-fixture evidence: lists.wasm merges 287
  compile units with >23k parseable line rows. Known carried
  limitation (SR-38): pre-existing convert-path `DW_AT_location`
  verifier warnings (variable-location data, out of #130 scope).

### Pre-release Mythos note

No Tier-5 files changed since v0.25.0 (dwarf.rs + tests + YAML only).

### Falsification statement

Claim: merging two independently remapped DWARF sources preserves
every unit, file, line, and strp-referenced string at the correct
relocated offsets. Refute via
`ls_d_3_multi_source_merge_round_trips_both_units` or the
dwarf_passthrough multi-source policy test — a single missed
relocation fails the re-parse or resolves foreign data.

## [0.25.0] - 2026-06-11

### Changed

- **`DwarfHandling::Remap` is the default** (#143 closeout, SR-35 →
  verified; PR #230). `meld fuse` output now carries remapped DWARF by
  default: single-source addresses translated to the fused code
  section (correct-or-tombstone per address, LS-D-1), meld-generated
  code attributed to per-class `<meld-adapter>` lines (LS-D-2), and
  multi-source inputs drop source DWARF rather than emit wrong
  addresses (#208 lifts that). Witness-measured gate evidence:
  line tables survive remap byte-identically (2011/2011 rows);
  75.9% of fused branch offsets resolve to source vs 83.0% unfused —
  the unfused gap is debug-info-less libc, the fusion delta is
  tombstoned/dropped ranges (tracked under #208). The invariant
  carried through every default flip: the default NEVER emits
  address-wrong DWARF; `PassThrough` stays a deliberate opt-in
  (pinned by `default_is_remap_never_passthrough`).
  CLI: `--dwarf` default `strip` → `remap`.

### Pre-release Mythos note

No Tier-5 files changed since v0.24.0 (lib.rs/CLI/tests/YAML only).

### Falsification statement

Claim: the default fuse of a single-DWARF-source component yields
output whose `.debug_line` resolves remapped addresses to their
original sources, and never attributes any address to a wrong source
file (tombstone or correct only). Refute via
`dwarf_remap_witness.rs`'s low_pc/code-range cross-check or the
`dwarf_passthrough.rs` policy suite.

## [0.24.0] - 2026-06-11

### Added

- **Per-class `<meld-adapter>` lines + FACT-adapter coverage** (#144
  inc 4, closes #144; SR-36; PR #228). Synthetic functions are now
  tagged at generation time (`MergedFunction::synthetic_kind`:
  handle-table / start-wrapper / adapter-shim / task-return-shim;
  `AdapterFunction::class`: direct / memory-copy / transcode / async)
  and `dwarf::adapter_spans` additionally enumerates the FACT
  trampolines appended after the merged functions — previously a
  coverage gap that left every FACT adapter unattributed. Stable line
  contract (`AdapterRole::adapter_line`): 1 unclassified · 2 direct ·
  3 memory-copy · 4 transcode · 5 async · 6 handle-table · 7 start-
  wrapper · 8 adapter-shim · 9 task-return-shim. Granularity
  correction vs #130's sketch recorded in SR-36 (meld emits ONE fused
  trampoline per call site, so the class unit is the trampoline kind).
- Multi-DWARF-source fusion under `Remap` still emits the synthetic
  adapter unit (no source addresses involved); the policy test now
  pins "no SOURCE DWARF leaks" rather than total strip.

### Pre-release Mythos note

Tier-5 files changed since v0.23.0: `merger.rs`, `adapter/mod.rs`,
`adapter/fact.rs` (PR #228 — additive classification fields).
Clean-room pass: NO PROVABLE FINDING across five falsification
attempts incl. an adversarial index-alignment PoC on the SR-12
cross-memory fixture; report on the PR, `mythos-pass-done` applied.

### Falsification statement

Claim: each adapter class resolves to its distinct documented
`<meld-adapter>` line, including FACT trampolines at appended output
indices. Refute via `per_class_spans_round_trip_to_distinct_lines`,
`adapter_lines_are_distinct_and_nonzero`, or the upgraded
`ls_d_2_generated_start_wrapper_is_attributed_to_meld_adapter`.

## [0.23.0] - 2026-06-11

### Added

- **Synthetic `<meld-adapter>` source attribution for meld-generated
  code** (#144 Phase 3 increments 1–3, SR-36, PRs #217/#219/#226).
  Under `DwarfHandling::Remap` the fused output now carries a synthetic
  DWARF compilation unit attributing every meld-GENERATED code range
  (adapter trampolines, handle-table helpers, the multi-start wrapper)
  to the placeholder source `<meld-adapter>:1` — witness's MC/DC view
  surfaces these as adapter branches instead of un-attributed `unknown`
  gaps. The synthetic unit rides the SAME `gimli::write::Dwarf` write
  as the remapped original units (one shared cross-section offset
  space; the byte-concat alternative provably fails re-parse — pinned
  as LS-D-2). Emitted even when no input carries DWARF, so adapter
  attribution never depends on debug-built inputs. Public seam:
  `dwarf::adapter_spans` (enumeration), `dwarf::build_adapter_dwarf`
  (standalone build), both consumed by the pipeline integration.
  Per-class line numbers (transcode / cabi_realloc / lift / lower)
  are v0.24.0 scope (inc 4, merger-side class tagging).

### Pre-release Mythos note

No Tier-5 files changed since v0.22.0 (`dwarf.rs` is not Tier-5;
gate-verified by the `Detect Tier-5 changes` check on each PR).
New approved loss scenario LS-D-2 with gate-runnable `ls_d_2_*`
regression tests.

### Falsification statement

Claim: fusing two DWARF-less components whose `start` functions force
a synthetic start wrapper, under `--dwarf remap`, yields output whose
`.debug_line` resolves the wrapper's body to `<meld-adapter>:1` at a
real function-body address, without perturbing behaviour. Refute via
`tests/adapter_dwarf_e2e.rs` — both oracles encode it.

## [0.22.0] - 2026-06-11

### Added

- **`--memory auto` is the new default** for `meld fuse` and
  `FuserConfig` (#172, SR-37, PR #220). Resolves to shared memory +
  address rebasing **iff** no input core module contains `memory.grow`
  (static probe, conservative on parse failure) and at least two
  memories would be merged; multi-memory otherwise; a shared-plan
  refusal retries as multi, so auto accepts every input multi accepts.
  Out-of-the-box fused output now flows through `wasm-opt → synth`
  with no extra flags whenever soundness permits (measured: the #172
  repro passes `wasm-opt -Os` with no flags; explicit `--memory multi`
  still reproduces the rejection). The PR's Mythos clean-room pass
  found and fixed two real findings pre-merge: stale Auto resolution
  on `Fuser` reuse (re-derived per fuse via `requested_memory`), and
  a Merger split-brain on unresolved `Auto` (normalized at all three
  public entry points). New UCA-M-11 + approved LS-M-7 with
  gate-runnable `ls_m_7_*` regression tests.

### Fixed

- **Composed multi-component exports survive wrapping** (#212 items
  2+3, LS-CP-5, PR #216). `wac`-composed inputs no longer come out as
  an empty `world root {}`: canonical lifts are resolved by core-export
  NAME (immune to the module-local vs component-level index-space
  divergence that core imports cause), and the wrap source is ranked by
  (depth-0 sections, instance-export count, prefer-original). Pinned by
  an adversarial divergent-type two-export fixture and golden-e2e
  Tier B (`fused composed runner == host-linked (42, 7)`).
- **`CustomSectionHandling::Merge` actually merges** (#222, PR #223).
  `producers` sections are merged field-wise per tool-conventions
  (value names unique within a field — first-seen version wins);
  `target_features` set-unioned; both emitted last in the canonical
  order LLVM's wasm reader enforces. `llvm-dwarfdump` now reads the
  fused `.debug_line` untouched (previously: hard `out of order
  section type: 0` error on every fused module with duplicated
  `producers`).

### Infrastructure

- **The merge gate is now real**: `main` requires `Test`, `Clippy`,
  `Format`, `LS-N verification gate`, and `Mythos delta-pass gate`
  (`strict` up-to-date, admins bound). The campaign-invariants audit
  found `required_status_checks` had been EMPTY — every prior "CI-gated"
  merge was gated by convention only. A companion docs-only stub
  workflow (PR #224) reports the three code contexts instantly for
  `paths-ignore`d changes so docs/safety PRs stay mergeable.
- Roadmap v0.22.0 → v0.31.0 in `docs/roadmap.md` (PR #221), mirrored
  to GitHub milestones; SR-33 honesty correction (detection shipped,
  emitter did NOT — reverted to `planned`, rebuilt as v0.29.0 scope)
  and SR-34/SR-35 traceability sync.

### Pre-release Mythos note

Tier-5 files changed since v0.21.0: `component_wrap.rs` (#216),
`resolver.rs` + `merger.rs` (#220). Both PRs carried clean-room
delta passes with findings comments and the `mythos-pass-done` label;
#220's pass produced two provable findings, both fixed and
regression-pinned in the same PR.

### Falsification statement

Claim: default `meld fuse a.component.wasm b.component.wasm -o fused.wasm`
on grow-free inputs produces a single-memory module accepted by
`wasm-opt -Os` with no feature flags. Refute by producing grow-free
inputs (≥2 memories) whose default fusion emits >1 memory or is
rejected by a standards-default validator — `tests/auto_memory.rs`
encodes the oracle.

## [0.21.0] - 2026-05-30

### Added

- **Static resource-lifetime validation for async streams** (#142 (iv),
  SR-34). `meld fuse` now rejects a fusion where a component declares a
  `stream<T>` / `future<T>` whose element type is a resource handle.
  `borrow<R>` is a definite violation — the borrow cannot outlive its
  lending call across the async boundary (use-after-scope); `own<R>` is
  flagged as the drop-while-referenced hazard #142 names. Surfaced as
  `StreamValidationIssue::ResourceLifetime` →
  `Error::StreamValidation`. Detection reuses
  `ParsedComponent::resolve_to_resource` (the same `Type(idx)` → handle
  resolution meld applies to function params), with the wasmparser
  `ComponentValType::Type(N)` descriptor form pinned by a regression
  test. New loss scenario **LS-R-14** (approved). Limitation: a handle
  nested inside a composite element (`stream<list<own<R>>>`) is not
  flagged — the same boundary as `stream_elements_in_valtype`.

### Notes

- **#142 (ii) bounded-channel capacity is not applicable.** The
  Component-Model canonical ABI has no bounded-channel / capacity
  concept — `stream.new` takes no capacity and streams are unbounded by
  construction — so there is nothing in the component binary to
  validate. Documented in `p3_stream.rs` and LS-R-14; this closes the
  #142 (i)–(iv) checklist (i/iii shipped in v0.13.0/v0.15.0, iv here,
  ii not-applicable).

## [0.20.0] - 2026-05-29

### Changed

- **`DwarfHandling::Remap` now works on real compiler-emitted DWARF**
  (#143 / #130, witness integration). Falsifying the v0.19.0 remap
  against a real Rust component (`hello_rust.wasm`) surfaced four
  address classes the synthetic oracle missed; all are now handled, and
  the all-or-nothing gimli failure mode is replaced with per-address
  tombstoning.
  - **`low_pc` is the function body start.** WebAssembly DWARF measures
    `DW_AT_low_pc` from the locals-declaration byte, not the first
    instruction. The locals/prefix region now maps linearly (locals are
    preserved verbatim during fusion). Previously every function's
    `low_pc` underflowed to a miss.
  - **Exclusive-end addresses** (`high_pc`-as-address, range-list ends,
    line-program `end_sequence`) map to the output body end.
  - **Padded LEBs.** LLVM emits fixed-width zero-padded LEBs for
    relocatable indices, so DWARF rows can land inside an operator's
    operand bytes; these now resolve to the **containing** operator
    (exact on instruction boundaries), giving correct source-line
    attribution.
  - **Data addresses** (`DW_OP_addr` linear-memory locations) at or
    beyond the code extent pass through unchanged (correct under
    multi-memory fusion).
  - **Per-address tombstoning replaces all-or-nothing strip.**
    `gimli::write::Dwarf::from` aborts the entire conversion on a single
    unmappable address, so on real modules (hundreds of functions,
    dead-code gaps) the strict gate stripped *all* DWARF. The
    `convert_address` closure is now total: correct fused offset where
    mappable, identity for data/existing tombstones, and the DWARF
    tombstone `0xFFFF_FFFF` for unmappable code (functions meld dropped).
    The LS-D-1 guarantee strengthens to *"every emitted address is
    correct or an ignored tombstone — never a plausible-but-wrong
    address."*

### Added

- **DWARF remap falsification oracle** (`tests/dwarf_remap_witness.rs`,
  #130). Fuses a real Rust component with `--dwarf remap` and asserts
  every non-tombstone `DW_TAG_subprogram` `low_pc` in the *output* DWARF
  equals some fused function's component-provenance `code_range.start` —
  the `pulseengine/witness` code-offset → source-line contract, checked
  in-tree with `gimli`. On the fixture all but 9 of 225 functions map
  exactly (the 9 are dead code, tombstoned). Updates LS-D-1.

### Notes

- Multi-DWARF-source fusion still falls back to `strip` (merging
  independent DWARF unit sets is blocked by gimli's writer API — see
  issue #208 for the analysis and the relocator design).

## [0.19.0] - 2026-05-29

### Added

- **`DwarfHandling::Remap` — end-to-end DWARF address remapping**
  (#143 DWARF Phase 2 increment 3b, `meld-core/src/dwarf.rs`). The
  final piece of DWARF Phase 2: reads an input core module's `.debug_*`
  sections, translates every code address to the fused code section via
  the `AddressRemap` engine (v0.18.0), and re-serializes a single
  remapped DWARF set with `gimli::write::Dwarf::from`. New `gimli`
  dependency. Exposed via `meld fuse --dwarf remap` (modes: `strip`
  (default), `passthrough`, `remap`).
  - The per-function instruction offset map is recovered **post-hoc**
    by walking the input and final-output operator streams in lockstep
    — no state threaded through the merge hot path, and it reflects
    whatever rewriting actually happened (including the adapter-wiring
    re-rewrite). A per-function operator-count or locals-prefix mismatch
    aborts the remap (correct-or-strip).
  - **Correct-or-strip throughout.** `gimli::write::Dwarf::from` is
    all-or-nothing on addresses, which is used as the safety gate: only
    the structurally-invariant code-section base (address 0) is
    special-cased; any other unmapped address fails the conversion and
    falls back to stripping rather than emitting a wrong address.
  - **Single DWARF source** is supported in this increment. Inputs
    where more than one core module carries DWARF fall back to `strip`
    with a warning (merging independent DWARF unit sets is deferred);
    zero DWARF sources is a no-op.
  - Encoding uses a three-pass dance so the remapped `.debug_*` land in
    the attestation/provenance-hashed bytes (trailing custom sections
    don't shift code offsets, so the remap built from pass A is valid
    for the final output).
  - New loss scenario **LS-D-1** (wrong remapped DWARF address →
    de-grounded downstream coverage/breakpoints) is `approved`, gated by
    `dwarf::tests::ls_d_1_remap_translates_low_pc` (full gimli
    read→convert→write→read oracle). **Residual:** `DW_AT_high_pc`
    encoded as a *length* is copied verbatim, so a function's reported
    byte length may be off by intra-function LEB drift; `low_pc` and the
    line-number program (what debuggers and `pulseengine/witness` use)
    are correct.

## [0.18.0] - 2026-05-29

### Added

- **DWARF `AddressRemap` engine** (#143 DWARF Phase 2 increment 3a,
  `meld-core/src/dwarf.rs`). Composes the two anchors released in
  v0.16.0 (per-function base via component-provenance v2 `code_range`)
  and v0.17.0 (intra-function `InstrOffsetMap`) into a single
  input→output code-address translation: `AddressRemap::translate`
  takes an input code-section-relative DWARF address and returns the
  fused-output address, or `None` when the address is outside any
  function or off an instruction boundary (the signal for the gimli
  converter to drop it rather than emit a wrong address). The module
  carefully reconciles the three byte-offset spaces — input DWARF
  address, instruction-stream offset, output DWARF address —
  accounting for the shared locals-prefix length that cancels between
  input and output. 6 unit tests pin identity mapping, instruction-
  offset shift (LEB growth), locals-prefix handling, multi-function
  selection, and the miss cases (outside functions, mid-instruction,
  inside-locals-prefix underflow). This is the mathematical core of
  DWARF Phase 2; increment 3b wires it into a `gimli`-driven
  `write::Dwarf::from(convert_address)` rewrite of the `.debug_*`
  sections behind a new `DwarfHandling::Remap` mode.

## [0.17.0] - 2026-05-28

### Added

- **Rewriter instruction-level offset map** (#143 DWARF Phase 2
  increment 2, `meld-core/src/rewriter.rs`). New
  `rewrite_function_body_with_offsets` returns, alongside the
  rewritten `Function`, an `InstrOffsetMap` recording each input
  operator's `(old, new)` byte offset at instruction boundaries
  (relative to the function body's instruction stream). This is the
  second anchor DWARF address remapping needs: meld's rewriter
  changes operand values (function/global/etc. indices) whose LEB128
  encodings shift length, so intra-function byte offsets drift —
  `.debug_line` programs can't be remapped by function-base relocation
  alone. The map is collected by measuring each emitted instruction's
  encoded length (identical to what `Function::instruction` appends,
  via `wasm_encoder::Encode`); it is **opt-in** — the plain
  `rewrite_function_body` path pays zero cost and emits byte-identical
  code (pinned by `with_offsets_emits_identical_function_bytes`).
  `InstrOffsetMap::translate` resolves an old instruction-stream
  offset to its new offset. 4 new tests pin LEB-growth accumulation
  (`call 0`→`call 200` diverges +1 per call), the identity case (no
  LEB change ⇒ `new == old`), translate hit/miss, and output-byte
  equivalence. Increment 3 (gimli `.debug_line`/`.debug_info` rewrite)
  composes this intra-function map with the per-function base from the
  v0.16.0 component-provenance v2 `code_range`.

## [0.16.0] - 2026-05-28

### Added

- **`component-provenance` section v2: per-function code-byte ranges**
  (#143 DWARF Phase 2 increment 1, LS-M-6, `meld-core/src/provenance.rs`).
  Each entry gains an optional `code_range { start, end }` giving the
  function body's byte span in the fused code section, rebased to the
  code-section content start (the WebAssembly-DWARF address
  convention). This is the anchor for DWARF address remapping. New
  `provenance::code_section_function_ranges` re-parses the output code
  section and index-aligns bodies with `merged.functions`. The bump
  to `VERSION = 2` is **additive**: `code_range` is
  `#[serde(default, skip_serializing_if = "Option::is_none")]`, so v1
  consumers that check `version` first still parse the entries and v1-
  shaped payloads (no `code_range` key) round-trip unchanged. 5 new
  unit tests + 1 integration test pin range ordering, non-overlap,
  the no-code-section path, the rebasing cross-check, and v1/v2
  backward-compat. **Scope**: this delivers accurate *current* byte
  spans; DWARF `.debug_line` remapping inside rewritten functions
  (meld's rewriter shifts intra-function offsets via LEB128 operand-
  length changes) is deferred to #143 increment 2 (rewriter
  instruction-offset map) + increment 3 (gimli DWARF rewrite).

### Changed

- **LS-M-5 status corrected to `fixed`** (`safety/stpa/loss-scenarios.yaml`,
  `meld-core/src/merger.rs`). The multiply-instantiated-module
  silent-corruption hazard was already mitigated by detection-and-
  reject (`Merger::check_no_duplicate_instantiations`, invoked
  unconditionally at the top of the merge pipeline, plus an
  independent resolver-side guard), but the loss-scenario entry
  still read `status: open`. Clean-room verification confirmed the
  corrupt-output path is unreachable. Added the gate-convention
  regression test `ls_m_5_multiply_instantiated_module_rejected`
  and flipped the entry to `fixed` with a `fix:` block. NOTE: this
  documents the *rejection* mitigation; full per-instance index-
  space *support* (fusing a module instantiated twice into two
  independent function/memory/table spaces) remains a backlog
  forward feature and is not required to close the hazard.

## [0.15.0] - 2026-05-28

### Added

- **LS-R-11 layer-2 per-edge precise stream type-mismatch**
  (`meld-core/src/p3_stream.rs`). Promotes the v0.13.0 heuristic
  to a per-edge precise check for the common path. New
  `export_stream_elements` walks `comp.component_func_defs[export.index]`
  to resolve a `Func` export to its underlying type:
  `ComponentFuncDef::Import` reuses the importer-side typeref
  walker; `ComponentFuncDef::Lift` looks up the `CanonicalEntry::Lift`'s
  `type_index` and walks the function signature directly.
  `ComponentFuncDef::InstanceExportAlias` is deferred (would
  require chasing alias chains through nested instance types) and
  falls back to the layer-1 role-list heuristic. For each resolved
  import edge where both endpoints resolve to non-empty stream-
  element lists, the multisets are compared directly; mismatches
  emit `TypeMismatch` keyed to the exact
  `(producer_component=exporter, consumer_component=importer)`
  pair with the real element types from each side's signature.
  4 new regression tests pin the new behavior. Layer-1 only fires
  for connections not precisely checked, so the v0.13.0 heuristic
  stays in place as a safety net.

### Changed

- **`provenance.rs` registered as Tier-5** in
  `.github/workflows/mythos-auto.yml` (#197). Future changes to the
  component-provenance section emitter now get the AI-driven Mythos
  delta-pass scan on PR. Shipped as a standalone PR because the
  `anthropics/claude-code-action` requires the workflow file to be
  byte-identical to main for PR runs — bundling the registry edit
  with a Tier-5 source change would break the action's auth flow on
  that PR.

## [0.14.0] - 2026-05-27

### Added

- **`component-provenance` custom section** (#192, LS-M-6,
  `meld-core/src/provenance.rs`, `meld-core/src/lib.rs`,
  `meld-cli/src/main.rs`). Cross-repo dependency from
  `pulseengine/scry`'s DD-002: every defined function in the fused
  module now gets a JSON-encoded back-pointer entry
  `{ fused_func_idx, component_id, originating_func_idx }` under a
  Wasm custom section named `component-provenance`. The data has
  been in-memory all along — `MergedFunction.origin` is a
  `(component_idx, module_idx, function_idx)` triple built by the
  merger and previously dropped at emit time; this preserves it for
  consumers (scry's sound abstract interpreter) to project
  Component-Model invariants onto fused-module locations.
  `component_id` is the user-supplied name from
  `add_component_named` if set, otherwise the positional fallback
  `component-<idx>`. The section's `fused_module_sha256` field
  binds it to the fused module's bytes-without-the-two-meld-
  authored-sections — same self-referential-hash pattern the
  attestation section already uses; consumers strip both sections
  before verifying. New `--no-component-provenance` CLI flag for
  opt-out (default on). 6 new integration tests pin the contract
  end-to-end including the consumer verification recipe; 5 unit
  tests pin JSON round-trip, version-field stability, and the
  SHA-256 hex helper's canonical "hello world" value. Section
  format documented in `meld-core/src/provenance.rs`'s module
  doc-block (the boundary between meld's Core-Wasm-fusion
  correctness and scry's Component-Model semantics).

## [0.13.0] - 2026-05-26

### Added

- **Stream type-mismatch detection on stream-carrying import edges**
  (#142 (i) / LS-R-11, `meld-core/src/p3_stream.rs`,
  `meld-core/src/resolver.rs`). Restores check (i) from #142 after the
  role-list heuristic was withdrawn from #188 (Mythos delta-pass
  finding). The new validator walks each fusion connection's
  `resolved_imports`; if at least one edge carries a `stream<T>`
  reference in its component-level `ComponentTypeRef` signature
  (Func params/results, Type aliases, or Instance exports — recursing
  through `ComponentValType::List`, `Option`, `Result`, `Record`,
  `Variant`, `Tuple`, `FixedSizeList`), the role-list pair check is
  applied; sync-only connections with unrelated streams on each side
  are now correctly skipped. New `StreamValidationIssue::TypeMismatch`
  enum variant routed into the same `Error::StreamValidation` batched
  reporting added in v0.12.0. Five new regression tests pin behavior:
  the true positive (stream-typed function import resolved to an
  export with a mismatched element type), the Mythos finding's
  former false positive (sync-only connection + unrelated streams =
  no raise), the matching-types case, and two direct unit tests of
  the type walker. **Precision boundary** documented in the module
  comment: the filter knows a connection carries SOME stream but
  still uses the role-list multiset for the mismatch decision — a
  fully precise per-edge implementation needs export-side type-graph
  walking via `component_func_defs`, kept on the backlog.

### Fixed

- **Fuzz workflow layer-2 defense against #168 build-target drift**
  (`.github/workflows/fuzz.yml`). Set
  `CARGO_BUILD_TARGET: x86_64-unknown-linux-gnu` at the workflow `env`
  level. v0.12.0's RUSTFLAGS fix (#189) closed the
  sanitizer-vs-crt-static path, but follow-up CI on PR #188 surfaced
  a second drift mode: drifted runners have
  `[build] target = "x86_64-unknown-linux-musl"` in
  `/etc/cargo/config.toml`, so once RUSTFLAGS got past rustc,
  libfuzzer-sys's build.rs tried to invoke `x86_64-linux-musl-g++`
  (not on the runner's PATH) and the build failed with
  `ToolNotFound`. CARGO_BUILD_TARGET set at the workflow env level
  overrides the config-derived default; cargo-fuzz inherits it,
  builds for gnu, and uses the host `g++`. Harmless no-op on clean
  runners (host triple matches).

## [0.12.0] - 2026-05-25

### Added

- **Static stream cycle detection at fusion time** (#142 (iii) / #188,
  LS-R-12, LS-R-13, `meld-core/src/p3_stream.rs`,
  `meld-core/src/resolver.rs`, `meld-core/src/error.rs`).
  Strongly-connected-component detection on the directed
  `producer → consumer` graph induced by detected `StreamPair`s;
  multi-component SCCs of size ≥ 3 are reported as deadlock candidates
  at fusion time. The legal bidirectional-pipe pattern (size-2 SCCs
  from two independent streams in opposite directions) is explicitly
  excluded. New `Error::StreamValidation(String)` variant batches every
  issue from a single fusion attempt so users can act on the whole
  punch list at once. Backed by an **iterative Tarjan implementation**
  (LS-R-13) so deep linear chains can't overflow the call stack — the
  Mythos delta-pass auto-scan on the PR identified that the original
  recursive draft (and `petgraph 0.8`'s own `tarjan_scc`) overflows the
  default 8 MB Rust thread stack at ~40 000 nodes. Pinned by a
  50 000-node deep-chain regression test
  (`deep_linear_chain_does_not_overflow_stack`). Checks (i) "stream
  element-type compatibility", (ii) "bounded-channel capacity", and
  (iv) "resource lifetime across async boundaries" from #142 remain
  open. (i) needs per-import-edge type lookups — a role-list heuristic
  attempted in an earlier draft of #188 produced false-positives on
  sync-connected components with unrelated streams, as Mythos caught;
  LS-R-11 stays open tracking that follow-up.

- **Consumer verification recipe for signed releases** (#187, README).
  Four-step `cosign verify-blob` + `gh attestation verify` recipe in
  the Supply Chain Security section so consumers can independently
  confirm a downloaded archive was produced by this repo's release
  workflow. Closes the documentation gap from #186.

### Changed

- **Release pipeline shipped** (#186, `.github/workflows/release.yml`).
  Re-implemented around the synth reference flow: per-target
  `meld-${VERSION}-${TARGET}.tar.gz` archives, CycloneDX SBOM
  (`meld-<bare>.cdx.json` via cargo-cyclonedx), Sigstore-keyless-signed
  `SHA256SUMS.txt` (cosign v2.4.1; signature, certificate, and
  Sigstore bundle alongside), SLSA v1 build-provenance attestation per
  archive via `actions/attest-build-provenance@v2`, and a captured
  `build-env.txt`. Per-file `.sha256` sidecars dropped. Workflow
  permissions: `contents: write`, `id-token: write`,
  `attestations: write`. Untrusted-input safety: all workflow-context
  values (`matrix.target`, `inputs.tag`, etc.) flow through `env:`
  bindings and dereference as `$VAR`. This is the first v0.12 release
  to publish with the new format; v0.11.0's binaries were the last
  built under the bare-asset flow.

### Fixed

- **Fuzz smoke job no longer collapses on drifted runner config**
  (#168 / #189, `.github/workflows/fuzz.yml`). Set
  `RUSTFLAGS: "-C target-feature=-crt-static"` at the workflow `env:`
  level so cargo's env-RUSTFLAGS strict precedence overrides any
  `+crt-static` setting cached in a drifted self-hosted runner's
  `/etc/cargo/config.toml`. Defends against the recurring
  "sanitizer is incompatible with statically linked libc" failure
  pattern; harmless no-op on clean runners. Upstream re-imaging of
  the rust-cpu runner pool remains the durable fix tracked in #168.

## [0.11.0] - 2026-05-24

### Changed

- **`list<option-with-pointer>` / `list<result<…,…>>` /
  `list<variant{…(string)…}>` now generate correct cross-component
  adapters** (LS-P-12 + LS-P-18 structural upgrade,
  `meld-core/src/resolver.rs`, `meld-core/src/parser.rs`,
  `meld-core/src/adapter/fact.rs`). v0.10 mitigated by panicking at
  adapter generation when these shapes appeared; v0.11 ships the
  proper per-element conditional pointer fixup. New `InnerPointer`
  descriptor on `CopyLayout::Elements.inner_pointers` (replaces the
  bare `(u32, CopyLayout)` tuple) carries a `Vec<DiscriminantGuard>`
  chain per inner pointer; `element_inner_pointers` in the parser
  now has `Option` / `Result` / `Variant` arms that recurse into the
  payload at the post-disc/aligned offset and append the enclosing
  discriminant to the chain; the FACT adapter's
  `emit_inner_pointer_fixup` per-element loop loads each guard's
  discriminant byte at element-relative offset, AND-evaluates the
  chain, and wraps the existing realloc + memory.copy + ptr-rewrite
  in an `If` so the fixup only fires when every enclosing arm
  holds. The LS-P-12 panic and the `has_pointer_bearing_conditional`
  helper are removed; the LS-P-12 / LS-P-18 regression tests are
  upgraded from `#[should_panic]` to structural assertions that pin
  the guarded `InnerPointer` shape. Mixed records (LS-P-18:
  `record { items: list<u8>, maybe: option<string> }`) now emit
  TWO inner pointers — one unconditional (the bare list field) and
  one guarded (the option payload). Fused adapters can now safely
  cross-memory-copy these common WIT types instead of refusing to
  generate.

- **UTF transcoders now emit U+FFFD instead of trapping on truncated input**
  (LS-P-16 + LS-P-19 upgrade, `meld-core/src/adapter/fact.rs`). v0.10
  closed two cross-memory leaks by trapping (`unreachable`) when
  `emit_utf16_to_utf8_transcode` encountered a lone high surrogate at
  end-of-input (LS-P-16) and when `emit_utf8_to_utf16_transcode`
  encountered a truncated multi-byte lead (LS-P-19, three sites for
  the 2/3/4-byte branches). The Canonical ABI's correct behaviour for
  malformed UTF input is **lossy replacement**, not abort. Both
  emitters now set `cp_local = 0xFFFD` and consume only the lead /
  lone code unit; the existing UTF-8 / UTF-16 encoders handle
  `0xFFFD` directly (3-byte UTF-8 `EF BF BD` / single UTF-16 BMP
  code unit). Fused adapters are now spec-compliant on malformed
  input rather than refusing to run. LS-P-16 and LS-P-19 regression
  tests updated to pin the new `I32Const(0xFFFD)` emission at all
  four sites.

## [0.10.0] - 2026-05-24

### Fixed

- **UTF-8→UTF-16 transcoding read 1–3 bytes past the input buffer for
  truncated multi-byte UTF-8 sequences — silent cross-memory leak,
  mirror of LS-P-16** (LS-P-19, UCA-P-3, H-2 / H-4 / H-4.4,
  `meld-core/src/adapter/fact.rs`). `emit_utf8_to_utf16_transcode`'s
  outer loop bounds-checked only the lead byte; each multi-byte
  branch then unconditionally read its continuation bytes at
  `src_idx + 1`/`+2`/`+3`. A UTF-8 string ending on a truncated
  multi-byte lead (e.g. a bare `0xE2` at the buffer tail) caused the
  adapter to load up to 3 bytes of attacker-adjacent caller memory,
  fold them into a synthesized code point, and emit the result as
  UTF-16 into the callee output. Conservative mitigation prepends a
  `src_idx + N >= input_len` `unreachable` trap to each multi-byte
  branch (N = 1/2/3). Promoted to approved loss scenario
  **LS-P-19** (priority high). Regression pinned by
  `ls_p_19_utf8_to_utf16_continuation_byte_oob_guard_emitted`.

- **LS-P-12 bypassed when a record mixed a covered pointer with a
  hidden conditional one — silent cross-memory dangling pointers in
  callee elements** (LS-P-18, UCA-P-3, H-4 / H-4.2,
  `meld-core/src/parser.rs`). The original LS-P-12 guard in
  `copy_layout(List(inner))` fired only when
  `element_inner_pointers(inner, 0)` was empty AND `inner` contained
  pointers. A record/tuple that mixed a covered field (bare
  `string`/`list`) with a hidden conditional pointer field (e.g.
  `option<string>`) made `element_inner_pointers` return a non-empty
  Vec from the covered field — the LS-P-12 panic didn't fire, and
  `copy_layout` produced `CopyLayout::Elements` whose
  `inner_pointers` omitted the option-payload pointer. The FACT
  adapter then never fixed up the conditional payload across
  memories, leaving callee elements with stale string pointers per
  `Some(_)`. Fix replaces the emptiness-based guard with a deep
  recursive `has_pointer_bearing_conditional(inner)` check (new
  helper) that walks Option / Result / Variant arms reachable
  through Records, Tuples, FixedSizeLists, and `Type` aliases. If
  any pointer-bearing conditional exists, `copy_layout(List(inner))`
  panics with the LS-P-18 marker. Promoted to approved loss scenario
  **LS-P-18** (priority high). Regression pinned by
  `ls_p_18_mixed_record_with_option_string_bypasses_p12_then_refuses`
  + positive sanity test
  `ls_p_18_pure_bare_pointer_record_still_works`.

- **Caller-encoding name match filtered on `ComponentTypeRef::Func`
  only, miscalibrated `string_transcoding` for mixed-encoding
  callers — defensive warn-before-heuristic** (LS-P-17, UCA-R-3,
  H-4 / H-4.4, `meld-core/src/resolver.rs`). Two structurally-
  identical lookup loops (primary around lines 2877–2910, fallback
  around 3175–3225) filtered `from_component.imports` on
  `ComponentTypeRef::Func(_)` to find a caller's `Lower` options
  for the resolved interface. WIT interface imports lower to
  `ComponentTypeRef::Instance(_)`, so the loops **never matched**
  for typical wit-component / wasm-tools output and fell through to
  a heuristic `caller_lower_map.iter().min_by_key(|(k, _)| **k)`
  that picked the lowest-indexed Lower's encoding for **every**
  interface. For single-encoding callers (the common case) this
  happens to be correct; for mixed-encoding callers (UTF-16 for one
  interface, UTF-8 for another — e.g. JS/.NET host components) the
  heuristic miscalibrated `string_transcoding` across the board,
  silently scrambling strings at one or more call boundaries.
  **Mitigation only**: detect mixed-encoding callers (`values()`
  not all identical) before the heuristic and emit a `log::warn!`
  with the LS-P-17 marker and the interface name. The full
  structural per-interface attribution (Instance-aliased func
  indices or per-interface lookup) is tracked as follow-up. **A
  confirmed Mythos finding** — surfaced by the mythos-auto
  delta-pass on PR #179, clean-room verified. Promoted to approved
  loss scenario **LS-P-17** (priority low — bug is latent for
  single-encoding callers). Regression pinned by
  `ls_p_17_mixed_caller_encoding_warns_before_heuristic_fallback`.

- **UTF-16→UTF-8 transcoding read 2 bytes past the input buffer on a
  lone high surrogate at the end of a UTF-16 string — silent
  cross-memory leak of adjacent caller bytes into the callee's UTF-8
  output** (LS-P-16, UCA-P-3, H-2 / H-4 / H-4.4,
  `meld-core/src/adapter/fact.rs`).
  `emit_utf16_to_utf8_transcode`'s only bounds check was
  `src_idx >= input_len` against the *first* code unit per iteration.
  When that code unit was a high surrogate (`[0xD800, 0xDC00)`), the
  surrogate-pair `If` arm unconditionally emitted a second
  `I32Load16U` at `mem16[ptr + (src_idx + 1) * 2]`. For input whose
  last code unit was a lone high surrogate, that load read 2 bytes
  past the caller-supplied UTF-16 buffer; those 2 attacker-adjacent
  bytes were treated as the "low surrogate" without validating
  `0xDC00 <= cu2 < 0xE000` and packed into a 4-byte UTF-8 sequence
  written to callee memory — silent cross-memory leak per
  transcoded string. `src_idx += 2` advanced past `input_len`, so
  the outer break check cleanly terminated the loop, no trap,
  silent corruption. **Conservative mitigation only**: inject an
  inline `src_idx + 1 >= input_len` check inside the surrogate-pair
  `If` arm and `unreachable`-trap on failure. The Canonical-ABI-
  correct behaviour replaces the lone surrogate with U+FFFD
  (3-byte UTF-8 `EF BF BD`) and continues; that upgrade is tracked
  as a separate structural follow-up. **A confirmed Mythos
  finding** — surfaced by the mythos-auto delta-pass on PR #179,
  independently clean-room verified. Promoted to approved loss
  scenario **LS-P-16** (priority high). Regression pinned by
  `ls_p_16_utf16_lone_high_surrogate_oob_guard_emitted`, a
  structural test that requires the LS-P-16 marker AND an
  `Unreachable` + `I32GeU` opcode pair to live inside the
  surrogate-pair `If` arm before the second `I32Load16U`.

- **Out-of-bounds `resource_type_id` silently misclassified as
  callee-defined — `[resource-rep]` / `[resource-new]` swap on the
  fused adapter** (LS-P-15, UCA-R-3, H-5 / H-1,
  `meld-core/src/resolver.rs`). `resolve_resource_positions` decided
  callee-vs-caller resource ownership via
  `.get(pos.resource_type_id as usize).map(|def| !matches!(def,
  ComponentTypeDef::Import(_))).unwrap_or(true)`. When the id
  exceeded `component_type_defs.len()` (stale id, alias remap past
  the local table, malformed input), `.get(...) → None` and
  `.unwrap_or(true)` silently classified the resource as
  *callee-defined* with no warning — the adapter emitted a
  `[resource-rep]` call where `[resource-new]` was correct (or vice
  versa), swapping the two resource-handle conversion sides on every
  fused cross-component call passing that handle. The handle
  type-checks on both sides, so the validator doesn't catch it.
  Reachability is bounded — the instance-graph path keys
  `resource_type_id` through validated parser-produced indices —
  making this **defensive hardening**, not a memory-safety
  emergency. Replaces the `unwrap_or(true)` with an explicit `match`:
  on `None`, emit `log::warn!` and `continue` so the position is
  dropped instead of silently misclassified; the downstream adapter
  will surface a loud missing-fixup error at adapter generation
  rather than silently swap. **A confirmed Mythos finding** —
  surfaced by the mythos-auto delta-pass on PR #179. Promoted to
  approved loss scenario **LS-P-15** (priority low). Regression
  pinned by
  `ls_p_15_out_of_bounds_resource_type_id_is_dropped_not_misclassified`.

- **Nested-list inner copy `buf_len = len * sub_elem_size` missed the
  overflow guard** (LS-P-14, UCA-P-3, H-2 / H-4 / H-4.1,
  `meld-core/src/adapter/fact.rs`).
  `emit_patch_nested_indirections` — the per-element fixup loop for a
  list-of-records (or tuples) — computed the byte count for each inner
  list's `cabi_realloc` + `memory.copy` by loading the callee's
  `len` field and multiplying by `sub_elem_size` with a bare
  `i32.mul`. `i32.mul` is modulo 2³², so a callee-supplied `len` near
  `u32::MAX / sub_elem_size` wrapped `buf_len` to a small value;
  the subsequent `old_ptr + buf_len > mem_bytes` bounds check used
  `i32.add` (also wrapping) and was bypassed. The adapter then
  allocated/copied only the wrapped byte count while the caller-side
  bulk copy of the outer element kept the original large `len` —
  silent inner-list truncation, plus OOB read/write into adjacent
  caller-allocated memory on every dereference past the truncated
  edge. The `emit_overflow_guard` helper (added as the LS-A-7 leg
  (a) fix for the outer copy paths) was never retrofitted to the
  inner copy. Fix stashes the loaded `len` into the existing
  `l_buf_len` scratch local, calls `emit_overflow_guard(body,
  l_buf_len, sub_elem_size as u32)` to trap via `unreachable` on
  wrapping, then re-fetches the local for the multiplication.
  **A confirmed Mythos finding** — surfaced by the mythos-auto
  delta-pass on PR #179. Promoted to approved loss scenario
  **LS-P-14** (priority high). Regression pinned by
  `ls_p_14_nested_list_inner_copy_emits_overflow_guard`, which
  emits a synthetic patch loop for `record { items: list<u32> }`
  (`sub_elem_size = 4`) and asserts the encoded function body
  contains an `Unreachable` opcode (the only place that opcode
  appears along this path is inside `emit_overflow_guard`).

- **Async adapter param-copy treated every consecutive `(i32, i32)`
  pair as a pointer pair, corrupting plain integer args** (LS-P-13,
  UCA-P-3, H-2 / H-4 / H-4.1,
  `meld-core/src/adapter/fact.rs`). The P3-async lift adapter
  (`emit_param_copy_step`, called from
  `generate_async_callback_adapter` /
  `generate_async_stackful_adapter`) walked `caller_type.params`
  looking for adjacent `(i32, i32)` slots and gated each match on
  `pointer_pair_positions.iter().any(|_| true)` — semantically
  `!is_empty()`. Every adjacent integer-pair argument was rewritten
  via `cabi_realloc` + cross-memory `memory.copy` as if it were a
  `(ptr, len)` string/list, using one integer as the source pointer
  and the other as the byte count. For `fn f(a, s: string, b, c)`
  the buggy code copied `(a, ptr_s)` and `(len_s, b)` as
  pointer-pair slots and missed the real string at flat index 1 —
  callee saw corrupted integer args, the real string was never
  copied, and `memory.copy` read from caller-memory addresses
  influenced by the caller. The resolver's
  `pointer_pair_param_positions` already returns the correct *flat*
  indices (computed via `flat_count`), and canonical lowering
  preserves param order between caller and callee component types —
  the heuristic walk's claim of a caller/callee mismatch was
  misleading. Replaces the whole walk with
  `site.requirements.pointer_pair_positions.clone()`. **A confirmed
  Mythos finding** — surfaced by the mythos-auto delta-pass on PR
  #179, clean-room verified. Promoted to approved loss scenario
  **LS-P-13** (priority high); regression pinned by
  `ls_p_13_pointer_pair_param_positions_is_flat_indices_not_just_nonempty`.

- **`list<option<string>>` / `list<result<string, _>>` / `list<variant
  with string payload>` silently produced stale cross-memory pointers
  in callee elements — defensive refusal (partial mitigation)** (LS-P-12,
  UCA-P-3, H-4 / H-4.2, `meld-core/src/parser.rs`).
  `element_inner_pointers` (the helper that builds the per-element
  inner-pointer descriptor consumed by `CopyLayout::Elements`) has no
  arms for `Option` / `Result` / `Variant` — its match falls through
  to `_ => {}`. So `copy_layout(list<option<string>>)` (and the
  Result/Variant analogues) classified as `CopyLayout::Bulk {
  byte_multiplier }` with no per-element pointer walk — even though
  `type_contains_pointers(option<string>) == true`. The FACT adapter's
  Bulk path is a flat `memory.copy(dst, src, len * byte_mult)` with
  no per-element fixup, so every option's `(ptr, len)` pair was copied
  verbatim into the callee — `ptr` still referencing the *source*
  component's memory. The callee then dereferenced a wild pointer for
  each `Some(...)` element. **Mitigation only**: `copy_layout` now
  detects the smoking gun (`element_inner_pointers` empty AND
  `type_contains_pointers(inner)`) and panics with a clearly-labelled
  `LS-P-12: …` message at adapter-generation time, converting silent
  cross-memory dangling-reference into a loud refusal. The full
  structural fix — Option/Result/Variant arms on `element_inner_pointers`,
  per-element `DiscriminantGuard` chains on the inner-pointer
  descriptor, and adapter-side per-element guard evaluation
  (structurally analogous to LS-P-10 on the list-element axis) — is
  tracked as follow-up. **A confirmed Mythos finding** — surfaced by
  the mythos-auto delta-pass on PR #179, clean-room verified.
  Promoted to approved loss scenario **LS-P-12** (priority high).
  Regression pinned by
  `ls_p_12_list_of_option_string_refuses_rather_than_silently_corrupts`,
  `ls_p_12_list_of_result_string_refuses`, and a positive sanity test
  `ls_p_12_pure_scalar_option_list_is_still_bulk` that pins the check
  is gated on `type_contains_pointers(inner)`.

- **Flat-name resolver silently overwrote duplicate module exports**
  (LS-P-11, UCA-R-3, H-5 / H-1, `meld-core/src/resolver.rs`,
  `meld-core/src/error.rs`). `resolve_via_flat_names` built its export
  index with a blind `HashMap::insert(key, …)` where `key` is the flat
  export name. When two core modules within one component both
  exported the same name, the second silently overwrote the first
  (last-writer wins), routing any importer of that name to the wrong
  module with no error or warning. The instance-graph resolver
  (taken whenever the component has an `InstanceSection`, which
  `wit-component` / `wasm-tools` always emit for multi-module
  components) is immune; the vulnerable path is practically
  unreachable for production components, **defensive hardening** for
  the synthetic-fixture and legacy single-module fallback shapes.
  Replaces the blind insert with an explicit collision check that
  returns a new `Error::DuplicateModuleExport { component_idx,
  export_name, first_module_idx, second_module_idx }`, mirroring the
  existing `DuplicateModuleInstantiation` pattern. **A confirmed
  Mythos finding** — clean-room verified, promoted to approved loss
  scenario **LS-P-11** (priority `low`); regression pinned by
  `ls_p_11_duplicate_flat_name_export_is_rejected`.

- **Nested conditional pointer pair omitted outer-discriminant guard —
  arbitrary cross-component read with attacker-controlled `(ptr, len)`**
  (LS-P-10, UCA-P-3, H-2 / H-4 / H-4.2, `meld-core/src/parser.rs`,
  `meld-core/src/resolver.rs`, `meld-core/src/adapter/fact.rs`). For a
  pointer-containing type nested inside an option/result/variant arm
  — `result<option<string>, u32>`,
  `variant { a(option<string>), b(u32) }`, `option<option<string>>`,
  etc. — `collect_conditional_pointers` /
  `collect_conditional_result_pointers` emitted a
  `ConditionalPointerPair` guarded **only** on the innermost
  discriminant. The four FACT adapter consumer loops processed each
  pair independently: load disc → compare to value → fire copy. When
  the runtime value was `Err(v: u32)` (or any sibling arm whose payload
  type is something else), the byte at the option's discriminant slot
  was actually the `u32` payload; if those bytes happened to read as
  `1`, the adapter sampled the adjacent slots as a `(ptr, len)` string
  pair and ran `cabi_realloc` + `memory.copy` with attacker-controlled
  source pointer and length — **an arbitrary cross-component memory
  read** that also hands the callee a forged string pointer pointing
  into the freshly allocated buffer. New `DiscriminantGuard` struct +
  `outer_guards: Vec<DiscriminantGuard>` field on
  `ConditionalPointerPair`; both collectors thread the enclosing
  discriminant chain through their recursion and stamp it onto each
  emitted pair. Two new fact-adapter helpers
  (`emit_conditional_guard_chain_flat` /
  `emit_conditional_guard_chain_byte`) emit each guard's `(load disc,
  I32Const value, I32Eq)` and `I32And` them before the existing `If` /
  copy block. The innermost guard stays in the existing
  `discriminant_*` fields, so single-level conditionals (empty
  `outer_guards`) behave identically. **A confirmed Mythos finding** —
  surfaced by the mythos-auto delta-pass on PR #179, independently
  clean-room-verified as a real memory-safety hazard, promoted to
  approved loss scenario **LS-P-10**; regression pinned by
  `ls_p_10_nested_conditional_pointer_carries_outer_guard_chain`.

- **`total_flat_params` used `Iterator::sum::<u32>()` instead of a
  saturating fold** (LS-P-9, UCA-P-3, H-2 / H-4,
  `meld-core/src/parser.rs`). The Component Model canonical ABI picks
  the calling convention from `total_flat_params`: `<=
  MAX_FLAT_PARAMS` (16) → flat; `>` → params-ptr. `flat_count` for a
  `FixedSizeList` is `flat_count(elem).saturating_mul(len)`
  (LS-P-4), so a nested `FixedSizeList` can produce a per-param
  `flat_count` of `u32::MAX`. A bare `.sum()` over `u32` then panics
  in debug on `u32::MAX + 1` and **wraps to a small value** in
  release; the wrapped total compares `<= 16` and the adapter selects
  the flat convention for a function that genuinely needs params-ptr
  — call-site lowering and callee-side lifting disagree on the ABI
  slot. The sibling area-size accumulators inside
  `params_area_byte_size` / `return_area_byte_size` already use
  `saturating_add` (LS-P-6); this calling-convention picker was
  missed. Replaces `.sum()` with `.fold(0u32, u32::saturating_add)`.
  **A confirmed Mythos finding** — surfaced by the mythos-auto
  delta-pass on PR #179, promoted to approved loss scenario
  **LS-P-9**; regression pinned by
  `ls_p_9_total_flat_params_saturates_across_params`.

- **Record/tuple field-walk added the unpadded child size, undercounting
  every offset and size built on it** (LS-P-8, UCA-P-3,
  H-4 / H-4.1 / H-4.2, `meld-core/src/parser.rs`). The Component Model
  canonical ABI lays out a record/tuple as `s = 0; for each field f:
  s = align_to(s, alignment(f)); s += size(f)`, where `size(f)` for an
  aggregate field is its *full padded* size. In this codebase the full
  padded size is `canonical_abi_element_size`; `canonical_abi_size_unpadded`
  is the outer type *without* its own trailing align-up. Roughly 25
  field-walk sites — the `Record` / `Tuple` arms of
  `canonical_abi_size_unpadded`, `collect_pointer_byte_offsets`,
  `collect_pointer_byte_offsets_with_layout` (the LS-P-7 helper),
  `collect_conditional_result_pointers`, `collect_return_area_type_slots`,
  `collect_resource_byte_positions`, `element_inner_pointers`,
  `element_inner_resources`, plus the top-level params/results walks in
  `params_area_byte_size`, `return_area_byte_size`,
  `pointer_pair_params_byte_offsets`, `pointer_pair_result_offsets`,
  `params_area_slots`, `return_area_slots`,
  `resource_params_area_positions`, `resource_result_positions`, and
  `conditional_pointer_pair_result_positions` — advanced the running
  offset by `canonical_abi_size_unpadded(field)` instead of
  `canonical_abi_element_size(field)`. The per-field `align_up` on the
  next field does NOT re-absorb the preceding field's omitted trailing
  pad when the next field has *smaller* alignment, so a
  `tuple<record { u32, u8 }, u8>` came out with `_unpadded` 6 and
  `element_size` 8 instead of the spec's 9 / 12, and a `list<u32>`
  following `record { u32, u8 }` was located at offset 5 instead of 8.
  Wrong field offsets flow into the FACT adapter's pointer-pair load,
  list-copy byte length, and inner pointer-fixup walk; the area-size
  callers under-size the `cabi_realloc` buffer (LS-P-6 hazard class
  reached via the per-field primitive rather than the cross-field `+=`).
  Fix replaces `canonical_abi_size_unpadded(field)` with
  `canonical_abi_element_size(field)` at the 25 field-walk sites;
  `canonical_abi_size_unpadded` itself still returns the outer size
  minus its own trailing pad (its contract is unchanged —
  `canonical_abi_element_size` recovers the pad). **A confirmed Mythos
  finding** — surfaced by the mythos-auto delta-pass on PR #179, with
  the auto-runner mis-locating the bug as the option/variant/result
  payload contribution (which is actually spec-correct); independent
  clean-room verification corrected the location to the Record/Tuple
  field accumulation. Promoted to approved loss scenario **LS-P-8**;
  regression pinned by
  `ls_p_8_record_tuple_field_accumulation_uses_padded_field_size`.

- **Conditional-pointer `CopyLayout` computed for the composite payload,
  not the pointer leaf** (LS-P-7, UCA-P-3, H-4 / H-4.1 / H-4.2,
  `meld-core/src/parser.rs`). `collect_conditional_pointers` (flat-param
  path) and `collect_conditional_result_pointers` (retptr byte-offset
  path) emit one `ConditionalPointerPair` per pointer leaf inside an
  `option` / `result` / `variant` payload. They enumerated each leaf's
  position correctly but computed the `CopyLayout` once by calling
  `copy_layout` on the *whole payload type* and reusing it for every
  position. `copy_layout` only special-cases a bare `string` / `list`;
  any composite payload (`record`, `tuple`, `fixed-length-list`) fell
  to its `_ => Bulk { byte_multiplier: 1 }` fallback. So a `list<u64>`
  leaf inside `option<tuple<u32, list<u64>>>` or
  `result<record { items: list<u64> }, E>` was tagged `Bulk { 1 }`
  instead of `Bulk { 8 }` — the adapter copies `len * 1` bytes, a 7/8
  silent under-copy — and a pointer-containing `list<string>` leaf,
  whose correct layout is `Elements` with recursive inner-pointer
  fixup, collapsed to flat `Bulk`, dropping the fixup so the callee
  dereferences pointers still addressing the source memory (the LS-R-2
  misclassification class, on the conditional path). New
  `collect_pointer_positions_with_layout` /
  `collect_pointer_byte_offsets_with_layout` helpers carry each
  String/List leaf's own `CopyLayout` alongside its position; the now
  dead `copy_layout_for_string_or_list_at` shim is removed. **A
  confirmed Mythos finding** — surfaced by the mythos-auto delta-pass
  on PR #179, promoted to approved loss scenario **LS-P-7**; regression
  pinned by
  `ls_p_7_conditional_pointer_layout_is_per_leaf_not_per_composite`.

- **Area-size accumulators wrapped, undoing `canonical_abi_size_unpadded`
  saturation** (LS-P-6, UCA-P-3, H-2 / H-4 / H-4.1,
  `meld-core/src/parser.rs`). `params_area_byte_size` and
  `return_area_byte_size` accumulated each field with a bare
  `size += canonical_abi_size_unpadded(ty)`. `canonical_abi_size_unpadded`
  saturates to `u32::MAX` for a pathological `fixed-length-list`
  (LS-P-4), but the LS-P-4 fix did not reach these two cross-field
  accumulators: once a first field saturated `size`, the next field's
  `+=` overflowed — a debug build panics, a release build wraps
  `u32::MAX` down to a small value. The resolver stores that wrapped
  value as `params_area_byte_size`; the FACT adapter passes it to
  `cabi_realloc`, under-allocating the params buffer and then writing
  every parameter into it — an OOB write into callee memory. The
  sibling Record/Tuple accumulators inside `canonical_abi_size_unpadded`
  already used `saturating_add`; these two were missed. Both `+=`
  sites are now `size.saturating_add(...)`. **A confirmed Mythos
  finding** — surfaced by the mythos-auto delta-pass on PR #179,
  validated with a panicking PoC, promoted to approved loss scenario
  **LS-P-6**; regression pinned by
  `ls_p_6_area_byte_size_saturates_across_fields`.

- **`flat_byte_size` underestimated `result`/`variant` flat width**
  (`meld-core/src/parser.rs`). Surfaced by the mythos-auto delta-pass
  on PR #178: `flat_byte_size` computed the payload of `result<T,E>`
  and `variant` as `max(flat_byte_size(arm))` rather than the
  Component Model's element-wise `flatten_variant` JOIN. When two
  arms flatten to a different *number* of core values, `max` of byte
  totals underestimates — `result<u64, string>` returned 12 where
  the joined sequence `[i32, i64, i32]` is 16. Rewrites
  `flat_byte_size` over a new `flat_width_list` helper that
  materialises each type's flat core-value width list and JOINs
  variant arms element-wise; non-variant types are unchanged. The
  helper caps its list length (`FLAT_WIDTH_CAP`) so a pathological
  nested `fixed-length-list` still saturates to `u32::MAX` rather
  than allocating an unbounded `Vec` (preserves the LS-P-4
  saturation contract). This is correctness hygiene on a `pub fn`:
  the mythos-auto finding's claimed OOB-write impact was rejected on
  validation — `flat_byte_size` has no in-tree consumers, so there
  is no reachable hazard and no LS-N entry; a future consumer would
  nonetheless have inherited the wrong value.

### Added

- **Regression guard for the `parse_core_module` section-range
  invariant** (issue #174 Step 5, `meld-core/src/parser.rs`). The
  v0.5 post-ship Mythos sweep flagged an unverified LS-P-5-sibling
  hypothesis: `parse_core_module` stores `reader.range()` for the
  element/data sections and `parse_element_segments` /
  `parse_data_segments` slice `module.bytes[start..end]` from it
  without an explicit bounds check. Mythos delta-pass verdict:
  **NO FINDINGS**. Unlike `ModuleSection::unchecked_range` (the
  LS-P-5 site), a core-module element/data section is only framed
  once `wasmparser` has its declared bytes — a truncated section
  makes `parse_all` yield an `Err`, propagated by
  `parse_core_module`'s `payload?`, so no out-of-bounds range is
  ever stored. Adds `truncated_core_section_errors_rather_than_yielding_oob_range`
  to pin that `wasmparser` framing guarantee: if a future bump
  changes it, the test fails and the hypothesis reopens.

### Changed

- **`meld fuse` warns when the `multi` memory default is used**
  (issue #172, `meld-cli`). The default `--memory multi` produces a
  multi-memory core module that `wasm-opt` rejects without
  `--enable-multimemory` and that has no single-address-space (MCU)
  lowering for `synth`. A user on the happy path
  (`meld fuse a b -o fused.wasm`) previously hit that wall silently
  at the next tool. `meld fuse` now prints a warning naming the
  downstream implication and pointing at
  `--memory shared --address-rebase`, and the `--memory` help text
  documents it. The *default itself* is intentionally left at
  `multi` — flipping it is a high-blast-radius change, and `shared`
  carries its own caveat (broken under `memory.grow`, currently
  labelled "legacy mode"), so the default flip is deferred as a
  separate decision (#172 option 1) rather than made here.

## [0.9.0] — 2026-05-20

### Fixed

- **mythos-auto aggregate job: `gh` → `curl`**
  (`.github/workflows/mythos-auto.yml`). The `aggregate` job composed
  the sticky PR comment and applied the `mythos-pass-done` label via
  `gh api` / `gh pr edit`, but the GitHub CLI is not installed on the
  `light` runner — the step exited 127 (`gh: command not found`),
  blocking the label even when the Mythos scan returned NO_FINDINGS.
  Rewrites both the comment upsert and the label apply with `curl`
  against the REST API (`curl` + `jq` are universally present). The
  markdown body is JSON-encoded with `jq -Rs '{body: .}'` so nothing
  in the model-authored hypothesis text can break the request. Also
  registers `meld-core/src/p3_stream.rs` in the Mythos Tier-5 path
  lists (`mythos-gate.yml`, `mythos-auto.yml`) — deferred from #173,
  which could not modify `mythos-auto.yml` and still be scanned by
  it (claude-code-action self-validates the invoking workflow against
  `main`). This PR touches only the workflow files, so its own
  auto-runner detect job finds no Tier-5 source and skips the scan.

### Added

- **Cross-component `stream<T>` pairing detection** (issue #141,
  ADR-3, `meld-core/src/p3_stream.rs`). Foundation for the in-module
  stream adapter: when meld fuses two components that share a
  `stream<T>` endpoint, today both sides still route every chunk
  through host `pulseengine:async` imports. This PR adds the
  detection half — a `StreamPairGraph` built at resolve time that
  inventories which fused components form producer → consumer stream
  pairings. The graph is attached to `DependencyGraph` next to the
  resource graph. A `StreamPair` is a conservative *candidate*: it is
  recorded only when two fusion-connected components have
  complementary roles (one `StreamWrite`, one `StreamRead`) on a
  stream of the **same element type** — pairing on matching element
  type is the line between an honest candidate and a hallucinated
  one. The ring-buffer (same-memory) and copy-chain (cross-memory)
  adapter *emitter* is a runtime-verified follow-up (ADR-3 Path N);
  cross-component stream codegen is only correct once executed on a
  real runtime, so it is deliberately not in this PR. ADR-3 records
  the design; SR-33's detection half is satisfied here, the codegen
  half by the follow-up. 9 unit tests including the 4 ADR-3 gating
  fixtures. Registering `p3_stream.rs` in the Mythos Tier-5 path
  lists is a separate follow-up — claude-code-action self-validates
  that the invoking workflow matches `main`, so a PR cannot both
  modify `mythos-auto.yml` and be scanned by it.

### Changed

- **CI workflows now skip on docs/safety-only changes**
  (`.github/workflows/{bench,fuzz,ci}.yml`). Adds conservative
  `paths-ignore` filters to bench, fuzz, and ci workflows: PRs that
  only edit Markdown, `safety/`, `scripts/mythos/`, or
  `tools/*.py` skip the rust-cpu-hungry jobs (~9 jobs saved per
  docs-only PR). The LS-N gate, mythos-gate, and mythos-auto
  workflows are untouched — they need to keep firing on those very
  paths (`safety/stpa/loss-scenarios.yaml` is what the LS-N gate
  reads). Substantive code PRs are unaffected. Pulls meld's
  footprint on the shared smithy fleet down without losing
  regression signal on real changes.

### Fixed

- **LS-A-8 regression coverage** (`meld-core/src/adapter/fact.rs`).
  PR f0e981b fixed the `resource_rep_imports.values().next()`
  HashMap-iteration-order bug in `analyze_call_site` (inner-list
  borrow rep_func selection) by threading a pre-resolved
  `rep_import: Option<(String, String)>` through `InnerResource` and
  looking up per-type. The fix landed without a dedicated
  regression test; the LS-N verification gate surfaced this as the
  **last** missing-bucket entry. Adds two tests:
  `ls_a_8_inner_list_rep_func_selected_by_type_not_iteration_order`
  (adversarial 2-resource list, asserts per-byte-offset fixups map
  to the correct rep_func — sampled 32× to make any residual
  HashMap-order leak observable) and
  `ls_a_8_no_rep_import_skips_fixup_rather_than_picking_arbitrary`
  (pins the `rep_import=None` skip-with-warning path against the
  pre-fix arbitrary-fallback regression). Gate verdict moves from
  18/19 verified to **19/19 — full coverage**. The advisory
  missing-bucket is now empty.

- **Fuzz smoke `sanitizer is incompatible with statically linked
  libc` recurrence** (`.github/workflows/fuzz.yml`, #168). The
  toolchain install was requesting `x86_64-unknown-linux-musl` as
  an extra target. cargo-fuzz's `--release` reuse path can pick up
  that musl target on cache restore, and musl statically links libc
  which is incompatible with the AddressSanitizer cargo-fuzz
  injects. The fuzz_parse_component / fuzz_resolver_terminates
  failures attributed to runner config-drift (#139 §3) were
  actually workflow-side: same failure on the "good" runner-7 once
  the musl cache hit. Drops the `targets: x86_64-unknown-linux-musl`
  line and version-bumps the `actions/cache` key to `v2-` to
  invalidate any contaminated snapshots. Root-cause analysis
  contributed by smithy team on the #168 thread.

- **mythos-auto.yml missing `id-token: write` permission**
  (`.github/workflows/mythos-auto.yml`). After the unzip block on
  rust-cpu runners cleared (#167), the next mythos-auto run
  surfaced a third plumbing issue: claude-code-action calls
  `core.getIDToken()` early in `setupGitHubToken`, which requires
  the OIDC token issuer URL. Without `id-token: write` in
  `permissions:`, the action gets "Unable to get
  ACTIONS_ID_TOKEN_REQUEST_URL env variable" and aborts before
  running its prompt. Adds the permission with an inline comment
  explaining the requirement. Discovered by PR #169's matrix scan
  on the now-unzip-fixed runner image.

- **LS-A-9 regression coverage** (`meld-core/src/adapter/fact.rs`).
  PR fixed the callback-mode `if code == WAIT` branch that silently
  treated `POLL (3)` as a YIELD fall-through (dropping host-ready
  events on the callback handshake), but landed without a dedicated
  test. The LS-N verification gate surfaced this gap. Adds
  `ls_a_9_callback_adapter_dispatches_both_wait_and_poll`, which
  drives `generate_async_callback_adapter` end-to-end against a
  minimal merged-module fixture (lift func + `[callback]` companion
  + `[waitable-set-poll]` import) and asserts the emitted body
  contains the canonical `i32.const 2 / i32.eq / local.get … /
  i32.const 3 / i32.eq / i32.or` byte sequence in order. Gate
  verdict moves from 17/19 verified to **18/19** — only LS-A-8 left
  in the missing bucket. **First PR to touch a Tier-5 file** since
  `mythos-auto.yml`'s plumbing fixes (#164), so this also serves as
  the auto-runner's first true end-to-end matrix-scan smoke test.

- **LS-CP-4 regression coverage + LS-N gate integration-test scan**
  (`tools/run_ls_verification.py`,
  `meld-core/tests/dwarf_strip.rs`). The LS-N verification gate was
  previously invoking `cargo test --lib`, which filtered out
  integration tests under `<package>/tests/`. Three pre-existing
  tests in `dwarf_strip.rs` (`default_strips_dwarf`,
  `passthrough_preserves_dwarf`, `default_is_strip`) already pin
  LS-CP-4 ("DWARF passthrough emits address-incorrect debug info on
  fused output") via Phase 1.5's Strip-default policy, but the gate
  reported the entry as missing because the test names didn't match
  the `ls_cp_4_*` convention AND the integration-test binary
  wasn't being scanned. Adds three convention aliases delegating to
  the existing test bodies, and drops `--lib` from the gate runner
  so both lib and integration tests participate. Gate verdict moves
  from 16/19 verified to **17/19 verified**; remaining
  missing-bucket entries are LS-A-8 and LS-A-9 (both need
  net-new tests, not aliases).

- **LS-A-19 regression coverage** (`meld-core/src/merger.rs`). PR #156
  fixed the `imp.name.ends_with(rn)` suffix-collision bug
  (`float` / `bigfloat` cross-resource confusion) but landed without
  a regression test. The LS-N verification gate (#161) surfaced this
  gap as the "missing test" advisory bucket. Extracts the
  exact-match lookup into a private helper
  `find_exact_resource_import_idx` and adds three regression tests:
  `ls_a_19_exact_match_picks_float_not_bigfloat`,
  `ls_a_19_no_match_returns_none_even_with_suffix_collision`, and
  `ls_a_19_resource_new_lookup_is_also_exact`. Gate result moves
  from 15/19 verified to 16/19; remaining missing-bucket entries are
  LS-CP-4 (likely subsumed by #130 Phase 2), LS-A-8, LS-A-9.

### Added

- **Mythos delta-pass auto-runner** (`.github/workflows/mythos-auto.yml`).
  Automates the human-driven discover protocol that
  `mythos-gate.yml` enforces by label. On every PR that touches a
  Tier-5 file, runs `anthropics/claude-code-action` (SHA-pinned)
  against each touched file with `scripts/mythos/discover.md` as
  the prompt, captures a structured `{verdict: NO_FINDINGS | FINDING}`
  JSON via `--json-schema`, and posts a sticky `<!-- mythos-auto-gate -->`
  PR comment with per-file results. Applies `mythos-pass-done` when
  every file is `NO_FINDINGS`; fails the job (without applying the
  label) when any file is `FINDING`. Single-actor scoped — runs only
  when both `github.actor == 'avrabe'` and the immutable
  `github.actor_id == '10056645'` match, and only on
  `pull_request` (not `pull_request_target`) so fork PRs never see
  the OAuth token. Auth flow uses `CLAUDE_CODE_OAUTH_TOKEN` from the
  maintainer's Max-plan subscription (no separate API billing). The
  detect job path-shape-validates every Tier-5 file
  (`^[a-zA-Z0-9/_.-]+$`) before piping into the matrix so a hostile
  path cannot inject through `${{ matrix.file }}` interpolation
  downstream. The label-only `mythos-gate.yml` remains the source of
  truth; the auto-runner is *one way* the label gets applied.

- **LS-N verification gate**
  (`.github/workflows/verification-gate.yml`,
  `tools/run_ls_verification.py`, `tools/post_verification_comment.py`).
  PR-time gate that enforces the test-naming contract: each
  `status: approved` entry in `safety/stpa/loss-scenarios.yaml` must
  have at least one `#[test] fn ls_<letter>_<num>_*` in `meld-core`
  (e.g. `LS-A-11` → `ls_a_11_*`). Runs the matching tests via cargo,
  buckets results as passed / failed / missing, and upserts a single
  sticky PR comment (marker `<!-- meld-ls-verification-gate -->`).
  Failed tests hard-fail the gate; missing tests are advisory so the
  10 older approved entries with ad-hoc test names (e.g. PR #114's
  `test_canonical_abi_size_fixed_size_list_saturates_on_overflow`
  for LS-P-4) can migrate incrementally rather than blocking every
  PR. Adapted from spar's rivet-driven verification gate
  (pulseengine/spar@ba329f3d); meld substitutes its STPA loss-
  scenario artifacts for rivet's executable artifacts, resolving
  test linkage via naming convention. The same script runs locally
  via `python3 tools/run_ls_verification.py`.

## [0.8.1] — 2026-05-16

### Fixed

- **Extended-const initializer / offset truncation** (LS-A-11, UCA-M-6,
  H-1 / H-2 / H-3.3). Two const-expression parsers in meld-core read
  only the first operator and discarded the rest, silently truncating
  any wasm 2.0 `extended-const` expression. A data / element segment
  with offset `(i32.const 5)(i32.const 10) i32.add` landed at offset 5
  instead of 15; a global initialized to `(i32.const 100)(i32.const 23)
  i32.add` (intended 123) was emitted as 100. Affected
  `segments.rs::parse_const_expr_with_value` (data + element offsets)
  and `merger.rs::convert_init_expr` (global initializers). Fix
  introduces shared `fold_extended_const_i32` /
  `fold_extended_const_i64` helpers that walk all operators with a
  small stack-machine interpreter (i32/i64 add/sub/mul with wrapping
  semantics) and return the folded scalar. Regression pinned by 6
  tests covering all three arithmetic ops and the single-const
  passthrough. Surfaced by the post-v0.8.0 Mythos delta-pass sweep on
  the remaining 8 Tier-5 files (the protocol introduced in #151).

- **Resource graph + merger key-matching bugs** (LS-A-17, LS-A-18, LS-A-19;
  UCA-F-2 / UCA-M-9). Four sites in `meld-core` either dropped the
  interface dimension of `(component, interface, resource_name)` tuples
  or used substring/suffix matching where exact match was required:
  - `resource_graph.rs` definer purge ignored the iface when removing
    defines_cache entries, purging legitimate definers when an
    unrelated component imported a resource sharing the name.
  - `resource_graph.rs` terminal-exporter pass used over-broad
    `to_also_imports_resource` check that classified a component as a
    re-exporter if any of its imports carried any resource interface.
  - `resource_graph.rs` only registered resource nodes for
    `[resource-drop]X` imports on pure-consumer components; re-exporters
    that dropped a foreign resource had their drop calls invisible to
    the graph.
  - `merger.rs::add_unresolved_imports` dedup-skip path matched
    `imp.name.ends_with(rn)`, so two resources sharing a suffix (e.g.
    `float` / `bigfloat`) collided into the same tracking entry.
  All four led to silent cross-resource confusion or wrong-handle-table
  routing with no host trap. Fixes scope each comparison to the full
  `(comp, iface, rn)` tuple or use exact-match against the full
  `[resource-{rep,new,drop}]<name>` import string.

- **HashMap iteration non-determinism in resource / realloc fallbacks**
  (LS-A-15, UCA-M-10, H-7 / H-3 / H-4.3). Three sites resolved
  cross-component routing via `HashMap::iter().find(...)`, which picks
  an arbitrary entry per hash-seed-randomised iteration order. When
  multiple entries matched, the chosen entry varied per run —
  producing non-reproducible fused output bytes and, in some cases,
  routing a call to the wrong target. Affected:
  - `merger.rs::component_realloc_index` fallback when a component
    has multiple modules each with `cabi_realloc` — could pick a
    realloc bound to a different memory than the calling site.
  - `merger.rs` handle-table fallbacks at two sites — ties between
    candidate handle tables broken by iteration order.
  - `resolver.rs::resolve_resource_positions` last-resort fallback
    on `[resource-rep]` / `[resource-new]` prefix collisions.
  Fix: collect candidate keys, sort, pick `.first()`. Deterministic
  tie-breaking by lowest module index / smallest type-id /
  lexicographic key. Picks may still be semantically wrong if
  multiple distinct resources share a prefix (Step 6 alias propagation
  is the right structural mitigation), but the output is now
  reproducible across runs.

- **`flags<N>` canonical ABI silently modeled as `Record<N × Bool>`**
  (LS-A-20, UCA-P-10, H-4 / H-4.1). `parser.rs::convert_wp_defined_type`
  mapped a Component-Model `flags<N>` to `Record(N × Bool)`, so the
  downstream canonical-ABI helpers (`flat_count`,
  `canonical_abi_size_unpadded`, `canonical_abi_align`, etc.) computed
  flat=N, size=N bytes, align=1. The spec requires flat=ceil(N/32) i32
  words, size=ceil(N/8) padded to power-of-2 storage class, align ∈
  {1, 2, 4}. A function taking `flags<17>` crossed meld's params-ptr
  threshold (`total_flat_params > 16`) while the producer kept on the
  flat path — silent calling-convention mismatch between fused and
  composed paths. Bug shipped since March 2026 (~2 months, multiple
  releases). Fix adds `ComponentValType::Flags(Vec<String>)` variant,
  has the parser produce it directly, and adds explicit Flags arms to
  every canonical-ABI function that walks ComponentValType. Regression
  pinned by `ls_a_20_flags_canonical_abi_matches_spec` (covers
  N=1/8/9/17/32/33) and `ls_a_20_flags_parser_produces_flags_variant`.

- **P3 async detection: mixed-mode stackful, substring type classification,
  stream-write over-count** (LS-A-12, LS-A-13, LS-A-14). Three independent
  defects in `meld-core/src/p3_async.rs` surfaced by the post-v0.8.0 Mythos
  delta-pass.
  - `P3AsyncFeatures::uses_stackful_lift()` was derived as `uses_async_lift
    && !uses_callback_lift`, mis-classifying mixed-mode components (one
    callback-mode lift + one stackful-mode lift) as callback-only.
    Now tracks the stackful presence via a new independent
    `uses_stackful_lift_internal: bool` set per-lift in `detect_features`.
  - `StreamWriteResult::decode(ret, requested)` folded any
    `written >= requested` into `Complete { written }`, including the
    out-of-contract `written > requested` case. A buggy / hostile runtime
    returning `n > data_len` could drive callers to advance their cursor
    past the source buffer. Now classifies as `Unknown(ret)` so callers
    see a clear contract violation instead of silent corruption.
  - `detect_features` classified P3Async types via `desc.contains("stream")`
    / `desc.contains("future")`, so `future<stream<u8>>` matched "stream"
    first and landed in `stream_types`. Now classifies on the **root
    constructor** of the type description.

- **Wrapper drops source canonical options for lifts** (LS-A-16, UCA-W-2,
  H-1 / H-4). `component_wrap.rs::find_lift_type_for_interface_func`
  built a `{iface}#{func}` target export name but never compared it
  against anything, returning the first lift entry for every (iface,
  func) request. For multi-export components, every export silently
  received the first lift's type and canonical options (including
  `string_encoding`). A guest compiled with `--string-encoding=utf16`
  had every export's encoding downgraded to whatever the first lift
  declared. Same family as the wasmtime 2026-04-09 CM-transcoding CVE
  wave; silent mojibake / truncated strings, no trap. Fix routes lift
  lookup via export-name match (wit-bindgen `{iface}#{func}`
  convention) and propagates the source `CanonStringEncoding` through
  a new `source_string_encoding_option` helper. Lower-side encoding
  propagation and lift-side `Memory(0)` hardcoding in multi-memory
  mode remain deferred — they need additional source-memory-index
  threading and land in a follow-up under the same UCA.

### Added

- **Mythos delta-pass CI gate** (`.github/workflows/mythos-gate.yml`,
  `scripts/mythos/HOWTO-gate.md`). Blocks merge of PRs that modify
  Tier-5 source files (parser, merger, resolver, rewriter,
  component_wrap, p3_async, adapter/, resource_graph, segments) until
  the author records a Mythos delta-pass on the touched files —
  evidence as a PR comment plus the `mythos-pass-done` label.
  Motivated by LS-A-10 (CABI alignment padding in async-lift retptr
  writeback), which the v0.8.0 pre-release pass found but which had
  silently lived in the callback emitter since #128. A PR-time gate
  would have caught it at review time rather than at the release
  boundary. The gate does not automate the LLM-driven pass itself;
  that's tracked separately and requires API-key / cost design.

- **Stackful async-lift cross-memory `(ptr, len)` return** (SR-32 follow-up,
  sub-#94). The stackful trampoline emitter now handles the case where a
  stackful async lift returns a `string` or `list<T>` and the caller and
  callee live in different linear memories. v0.8.0 errored out on this
  path; v0.8.1 routes it through the same `emit_ptr_pair_result_writeback`
  helper the callback emitter uses — `cabi_realloc` in caller memory,
  cross-memory `memory.copy`, nested-indirection patch if the list
  element carries indirections, then `(new_ptr, len)` written to retptr.
  Both emitters now share the writeback contract single source of truth.
  Regression pinned by
  `stackful_ptr_pair_return_emits_realloc_memcopy_retptr_writes`.

## [0.8.0] — 2026-05-14

### Fixed

- **CABI alignment padding in async-lift retptr writeback** (LS-A-10,
  UCA-A-13, H-4 / H-4.5). Both `generate_async_callback_adapter` and
  `generate_async_stackful_adapter` advanced the retptr byte offset by
  only the flat size of each result global (4 or 8 bytes) and never
  aligned up to the next field's natural alignment. For any P3 async
  lift returning an aggregate whose flat lowering mixes 4- and 8-byte
  values (record `{u32, u64}`, tuple `(s32, s64)`, `result<u64, u32>`,
  etc.), the i64 / f64 field was stored at the wrong canonical-ABI
  offset and the caller's canon.lower read stale/zero bytes. Silent
  data corruption — wasm engines treat `MemArg.align` as a hint and
  do not trap. Fix extracts the writeback into a shared
  `emit_globals_to_retptr_cabi` helper that pads via `align_up` before
  each store. Surfaced by the v0.8.0 pre-release Mythos delta-pass on
  `adapter/fact.rs`; regression pinned by
  `cabi_alignment_stackful_retptr_writes_i64_at_offset_8`.

### Added

- **P3 stackful lifting — ABI foundation** (#140 / SR-32, sub-#94).
  Adds four new host-intrinsic imports under `pulseengine:async` —
  `thread_new`, `thread_switch_to`, `thread_yield`, `thread_exit` —
  exposed as `HostIntrinsic::Thread*` variants with pinned signatures
  and a new `thread` constants module. `P3AsyncFeatures::uses_stackful_lift()`
  returns true when a component declares `(canon lift ... async ...)`
  without a `(callback ...)` option. ADR-1 addendum (2026-05-13)
  documents the two-mode lifting policy and emission contract.
  Verified by `stackful_intrinsic_signatures_pinned` and
  `stackful_lift_is_async_without_callback`.

- **P3 stackful lifting — trampoline emitter** (#140 / SR-32, sub-#94).
  `FactStyleGenerator::generate_async_stackful_adapter` emits the
  adapter trampoline for async-lift exports that declare no
  `(callback ...)` option. The dispatcher routes async-lift sites
  based on the presence of a `[callback]<export>` companion in the
  merged module; absence routes to the stackful path. Shipped design
  is a direct call to the lift function — the runtime treats the call
  as a transparent fiber boundary, suspending on `task.wait` and
  resuming on awaited events. The Phase 1 `thread_*` ABI surface
  remains valid for component-internal concurrency but is not consumed
  by this trampoline. ADR-1 addendum 2026-05-13 (b) records why this
  design replaced the originally sketched `thread_new` + drive-loop
  approach (avoids per-export wrapper functions and per-export
  `$fiber_done` globals injected late in the adapter pass). Cross-
  memory `(ptr, len)` result returns from stackful mode are deferred
  to a follow-up under the same #140 and produce an explicit error
  for now. The step 0.5 cross-memory param copy was extracted into
  a shared `emit_param_copy_step` helper used by both callback and
  stackful paths (SR-12 / SR-17 contract single source of truth).
  Verified by `sr32_has_callback_export_detects_companion`,
  `sr32_stackful_emitter_handles_no_shim_with_default_results`, and
  `sr32_stackful_emitter_shape_pins_call_drop_globalget` (byte-scan
  pin on the emitted wasm shape).

## [0.7.0] — 2026-05-11

### Added

- **Explicit DWARF policy** (`DwarfHandling::{Strip, PassThrough}` on
  `FuserConfig`, default `Strip`). Phase 1.5 of issue #130
  (witness-mapping epic). Until Phase 2 ships an address-remap pass,
  passing input `.debug_*` sections through verbatim produces source-
  line attribution that points at wrong instructions in the merged code
  section — strictly worse than no DWARF for downstream MC/DC tooling
  (`pulseengine/witness`). The new default drops `.debug_*` sections;
  `PassThrough` is opt-in for the rare case a caller wants the lossy
  prior behaviour. Recorded in attestation `tool_parameters` as
  `dwarf_handling = "strip" | "passthrough"`. Verified by
  `meld-core/tests/dwarf_strip.rs`. Lands #135.

### Safety / STPA

- New approved loss scenario: **LS-CP-4** (DWARF passthrough emits
  address-incorrect debug info on fused output, [H-7]).

### Breaking

- Default DWARF handling changed: `.debug_*` sections are now dropped
  from fused output by default. Callers that previously relied on
  passed-through DWARF must opt in with
  `FuserConfig { dwarf_handling: DwarfHandling::PassThrough, .. }`,
  understanding that the addresses inside those sections do not match
  the merged code section.

## [0.6.0] — Unreleased

### Added

- **P3 async lowering pass — full data plane** (#120 / #129).
  Canonical built-ins `(canon stream.{new,read,write,cancel-read,
  cancel-write,drop-readable,drop-writable})` and the same seven verbs
  for `future` are now rewritten into core-module imports against the
  `pulseengine:async` ABI documented in `meld_core::p3_async`. The
  rewrite reuses every existing function-index reference so already-
  encoded `call N` instructions pick up the new defined-function
  positions. End-to-end tests for `stream<u8>` and `future<i32>`
  symmetric cases pass; the 73-test suite stays green when no P3
  async features are present (the pass is a no-op).
- **Closed `AbiError` enum + typed result decoders for `pulseengine:async`**
  (#121 / #127). Stable numeric error codes (`Closed=-1`,
  `InvalidHandle=-2`, `Oom=-3`, `Cancelled=-4`, `Pending=-5`,
  `Runtime=-6`) plus `StreamWriteResult` / `StreamReadResult` /
  `FutureReadResult` decoders. Per-variant rustdoc on every
  `HostIntrinsic::Stream*` / `Future*` documents partial-write
  semantics (producer is retry authority — runtime does NOT queue),
  EOF vs Pending distinguishability, and the `[waitable-set-wait]`
  interaction. ADR-2 documents the conventions.
- **Async-export callback trampoline alignment** (#122 / #128). Stable
  numeric event-type codes (`event::NONE`, `SUBTASK`, `STREAM_READ`,
  `STREAM_WRITE`, `FUTURE_READ`, `FUTURE_WRITE`, `CANCELLED`) and
  callback-return-code constants (`callback::EXIT`, `YIELD`, `WAIT`,
  `POLL` + `CODE_MASK` / `PAYLOAD_SHIFT`) exposed in
  `meld_core::p3_async`. ADR-1 addendum pins the canonical trampoline
  shape (`generate_async_callback_adapter` emits one shape regardless
  of which P3 built-ins the guest happens to use). Tests
  `async_callback_trampoline_shape_canonical`,
  `async_callback_event_codes_pinned`,
  `async_callback_return_codes_pinned` pin the contract.

### Fixed

- **`callback::POLL` dispatched as YIELD (LS-A-9 / pre-release Mythos
  finding).** The trampoline's
  `if code == WAIT { dispatch [waitable-set-poll] } else { send EVENT_NONE }`
  silently treated POLL (3) as YIELD (1), dropping any event the host
  had ready. Discovered by the v0.6 pre-release Mythos pass on
  `adapter/fact.rs`. Fix: branch on `code == WAIT || code == POLL`.
  Approved as **LS-A-9**.

### Safety / STPA

- New approved loss scenario: **LS-A-9** (UCA-F-3): async callback
  POLL fall-through; fixed in `adapter/fact.rs`.
- New ADR: **ADR-2** (`safety/adr/ADR-2-p3-async-error-conventions.md`)
  — `pulseengine:async` error / backpressure conventions.
- Updated ADR-1 — P3 async lowering pass marked shipped; trampoline
  addendum from #122 included; ADR-2 cross-reference added.

### Internal

- `meld-core/src/p3_async.rs` — +1019 LOC: lowering pass
  (`lower_p3_async_intrinsics`, `LoweringPlan`), `AbiError` enum,
  result decoders, event/callback constant tables, partial-write +
  EOF + waitable-set-wait rustdoc.
- `meld-core/src/adapter/fact.rs` — async-callback trampoline now
  references named `event::*` / `callback::*` constants (no more
  magic numbers); POLL dispatch fix.
- `meld-core/tests/p3_async_lowering.rs` — +399 LOC: lowering
  end-to-end tests for stream/future, callback shape pins.
- `meld-core/tests/p3_async_abi.rs` (new) — 22 encoding-pin tests for
  the `AbiError` numeric values and result decoders.
- `safety/adr/ADR-2-p3-async-error-conventions.md` (new).

### Pre-release Mythos pass

Tier-5 + tier-4 files changed since v0.5.0: `adapter/fact.rs` only
(+62 LOC, async-callback constant references). Scanned per
`scripts/mythos/discover.md`; **1 confirmed finding** (LS-A-9 above).
Fix shipped in this release; the discovery → fix → approved-LS pattern
parallels v0.3.0 and v0.4.0's Mythos cycle.

## [0.5.0] — Unreleased

### Added

- **P3 async lowering — foundation layer (#94 / #124, partial).** New
  `meld-core::p3_async` module documents the `pulseengine:async`
  host-intrinsic ABI (14 verbs covering `stream<T>` and `future<T>`), with
  `HostIntrinsic` enum and per-canonical-built-in mapping. New
  `Fuser::p3_async_summary()` exposes per-component P3 async usage. ADR-1
  (`safety/adr/ADR-1-p3-async-lowering.md`) records the design and the
  scope boundary. The actual rewrite pass remains deferred to follow-ups
  #120 (lowering pass), #121 (error/backpressure), #122 (async-export
  callback alignment); the v0.5.0 ABI is the stable contract those land
  against.
- **Criterion benchmarks for the fusion pipeline (#103 / #123).**
  `meld-core/benches/fusion_benchmarks.rs` ships four groups (parser,
  merger, resolver, end-to-end) running against the wit-bindgen test
  fixtures. CI `Bench compile-only` job verifies they compile on every
  PR. `safety/requirements/benchmarks.yaml` adds `TEST-BENCH-*` rivet
  artifacts. README badge + run instructions included.

### Fixed

- **Parser slice OOB on truncated component-section input (#118 / #125).**
  `meld-core/src/parser.rs` previously did
  `&full_bytes[unchecked_range.start..unchecked_range.end]` on
  `Payload::ModuleSection.unchecked_range` (and three sibling section
  payloads) — a libFuzzer-discovered crash on truncated component-model
  input. Fix: new `checked_section_slice` helper validates
  `range.start <= range.end <= full.len()` and returns
  `Error::ParseError("<section> range out of bounds (start=…, end=…,
  input_len=…)")` on mismatch. Applied at all four sites. Regression test
  + libFuzzer corpus seed shipped. cargo-fuzz `fuzz_parse_component`
  smoke now passes.

### Safety / STPA

- New approved loss scenario:
  - **LS-P-5** (UCA-P-3): truncated component-section input panic; fixed
    via `checked_section_slice` (PR #125).

### Internal

- `meld-core/src/lib.rs` — added `Fuser::p3_async_summary()`,
  `Fuser::components()`, and `Fuser::wiring_hints()` accessors (the
  latter two for benchmark / external-tool drive-the-pipeline parity).
- `meld-core/src/p3_async.rs` (new, ~470 LOC) — host-intrinsic ABI +
  detection.
- `meld-core/tests/p3_async_lowering.rs` (new) — 5 integration tests
  including a hand-built `stream<u8>` component.
- `meld-core/benches/fusion_benchmarks.rs` (new) — criterion harness.
- `.github/workflows/bench.yml` — bench compile-only PR smoke.
- `safety/adr/ADR-1-p3-async-lowering.md` — P3 async design ADR.
- `safety/requirements/benchmarks.yaml` — TEST-BENCH-* artifacts.

### Pre-release Mythos pass

Tier-5 + tier-4 files changed since v0.4.0: `meld-core/src/parser.rs`
only. Scanned per `scripts/mythos/discover.md`; **no confirmed findings**.
The v0.5 LS-P-5 fix is itself the result of v0.4's cargo-fuzz finding,
so additional discovery on that surface largely re-confirms the fix.

One unverified hypothesis flagged for the v0.5.1 / v0.6 follow-up Mythos
pass: there are three additional `reader.range()` / `range` storage
sites in `parse_core_module` (`parser.rs:1268`, `:1272`, `:1276`) whose
downstream consumers raw-index `&module.bytes[start..end]`. They share
LS-P-5's bug class but the outer module slice is already bounds-checked
at `parser.rs:820`, narrowing the surface. The 2026-05-20 verification
routine includes a deeper Mythos sweep that will revisit this.

## [0.4.0] — Unreleased

### Added

- **Kani + proptest harnesses for parser/merger/resolver (#102 / #116).**
  Three Kani harnesses (parser no-panic on bounded inputs, model topological
  sort, model resolver loop) plus a proptest suite for fusion round-trips.
  Kani is documented but not gated in CI yet; proptest runs as part of
  `cargo test --release`.
- **cargo-fuzz scaffolding (#104 / #114).** Four targets exercising the
  parser, merger, resolver, and end-to-end fusion. Seed corpus committed
  under `fuzz/corpus/`. CI smoke runs each target for 60 s on every PR
  (informational; nightly Rust required). The first run already surfaced
  a real parser panic — tracked as #118.

### Fixed

- **`compare_version` handles pre-release suffixes (#98 / #113).** The
  previous `filter_map(parse::<u32>)` silently dropped non-numeric segments,
  so `"0.2.99-rc1"` sorted *less* than `"0.2.0"`. Replaced with an inline
  subset of semver 2.0.0 precedence rules. Build metadata is stripped per
  spec. ~70 LOC, no new dependencies.
- **Resource-import fallback keyed by name, sentinel eliminated (#99 /
  #115).** `build_resource_type_to_import` previously collapsed all
  `[resource-rep]` / `[resource-new]` imports onto a single `(0u32, prefix)`
  sentinel slot when a component imported resources without canonical
  entries. Replaced with `ResourceImportMap { by_type_id, by_name }` —
  per-resource keying so multi-resource components don't silently overwrite
  one another's imports.
- **Mythos v0.4 follow-up — items 4, 5, 6 (#112 / #117).** Three confirmed
  determinism / routing fixes:
  - **Item 4 (LS-CP-3 / SR-19):** `graph.adapter_sites` is now sorted via
    `sort_adapter_sites_for_determinism` after both cross- and
    intra-component adapter passes. HashMap iteration was previously the
    only order, propagating into adapter-offset → merged-function-index and
    `merger.rs:1500` first-match.
  - **Item 5 (LS-R-10 / UCA-R-3):** `identify_intra_component_adapter_sites`
    now preserves `from_import_module` when promoting a `ModuleResolution`
    to an `AdapterSite`; the previous code copied `import_name` and the
    merger's disjunctive match accepted the wrong import for two same-name
    functions from different modules.
  - **Item 6 (LS-CP-3, second class):** three `caller_lower_map.iter().next()`
    encoding fallbacks now use `iter().min_by_key(|(k, _)| **k)` so the
    chosen `string_encoding` is stable across builds.
  - Items 1–3 (HT_CAPACITY enforcement, u32 truncation, silent
    `memory.maximum` raise) closed as still-uncertain — each requires
    fixtures meld doesn't currently accept; tracked for future passes.

### Safety / STPA

- New approved loss scenarios documenting the v0.4 fixes:
  - **LS-R-10** (UCA-R-3): intra-adapter-site promotion preserves
    `from_import_module`.
  - **LS-CP-3** (SR-19): adapter_sites sorting + caller-encoding fallback
    determinism.

### Internal

- `meld-core/src/merger.rs` — semver-correct `compare_version` + new
  `compare_prerelease` helper; 8 new unit tests.
- `meld-core/src/resolver.rs` — `ResourceImportMap` struct;
  `sort_adapter_sites_for_determinism`; `identify_intra_component_adapter_sites`
  promotion fix; three `iter().next()` → `iter().min_by_key()` sites.
- `meld-core/tests/kani_*.rs` and `meld-core/tests/proptest_fusion.rs` —
  bounded V&V harnesses.
- `fuzz/` — cargo-fuzz workspace with 4 targets and seed corpora.

### Pre-release Mythos pass

Tier-5 + tier-4 files changed since v0.3.0: `merger.rs`, `resolver.rs`.
Both scanned per `scripts/mythos/discover.md`; **no confirmed findings**.
The v0.4 fixes (LS-R-10, LS-CP-3) are themselves the result of the v0.3.0
deferred follow-ups.

## [0.3.0] — Unreleased

### Added

- **Per-component handle tables for resource definers (#108, #109).** Each
  component that defines a resource now gets its own handle table, so
  cross-component handle hand-offs go through bridging trampolines that
  translate `(caller_handle → caller.ht_rep → rep → callee.ht_new →
  callee_handle)`. This unblocks fixtures where the same canonical resource
  type is referenced through multiple interfaces (e.g. `import test` and
  `export test` on the same iface, or `use test.{T}` aliases).
- **Trio runtime fixtures pass.** `resource_floats`, `resource_with_lists`,
  and `resource-import-and-export` are now `runtime_test!` fixtures (closes
  #75). The 73-test wit-bindgen suite remains green.
- **`--opaque-rep` CLI flag** (in #108) for resources whose representation
  should be treated as a `u32` rather than a boxed pointer, skipping the
  per-resource handle-table layer entirely.

### Fixed

- **Borrow lower for method-like exports (#109).** `[method]/[static]/
  [constructor]` exports on a locally-defined resource expect the **rep**
  as `arg0` (wit-bindgen's `_export_*_cabi` calls `ThingBorrow::lift(arg0)`
  which derefs as `*mut _ThingRep<T>`). The previous bridge appended a
  `callee.ht_new(rep)` step that minted a fresh slot whose address was
  passed as the rep — the deref read 4 bytes at the slot (the just-stored
  rep) and `Option`'s discriminant byte was the low byte of that rep
  (0 for typical aligned box pointers) → `Option::unwrap on None`. Now
  emits only `caller.ht_rep` for method-like calls.
- **`ht_drop` dtor recursion in re-exporters (#109).** Phase 1's
  per-component HTs for definers store *foreign* reps placed by own
  bridges. The dtor (`<iface>#[dtor]<rn>`) blindly cast every stored value
  as `*mut _ThingRep<LocalT>`, so for foreign reps `Box::from_raw` would
  misinterpret memory and trigger re-entrant drops via the wit-bindgen
  `Resource::drop` impl, producing unbounded recursion. The dtor is now
  suppressed for re-exporter components.
- **Determinism in the wrapper alias-fallback (#109).**
  `reexporter_components` and `reexporter_resources` are now sorted before
  storage on the dependency graph. Previously they were collected from
  `HashSet` (non-deterministic iteration), so HT-allocation order varied
  build-to-build and the wrapper alias-fallback would sometimes wire
  `[resource-drop]` for the runner to leaf's `ht_drop` and sometimes
  intermediate's — the "passes manually, fails in cargo test" flakiness.
- **Canonical-ABI size overflow on nested fixed-length-list (LS-P-4 / #109).**
  `canonical_abi_size_unpadded`, `canonical_abi_element_size`,
  `flat_count`, and `flat_byte_size` did `element_size * len` on raw
  `u32` with no overflow check. Nested `fixed-length-list` types whose
  per-level lengths each pass wasmparser validation but whose product
  exceeds `u32::MAX` would either panic in debug builds (DoS in
  `meld fuse`) or silently wrap to `0` in release — the wrapped tiny
  size propagated to adapter realloc/copy, causing OOB writes in the
  receiver. Saturating arithmetic everywhere (`saturating_mul`,
  `saturating_add`, hardened `align_up`) keeps the size at `u32::MAX`
  instead of wrapping; downstream allocation then fails safely.
- **Inner-list rep_func selection (LS-A-8 / #109).** For
  `list<record { x: borrow<A>, ... }>`, the adapter's inner-resource
  fixup loops in `compute_adapter_options` and the params-ptr emission
  selected the `[resource-rep]` import via
  `resource_rep_imports.values().next()` (HashMap iteration order),
  routing handle A through resource B's rep_func when the callee
  imported more than one resource — silent rep-vs-handle confusion at
  the cross-component boundary. `resolver::InnerResource` now carries a
  pre-resolved `rep_import` filled at site-requirements time via the
  callee's resource_type_to_import map; `fact.rs` looks up rep_func per
  type rather than via the iteration-order arbitrary first match.

### Internal

- `meld-core/src/adapter/fact.rs` — borrow-rep discriminator in both the
  2-component (callee_defines=true) and 3-component branches; per-type
  `rep_func` selection for inner-list resources.
- `meld-core/src/merger.rs` — `ht_drop` dtor invocation gated on
  `!graph.reexporter_components.contains(&comp_idx)`.
- `meld-core/src/parser.rs` — saturating arithmetic across canonical-ABI
  size math; regression tests for fixed-length-list overflow boundary.
- `meld-core/src/resolver.rs` — `sort_unstable()` on `reexporter_components`
  and `reexporter_resources` before storing on `DependencyGraph`;
  `InnerResource` carries pre-resolved `(import_module, import_field)`
  for inner-list `borrow<T>` fixups.

### Safety / STPA

- New approved loss scenarios: **LS-P-4** (canonical-ABI size overflow,
  UCA-P-3) and **LS-A-8** (inner-list rep_func selection, UCA-A-7).
  Both fixed in this release; documented in
  `safety/stpa/loss-scenarios.yaml`.

## [0.2.0]

Initial tagged release.
