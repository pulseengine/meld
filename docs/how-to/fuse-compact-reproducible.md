# Fuse components into a compact, reproducible module

For a reader who already builds components and wants one core module that
fits a small memory and rebuilds to the same bytes every time.

## Pack the data of each component

`--memory shared` puts all components in one linear memory. `--pack-rebase`
places each component's data right after the previous component's last data
segment, instead of at fixed 64 KiB steps.

<!-- snippet:fuse-pack-rebase command -->
```sh
SOURCE_DATE_EPOCH=0 meld fuse consumer.comp.wasm provider.comp.wasm --memory shared --pack-rebase --reproducible -o fused.wasm
```
<!-- snippet:fuse-pack-rebase output -->
```text
Meld v<VERSION> - Static Component Fusion
Using shared memory
Compact used-extent rebasing (--pack-rebase): sound only for components that address nothing above their last data segment

Inputs:
  consumer.comp.wasm (3433 bytes)
  provider.comp.wasm (5404 bytes)

Fusing 2 components...

Validating output (on by default; --no-validate to skip)...
  Validation passed

Output: fused.wasm (4885 bytes)
  Size reduction: 44.7%
  Time: <TIME>

Fusion complete!
```

meld prints the inputs, validates the output, and reports its size.
`<VERSION>` stands for the meld version and `<TIME>` for the measured
duration; every other byte, sizes included, is what this release prints.
`--pack-rebase` is sound only for components that address nothing above
their last data segment, and meld prints that condition on every run.

## Check that the output is reproducible

`--reproducible` derives the attestation id from the output and takes the
timestamp from `SOURCE_DATE_EPOCH`, so the same inputs give the same bytes.
Fuse twice and compare:

<!-- snippet:fuse-reproducible command -->
```sh
SOURCE_DATE_EPOCH=0 meld fuse consumer.comp.wasm provider.comp.wasm --memory shared --pack-rebase --reproducible -o a.wasm > /dev/null
SOURCE_DATE_EPOCH=0 meld fuse consumer.comp.wasm provider.comp.wasm --memory shared --pack-rebase --reproducible -o b.wasm > /dev/null
cmp a.wasm b.wasm
```
<!-- snippet:fuse-reproducible output -->
```text
```

`cmp` prints nothing and exits 0: the two files are identical.

Both commands are the snippets `fuse-pack-rebase` and `fuse-reproducible` in
`docs/snippets/`, run on every CI build against the fixtures in
`tests/wit_bindgen/fixtures/domains_427/`.
