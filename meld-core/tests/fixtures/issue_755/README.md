# issue_755 — per-component shadow stacks under shared-memory rebasing

`composed-door-first.wasm` and `composed-temp-first.wasm` are the two wac
compositions from the #755 report, copied unchanged from
https://github.com/cpetig/wasm-embedded/tree/62f7ea6/docs/upstream/meld-stack-pointer
(reporter: cpetig). They hold the same four components (temp, door, alert,
hub; Rust + wit-bindgen 0.63, `--emit-relocs --stack-first
--export=__heap_base`; temp's shadow stack is 12 KiB) and differ only in
instantiation order.

World: `export wasm-embedded:monitors/monitors@0.1.0` with
`configure(s32, s32, s32) -> u32`, `temp(s32, u32) -> u32`,
`door(bool, u32) -> u32` and `tick(u32) -> u32`, all scalar.

Under `--memory shared --pack-rebase` without `--share-stack`, meld v0.76.0
kept each `__stack_pointer` at its unrebased value, so in door-first temp's
12 KiB stack (0..12288) covered door's data and all of alert's.
