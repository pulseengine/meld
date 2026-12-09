# issue_729 — a gust component against gust:hal 0.1.1

`gust_hal_011.wasm` is the world gale decided for gust:hal 0.1.1 (meld#729):
imports `gust:hal/clock@0.1.1` {now-ticks, ticks-per-second},
`gust:hal/log@0.1.1` {write-bytes: list<u8> -> u32} and
`gust:os/taskdisp@0.1.0` {poll-task}; exports `run: func() -> u32`, which
writes "hello from gust" (15 bytes) through `write-bytes`.

Built from `gust.c` and `wit/`:

```
clang --target=wasm32 -O1 -nostdlib -Wl,--no-entry -Wl,--emit-relocs \
  -Wl,--stack-first -Wl,--export=__heap_base -Wl,--export=__data_end \
  -Wl,--export-memory -Wl,-z,stack-size=4096 -Wl,--allow-undefined \
  -o core.wasm gust.c                                  # Apple clang 21
wasm-tools component embed wit -w app core.wasm -o embedded.wasm   # 1.263.0
wasm-tools component new embedded.wasm -o gust_hal_011.wasm
```

`write-bytes` takes a list, so wit-component routes it through its shim: a
trampoline that `call_indirect`s a table slot filled with the import.
