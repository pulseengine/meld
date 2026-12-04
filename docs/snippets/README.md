# Snippets

Each snippet is a command (`<id>.cmd`) and its expected standard output
(`<id>.out`), checked by `meld-cli/tests/docs_snippets.rs` on every CI run
against the `meld` binary built from the same commit. Pages under `docs/`
show snippets verbatim, and the same test fails when a page's copy differs.

The inputs are the tracked fixtures in
`tests/wit_bindgen/fixtures/domains_427/`, copied into an empty directory
before the snippet runs.

A snippet line is `[NAME=value ...] meld <args> [> /dev/null]` or
`cmp <a> <b>`. The files are `.cmd`, not `.sh`: that grammar parses them, and
no shell runs them. The expected output declares two normalisations: `<VERSION>`
stands for the meld version and `<TIME>` for the measured duration. Every
other byte, including sizes, must match.
