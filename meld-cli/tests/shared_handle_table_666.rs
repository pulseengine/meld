//! #666: the CLI side of `--shared-handle-table`, checked on the real binary:
//! the refusal without it, the warning, and the import map's
//! `shared_handle_table` list.

use std::path::Path;
use std::process::{Command, Output};

/// Fuse the fixture; return the output and the import map, if one was written.
fn fuse(fixture: &str, flag: bool) -> (Output, Option<serde_json::Value>) {
    let input = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../meld-core/tests/fixtures/issue_666")
        .join(fixture);
    let name = format!("meld-666-{}-{flag}-{fixture}", std::process::id());
    let file = |ext: &str| std::env::temp_dir().join(format!("{name}.{ext}"));
    let (wasm, out, map) = (file("in.wasm"), file("out.wasm"), file("json"));
    let bytes = wat::parse_file(&input).expect("tracked fixture");
    std::fs::write(&wasm, bytes).expect("write the input");
    let mut meld = Command::new(env!("CARGO_BIN_EXE_meld"));
    meld.arg("fuse").arg(&wasm).arg("-o").arg(&out);
    meld.args(["--memory", "multi", "--no-attestation", "--emit-import-map"]);
    meld.arg(&map);
    if flag {
        meld.arg("--shared-handle-table");
    }
    let output = meld.output().expect("meld binary runs");
    let json = std::fs::read(&map)
        .ok()
        .map(|b| serde_json::from_slice(&b).expect("the import map is JSON"));
    for f in [&wasm, &out, &map] {
        let _ = std::fs::remove_file(f);
    }
    (output, json)
}

#[test]
fn a_crossing_stream_is_refused_or_warned_about_and_listed() {
    let (output, map) = fuse("used_stream.wat", false);
    assert!(!output.status.success());
    assert!(map.is_none(), "a refused fusion writes no map");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("see --shared-handle-table"), "{stderr}");

    let (output, map) = fuse("used_stream.wat", true);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(
        stderr.contains("warning: --shared-handle-table: component 0 and component 1"),
        "{stderr}"
    );
    assert_eq!(
        map.expect("import map")["shared_handle_table"],
        serde_json::json!([{
            "caller": 0,
            "callee": 1,
            "import": { "module": "test:x/api", "name": "get" },
            "export": "test:x/api#get",
            "param": null,
            "type": "stream<Primitive(U32)>",
            "async_edge": null,
        }])
    );
}

/// The list is there exactly when the flag is, even with nothing to list.
#[test]
fn the_list_is_present_exactly_with_the_flag() {
    let (_, map) = fuse("used_scalar.wat", true);
    assert_eq!(
        map.expect("import map")["shared_handle_table"],
        serde_json::json!([])
    );
    let (_, map) = fuse("used_scalar.wat", false);
    assert!(
        map.expect("import map")
            .get("shared_handle_table")
            .is_none()
    );
}
