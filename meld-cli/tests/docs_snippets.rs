//! Docs snippets (#743, docs-contribution): every `docs/snippets/<id>.cmd`
//! runs here against the `meld` binary of this commit, in an empty directory
//! holding the `domains_427` fixtures, and its standard output must equal
//! `<id>.out` after the two declared normalisations (`<VERSION>`, `<TIME>`).
//! Every page under `docs/` that shows a snippet must show it verbatim.
//! This is what makes a snippet's evidence `tested`.

use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "../examples/docs_inventory/inventory.rs"]
mod inventory;
use inventory::Part;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The snippet ids, from the `.cmd` files.
fn snippet_ids() -> Vec<String> {
    let mut ids: Vec<String> = std::fs::read_dir(repo().join("docs/snippets"))
        .expect("docs/snippets exists")
        .filter_map(|e| {
            let p = e.ok()?.path();
            (p.extension()? == "cmd").then(|| p.file_stem()?.to_str().map(str::to_string))?
        })
        .collect();
    ids.sort();
    ids
}

/// A fresh directory with the snippet inputs.
fn workdir(id: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("meld-snippet-{}-{id}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let fixtures = repo().join("tests/wit_bindgen/fixtures/domains_427");
    for f in ["consumer.comp.wasm", "provider.comp.wasm"] {
        std::fs::copy(fixtures.join(f), dir.join(f)).expect("fixture is tracked");
    }
    dir
}

/// Runs one snippet line; returns its standard output (empty when sent to
/// /dev/null). Panics on a non-zero exit or a line outside the grammar.
fn run_line(line: &str, dir: &Path) -> String {
    let (line, quiet) = match line.strip_suffix("> /dev/null") {
        Some(rest) => (rest.trim_end(), true),
        None => (line, false),
    };
    let mut words = line.split_whitespace().peekable();
    let mut env: Vec<(&str, &str)> = Vec::new();
    while let Some(w) = words.peek() {
        match w.split_once('=') {
            Some((k, v)) if k.chars().all(|c| c.is_ascii_uppercase() || c == '_') => {
                env.push((k, v));
                words.next();
            }
            _ => break,
        }
    }
    let program = words.next().expect("a command");
    let args: Vec<&str> = words.collect();
    let output = match program {
        "meld" => Command::new(env!("CARGO_BIN_EXE_meld"))
            .args(&args)
            .envs(env.iter().copied())
            .current_dir(dir)
            .output()
            .expect("meld runs"),
        "cmp" => {
            let [a, b] = args.as_slice() else {
                panic!("cmp takes two files: {line}");
            };
            let (a, b) = (
                std::fs::read(dir.join(a)).unwrap(),
                std::fs::read(dir.join(b)).unwrap(),
            );
            assert!(a == b, "cmp: {line}: the files differ");
            return String::new();
        }
        other => panic!("snippet command `{other}` is outside the snippet grammar"),
    };
    assert!(
        output.status.success(),
        "`{line}` exited {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    if quiet {
        String::new()
    } else {
        String::from_utf8(output.stdout).expect("utf-8 output")
    }
}

/// The two declared normalisations.
fn normalise(out: &str) -> String {
    out.lines()
        .map(|l| {
            if let Some(rest) = l.strip_prefix("Meld v") {
                let tail = rest.split_once(' ').map(|(_, t)| t).unwrap_or("");
                format!("Meld v<VERSION> {tail}")
            } else if let Some((head, _)) = l.split_once("Time: ") {
                format!("{head}Time: <TIME>")
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn every_snippet_runs_and_matches_its_expected_output() {
    let ids = snippet_ids();
    assert!(ids.len() >= 2, "expected the fuse snippets, found {ids:?}");
    for id in &ids {
        let dir = workdir(id);
        let script =
            std::fs::read_to_string(repo().join(format!("docs/snippets/{id}.cmd"))).unwrap();
        let expected =
            std::fs::read_to_string(repo().join(format!("docs/snippets/{id}.out"))).unwrap();
        let got: String = script
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| run_line(l, &dir))
            .collect();
        assert_eq!(
            normalise(&got).trim_end(),
            expected.trim_end(),
            "snippet `{id}`: output differs from docs/snippets/{id}.out"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[test]
fn a_changed_output_fails_the_comparison() {
    // Negative control: one changed byte in the expected size must not
    // survive normalisation.
    let expected =
        std::fs::read_to_string(repo().join("docs/snippets/fuse-pack-rebase.out")).unwrap();
    let tampered = expected.replace("(4885 bytes)", "(4886 bytes)");
    assert_ne!(normalise(&tampered), normalise(&expected));
}

/// Every snippet marker on every page quotes its snippet exactly: the
/// command block is the `.cmd` text, the output block the `.out` text, and
/// each quoted snippet shows both parts (the site's exercise needs the
/// expected output).
#[test]
fn pages_quote_snippets_exactly() {
    let docs = repo().join("docs");
    let pages = inventory::pages(&docs).expect("pages parse");
    let known: Vec<String> = snippet_ids();
    let mut quoted = std::collections::BTreeSet::new();
    for page in &pages {
        for q in &page.quotes {
            assert!(
                known.contains(&q.id),
                "{}: marker names unknown snippet `{}`",
                page.path,
                q.id
            );
            let (ext, lang) = match q.part {
                Part::Command => ("cmd", "sh"),
                Part::Output => ("out", "text"),
            };
            assert_eq!(
                q.lang, lang,
                "{}: `{}` {ext} block language",
                page.path, q.id
            );
            let file =
                std::fs::read_to_string(docs.join(format!("snippets/{}.{ext}", q.id))).unwrap();
            assert_eq!(
                q.body.trim_end(),
                file.trim_end(),
                "{}: the {ext} block of `{}` differs from docs/snippets/{}.{ext}",
                page.path,
                q.id,
                q.id
            );
            quoted.insert((q.id.clone(), q.part == Part::Command));
        }
        for id in page.quotes.iter().map(|q| &q.id) {
            for part in [true, false] {
                assert!(
                    page.quotes
                        .iter()
                        .any(|q| &q.id == id && (q.part == Part::Command) == part),
                    "{}: snippet `{id}` lacks its {} block",
                    page.path,
                    if part { "command" } else { "output" }
                );
            }
        }
    }
    for id in &known {
        assert!(
            quoted.contains(&(id.clone(), true)),
            "snippet `{id}` is quoted by no page under docs/{{tutorials,how-to,reference,explanation}}"
        );
    }
}

#[test]
fn the_inventory_lists_each_page_its_anchors_and_snippets() {
    let doc = inventory::inventory(&repo().join("docs"), "0.0.0-test").expect("inventory builds");
    assert_eq!(doc["schema"], "docs-inventory.v1");
    assert_eq!(doc["repo"], "meld");
    let pages = doc["pages"].as_array().unwrap();
    let page = pages
        .iter()
        .find(|p| p["id"] == "how-to/fuse-compact-reproducible")
        .expect("the fuse how-to is listed");
    assert_eq!(page["diataxis"], "how-to");
    assert_eq!(page["path"], "docs/how-to/fuse-compact-reproducible.md");
    assert_eq!(
        page["anchors"],
        serde_json::json!([
            "pack-the-data-of-each-component",
            "check-that-the-output-is-reproducible"
        ])
    );
    assert_eq!(
        page["snippets"],
        serde_json::json!([
            {"id": "fuse-pack-rebase", "evidence": "tested"},
            {"id": "fuse-reproducible", "evidence": "tested"}
        ])
    );
    let bytes = std::fs::read(repo().join("docs/how-to/fuse-compact-reproducible.md")).unwrap();
    use sha2::Digest;
    let want: String = sha2::Sha256::digest(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(page["sha256"], want);
}

#[test]
fn a_marker_without_its_block_or_a_changed_quote_is_refused() {
    // Negative controls for the marker parser and the quote comparison.
    assert!(inventory::quotes("<!-- snippet:x command -->\ntext\n").is_err());
    assert!(inventory::quotes("<!-- snippet:x input -->\n```sh\na\n```\n").is_err());
    assert!(inventory::quotes("<!-- snippet:x command -->\n```sh\na\n").is_err());
    let page =
        std::fs::read_to_string(repo().join("docs/how-to/fuse-compact-reproducible.md")).unwrap();
    let tampered = page.replace("(4885 bytes)", "(4886 bytes)");
    let q = inventory::quotes(&tampered).unwrap();
    let out = q
        .iter()
        .find(|q| q.id == "fuse-pack-rebase" && q.part == Part::Output)
        .unwrap();
    let file = std::fs::read_to_string(repo().join("docs/snippets/fuse-pack-rebase.out")).unwrap();
    assert_ne!(out.body.trim_end(), file.trim_end());
}
