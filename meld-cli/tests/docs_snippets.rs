//! Docs snippets (#743, docs-contribution): every `docs/snippets/<id>.cmd`
//! runs here against the `meld` binary of this commit, in an empty directory
//! holding the `domains_427` fixtures, and its standard output must equal
//! `<id>.out` after the two declared normalisations (`<VERSION>`, `<TIME>`).
//! Every page under `docs/` that shows a snippet must show it verbatim.
//! This is what makes a snippet's evidence `tested`.

use std::path::{Path, PathBuf};
use std::process::Command;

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
fn pages_show_snippets_verbatim() {
    let page = std::fs::read_to_string(repo().join("docs/how-to/fuse-compact-reproducible.md"))
        .expect("the fuse how-to page");
    for id in ["fuse-pack-rebase", "fuse-reproducible"] {
        let script =
            std::fs::read_to_string(repo().join(format!("docs/snippets/{id}.cmd"))).unwrap();
        let block = format!("```sh\n{}```", script);
        assert!(
            page.contains(&block),
            "docs/how-to/fuse-compact-reproducible.md must show snippet `{id}` verbatim"
        );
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
