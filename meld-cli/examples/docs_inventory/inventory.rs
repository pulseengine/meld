//! Builds `docs-inventory.json` (schema `docs-inventory.v1`, the
//! docs-contribution split) from the pages under `docs/{tutorials,how-to,
//! reference,explanation}/` and the tested snippets in `docs/snippets/`.
//!
//! A page quotes a snippet as
//!
//! ```text
//! <!-- snippet:<id> command -->
//! ```sh
//! <the .cmd text>
//! ```
//! <!-- snippet:<id> output -->
//! ```text
//! <the .out text>
//! ```
//! ```
//!
//! Each marker sits on its own line directly before its fenced block. Page
//! ids are the path below `docs/` without `.md`; anchors are the slugs of the
//! page's `## ` headings. Shared by the `docs_inventory` example (the release
//! asset) and `tests/docs_snippets.rs` (the check).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

/// The Diátaxis directories, each one page type.
pub const KINDS: [(&str, &str); 4] = [
    ("tutorials", "tutorial"),
    ("how-to", "how-to"),
    ("reference", "reference"),
    ("explanation", "explanation"),
];

/// One `<!-- snippet:<id> command|output -->` marker and the fenced block
/// after it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Quote {
    pub id: String,
    pub part: Part,
    /// The block's language tag (`sh` or `text`).
    pub lang: String,
    /// The block's body, with its trailing newline.
    pub body: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Part {
    Command,
    Output,
}

#[derive(Debug)]
pub struct Page {
    pub id: String,
    pub title: String,
    pub diataxis: &'static str,
    pub path: String,
    pub anchors: Vec<String>,
    pub sha256: String,
    pub quotes: Vec<Quote>,
}

/// GitHub-style heading slug: lowercase, drop everything but letters,
/// digits, spaces, hyphens and underscores, spaces become hyphens.
pub fn slug(heading: &str) -> String {
    heading
        .trim()
        .to_lowercase()
        .chars()
        .filter(|c| c.is_alphanumeric() || *c == ' ' || *c == '-' || *c == '_')
        .map(|c| if c == ' ' { '-' } else { c })
        .collect()
}

/// Parses the snippet markers of one page. A marker that is not directly
/// followed by a fenced block, or that names an unknown part, is an error.
pub fn quotes(text: &str) -> Result<Vec<Quote>, String> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i].trim();
        if let Some(inner) = line
            .strip_prefix("<!-- snippet:")
            .and_then(|r| r.strip_suffix("-->"))
        {
            let mut words = inner.split_whitespace();
            let (Some(id), Some(part), None) = (words.next(), words.next(), words.next()) else {
                return Err(format!("line {}: malformed snippet marker `{line}`", i + 1));
            };
            let part = match part {
                "command" => Part::Command,
                "output" => Part::Output,
                other => return Err(format!("line {}: unknown snippet part `{other}`", i + 1)),
            };
            let fence = lines.get(i + 1).map(|l| l.trim_end()).unwrap_or("");
            let Some(lang) = fence.strip_prefix("```") else {
                return Err(format!(
                    "line {}: snippet marker `{id}` is not directly followed by a fenced block",
                    i + 1
                ));
            };
            let mut body = String::new();
            let mut j = i + 2;
            while j < lines.len() && lines[j].trim_end() != "```" {
                body.push_str(lines[j]);
                body.push('\n');
                j += 1;
            }
            if j == lines.len() {
                return Err(format!("line {}: unterminated block for `{id}`", i + 2));
            }
            out.push(Quote {
                id: id.to_string(),
                part,
                lang: lang.to_string(),
                body,
            });
            i = j + 1;
            continue;
        }
        i += 1;
    }
    Ok(out)
}

/// Every page under the Diátaxis directories of `docs`, sorted by id.
pub fn pages(docs: &Path) -> Result<Vec<Page>, String> {
    let mut out = Vec::new();
    for (dir, kind) in KINDS {
        let root = docs.join(dir);
        if !root.is_dir() {
            continue;
        }
        let mut files = Vec::new();
        collect_md(&root, &mut files);
        for file in files {
            let rel = file
                .strip_prefix(docs)
                .map_err(|e| e.to_string())?
                .to_string_lossy()
                .replace('\\', "/");
            let id = rel.trim_end_matches(".md").to_string();
            let bytes = std::fs::read(&file).map_err(|e| format!("{rel}: {e}"))?;
            let text = String::from_utf8(bytes.clone()).map_err(|e| format!("{rel}: {e}"))?;
            let title = text
                .lines()
                .find_map(|l| l.strip_prefix("# "))
                .ok_or_else(|| format!("{rel}: no `# ` title"))?
                .trim()
                .to_string();
            let anchors = text
                .lines()
                .filter_map(|l| l.strip_prefix("## "))
                .map(slug)
                .collect();
            let quotes = quotes(&text).map_err(|e| format!("{rel}: {e}"))?;
            out.push(Page {
                id,
                title,
                diataxis: kind,
                path: format!("docs/{rel}"),
                anchors,
                sha256: hex(&Sha256::digest(&bytes)),
                quotes,
            });
        }
    }
    out.sort_by(|a, b| a.id.cmp(&b.id));
    Ok(out)
}

fn collect_md(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            collect_md(&p, out);
        } else if p.extension().is_some_and(|x| x == "md") {
            out.push(p);
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The inventory document. Every snippet a page quotes is `tested`: the only
/// snippets are `docs/snippets/<id>.cmd`, which `tests/docs_snippets.rs` runs
/// on every CI build.
pub fn inventory(docs: &Path, version: &str) -> Result<serde_json::Value, String> {
    let pages = pages(docs)?;
    let pages: Vec<serde_json::Value> = pages
        .iter()
        .map(|p| {
            let ids: BTreeSet<&str> = p.quotes.iter().map(|q| q.id.as_str()).collect();
            serde_json::json!({
                "id": p.id,
                "title": p.title,
                "diataxis": p.diataxis,
                "path": p.path,
                "anchors": p.anchors,
                "sha256": p.sha256,
                "snippets": ids
                    .iter()
                    .map(|id| serde_json::json!({"id": id, "evidence": "tested"}))
                    .collect::<Vec<_>>(),
            })
        })
        .collect();
    Ok(serde_json::json!({
        "schema": "docs-inventory.v1",
        "repo": "meld",
        "version": version,
        "pages": pages,
    }))
}
