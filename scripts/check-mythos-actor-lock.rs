//! check-mythos-actor-lock — only two pushers can start the paid Mythos scan.
//!
//! .github/workflows/mythos-auto.yml spends the owner's Claude subscription. Its
//! `detect` job is the lock: `scan` and `aggregate` need `detect`, so when
//! `detect` is skipped nothing downstream runs. This check requires:
//!
//!   1. the `detect` job's `if:` to be EXACTLY `LOCK` below, which admits
//!        - the owner: login `avrabe` AND numeric id 10056645, and
//!        - the agents' GitHub App bot: numeric id 359794617 only (owner
//!          decision 2026-12-16, card meld-mythos-bot-actor: by id, never by
//!          login, because a login can be re-registered and an id cannot),
//!      and only for a pull request whose head is in this repository;
//!   2. every other job in the file to list `detect` in `needs:`.
//!   3. the step that removes agent config files (CLAUDE.md,
//!      CLAUDE.local.md, .mcp.json, .claude) from the checkout to come
//!      before every claude-code-action step;
//!   4. every claude-code-action step to set `allowed_bots` to exactly
//!      ALLOWED_BOTS (the action refuses bot-started runs otherwise, and
//!      matches bots by name; the id lock in 1 stays the gate).
//!
//! The comparison is exact text, so any other actor clause, a login-only
//! clause, a dropped same-repo clause or a third id fails. That is the
//! negative control the decision asked for: a run by any other actor skips
//! because no other expression is accepted. Blind spot: this reads the YAML,
//! it does not run GitHub's expression evaluator; LOCK itself is reviewed by
//! the owner, who pushes workflow changes.
//!
//! Build and run:  rustc --edition 2021 -O scripts/check-mythos-actor-lock.rs -o cmal && ./cmal
//! Tests:          rustc --edition 2021 --test scripts/check-mythos-actor-lock.rs -o cmal-test && ./cmal-test
//! Exit: 0 ok, 1 violation, 2 could not read the workflow.

use std::fs;
use std::process::ExitCode;

const PATH: &str = ".github/workflows/mythos-auto.yml";

/// The only accepted `detect` condition, folded to one line (YAML `>-`).
const LOCK: &str = "((github.actor == 'avrabe' && github.actor_id == '10056645') || \
github.actor_id == '359794617') && \
github.event.pull_request.head.repo.full_name == github.repository";

/// The only accepted claude-code-action `allowed_bots` value.
const ALLOWED_BOTS: &str = "allowed_bots: pulseengine-agents";

/// Removes agent config files from the checkout before the action runs.
const CONFIG_REMOVAL: &str = "run: find . -path ./.git -prune -o \\( -name CLAUDE.md -o -name CLAUDE.local.md -o -name .mcp.json -o -name .claude \\) -prune -exec rm -rf {} +";

struct Job {
    name: String,
    cond: Option<String>,
    needs: Vec<String>,
}

/// Line-based parse of the top-level `jobs:` map: job keys at two spaces,
/// their `if:` (inline or `>-` folded) and `needs:` (inline or list) at four.
fn parse_jobs(text: &str) -> Vec<Job> {
    let lines: Vec<&str> = text.lines().collect();
    let mut jobs: Vec<Job> = Vec::new();
    let mut in_jobs = false;
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i];
        if l == "jobs:" {
            in_jobs = true;
        } else if !l.starts_with(' ') && !l.is_empty() && !l.starts_with('#') {
            in_jobs = false;
        } else if in_jobs && l.len() > 2 && l.starts_with("  ") && !l[2..].starts_with(' ') && !l[2..].starts_with('#') {
            if let Some(name) = l.trim().strip_suffix(':') {
                jobs.push(Job { name: name.to_string(), cond: None, needs: Vec::new() });
            }
        } else if in_jobs && l.starts_with("    ") && !l[4..].starts_with(' ') {
            let field = &l[4..];
            if let Some(job) = jobs.last_mut() {
                if let Some(v) = field.strip_prefix("if:") {
                    let v = v.trim();
                    if v == ">-" || v == ">" || v == "|" {
                        let mut parts = Vec::new();
                        while i + 1 < lines.len() && lines[i + 1].starts_with("      ") {
                            i += 1;
                            parts.push(lines[i].trim());
                        }
                        job.cond = Some(parts.join(" "));
                    } else {
                        job.cond = Some(v.to_string());
                    }
                } else if let Some(v) = field.strip_prefix("needs:") {
                    let v = v.trim();
                    if v.is_empty() {
                        while i + 1 < lines.len() && lines[i + 1].trim_start().starts_with("- ") {
                            i += 1;
                            job.needs.push(lines[i].trim_start()[2..].trim().to_string());
                        }
                    } else {
                        let v = v.trim_start_matches('[').trim_end_matches(']');
                        job.needs.extend(v.split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()));
                    }
                }
            }
        }
        i += 1;
    }
    jobs
}

fn check(text: &str) -> Vec<String> {
    let jobs = parse_jobs(text);
    let mut bad = Vec::new();
    match jobs.iter().find(|j| j.name == "detect") {
        None => bad.push("no `detect` job: the actor lock is gone".to_string()),
        Some(d) => match &d.cond {
            None => bad.push("`detect` has no `if:`: any actor starts the scan".to_string()),
            Some(c) if c != LOCK => bad.push(format!(
                "`detect` if: is not the accepted actor lock\n  found:    {c}\n  expected: {LOCK}"
            )),
            Some(_) => {}
        },
    }
    for j in jobs.iter().filter(|j| j.name != "detect") {
        if !j.needs.iter().any(|n| n == "detect") {
            bad.push(format!("job `{}` does not need `detect`, so the actor lock does not cover it", j.name));
        }
    }
    let mut removed = false;
    let mut actions = 0;
    for l in text.lines() {
        let t = l.trim().trim_start_matches("- ");
        if t.starts_with('#') {
            continue;
        }
        if t == CONFIG_REMOVAL {
            removed = true;
        }
        if t.starts_with("uses: anthropics/claude-code-action@") {
            actions += 1;
            if !removed {
                bad.push("a claude-code-action step runs before `".to_string() + CONFIG_REMOVAL + "`");
            }
        }
    }
    let bots: Vec<&str> = text
        .lines()
        .map(|l| l.trim())
        .filter(|t| !t.starts_with('#') && t.starts_with("allowed_bots:"))
        .collect();
    if bots.len() != actions || bots.iter().any(|b| *b != ALLOWED_BOTS) {
        bad.push(format!(
            "expected `{ALLOWED_BOTS}` once per claude-code-action step ({actions}), found {bots:?}"
        ));
    }
    if actions == 0 {
        bad.push("no claude-code-action step found: this check compared nothing".to_string());
    }
    if jobs.len() < 2 {
        bad.push(format!("found {} job(s); expected detect plus the jobs it gates", jobs.len()));
    }
    bad
}

fn main() -> ExitCode {
    let text = match fs::read_to_string(PATH) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("could not read {PATH}: {e}");
            return ExitCode::from(2);
        }
    };
    let bad = check(&text);
    for b in &bad {
        println!("FAIL  {b}");
    }
    if bad.is_empty() {
        println!("ok    {PATH}: detect admits avrabe (10056645) and id 359794617 only; every other job needs detect; agent config files removed before each action; allowed_bots = pulseengine-agents");
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wf(cond: &str, scan_needs: &str) -> String {
        format!(
            "on:\n  pull_request:\njobs:\n  detect:\n    name: d\n    if: >-\n{cond}\n    runs-on: x\n  scan:\n    needs: {scan_needs}\n    runs-on: x\n  aggregate:\n    needs: [detect, scan]\n    runs-on: x\n    steps:\n      - {CONFIG_REMOVAL}\n      - uses: anthropics/claude-code-action@abc\n        with:\n          {ALLOWED_BOTS}\n"
        )
    }

    const GOOD: &str = "      ((github.actor == 'avrabe' && github.actor_id == '10056645') ||\n      github.actor_id == '359794617') &&\n      github.event.pull_request.head.repo.full_name == github.repository";

    #[test]
    fn accepted_lock_passes() {
        assert!(check(&wf(GOOD, "detect")).is_empty(), "{:?}", check(&wf(GOOD, "detect")));
    }

    #[test]
    fn owner_only_old_lock_fails() {
        let old = "      github.actor == 'avrabe' &&\n      github.actor_id == '10056645' &&\n      github.event.pull_request.head.repo.full_name == github.repository";
        assert_eq!(check(&wf(old, "detect")).len(), 1);
    }

    #[test]
    fn bot_by_login_fails() {
        let c = GOOD.replace("github.actor_id == '359794617'", "github.actor == 'pulseengine-agents[bot]'");
        assert_eq!(check(&wf(&c, "detect")).len(), 1);
    }

    #[test]
    fn third_actor_fails() {
        let c = GOOD.replace("'359794617')", "'359794617' || github.actor_id == '1')");
        assert_eq!(check(&wf(&c, "detect")).len(), 1);
    }

    #[test]
    fn dropped_same_repo_clause_fails() {
        let c = "      (github.actor == 'avrabe' && github.actor_id == '10056645') ||\n      github.actor_id == '359794617'";
        assert_eq!(check(&wf(c, "detect")).len(), 1);
    }

    #[test]
    fn job_outside_the_lock_fails() {
        let bad = check(&wf(GOOD, "[]"));
        assert_eq!(bad.len(), 1, "{bad:?}");
        assert!(bad[0].contains("`scan`"));
    }

    #[test]
    fn missing_if_fails() {
        let t = format!("jobs:\n  detect:\n    runs-on: x\n  scan:\n    needs: detect\n    steps:\n      - {CONFIG_REMOVAL}\n      - uses: anthropics/claude-code-action@abc\n        with:\n          {ALLOWED_BOTS}\n");
        let t = t.as_str();
        assert_eq!(check(t).len(), 1);
    }

    #[test]
    fn inline_if_is_read() {
        let t = format!("jobs:\n  detect:\n    if: {LOCK}\n  scan:\n    needs:\n      - detect\n    steps:\n      - {CONFIG_REMOVAL}\n      - uses: anthropics/claude-code-action@abc\n        with:\n          {ALLOWED_BOTS}\n");
        assert!(check(&t).is_empty(), "{:?}", check(&t));
    }

    #[test]
    fn action_without_config_removal_fails() {
        let t = wf(GOOD, "detect").replace(CONFIG_REMOVAL, "run: true");
        let bad = check(&t);
        assert_eq!(bad.len(), 1, "{bad:?}");
        assert!(bad[0].contains("runs before"));
    }

    #[test]
    fn config_removal_after_action_fails() {
        let t = wf(GOOD, "detect").replace(
            &format!("      - {CONFIG_REMOVAL}\n      - uses: anthropics/claude-code-action@abc\n"),
            &format!("      - uses: anthropics/claude-code-action@abc\n      - {CONFIG_REMOVAL}\n"),
        );
        assert_eq!(check(&t).len(), 1);
    }

    #[test]
    fn allowed_bots_wildcard_fails() {
        let t = wf(GOOD, "detect").replace(ALLOWED_BOTS, "allowed_bots: '*'");
        assert_eq!(check(&t).len(), 1);
    }

    #[test]
    fn allowed_bots_missing_fails() {
        let t = wf(GOOD, "detect").replace(ALLOWED_BOTS, "prompt: x");
        assert_eq!(check(&t).len(), 1);
    }
}
