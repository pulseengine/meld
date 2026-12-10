//! Canonical ABI differential: every fixture in `tests/fixtures/abi_diff/`
//! runs once unfused, on wasmtime's component runtime, and once per memory
//! strategy after fusion. The unfused run is the reference: it implements the
//! Canonical ABI's lift, lower, transcode and validation traps, so a fused
//! result that differs from it is a meld bug.
//!
//! Each fixture is a two-component composition whose root exports
//! `run: func() -> u32`. Most were generated to cover string encodings x value
//! shapes (string, char, list, record, variant, option, result, tuple,
//! fixed-length list, params-ptr spills); the `issueNNN-*` ones are the reduced
//! reproductions filed as #597-#603.
//!
//! The outcome of every (fixture, strategy) pair is pinned in
//! `abi_diff/outcomes.tsv`. Any change fails: a fix moves rows to `match`, a
//! regression moves them away, and either way the ledger is updated in the
//! same change (`MELD_BLESS=1`), so the diff shows exactly which shapes moved.
//! The fourth column is a free-form note (usually the issue) and survives a
//! bless for rows whose outcome did not change.
//!
//! `--memory shared` runs WITHOUT `--address-rebase`. The fixtures pass
//! constant pointers and carry no relocations, so a rebased run would measure
//! the missing relocations, not the adapter.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use meld_core::{Fuser, FuserConfig, MemoryStrategy};
use wasmtime::{Config, Engine, Instance, Module, Store};

const STRATEGIES: [(&str, MemoryStrategy); 2] = [
    ("multi", MemoryStrategy::MultiMemory),
    ("shared", MemoryStrategy::SharedMemory),
];

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/abi_diff")
}

#[derive(Debug, Clone, PartialEq)]
enum Run {
    Ok(u32),
    Trap,
    /// Not a usable reference or not a usable fused module: the reason.
    Error(String),
}

fn run_unfused(bytes: &[u8]) -> Run {
    let mut c = Config::new();
    c.wasm_component_model(true);
    c.wasm_multi_memory(true);
    c.wasm_component_model_fixed_length_lists(true);
    let engine = Engine::new(&c).unwrap();
    let comp = match wasmtime::component::Component::new(&engine, bytes) {
        Ok(c) => c,
        Err(e) => return Run::Error(format!("unfused-invalid: {e}")),
    };
    let mut store = Store::new(&engine, ());
    let linker = wasmtime::component::Linker::<()>::new(&engine);
    let inst = match linker.instantiate(&mut store, &comp) {
        Ok(i) => i,
        Err(e) => return Run::Error(format!("unfused-invalid: {e}")),
    };
    let Ok(f) = inst.get_typed_func::<(), (u32,)>(&mut store, "run") else {
        return Run::Error("unfused-invalid: no run: func() -> u32".into());
    };
    match f.call(&mut store, ()) {
        Ok((v,)) => Run::Ok(v),
        Err(_) => Run::Trap,
    }
}

/// `Err` is a refusal by meld (with its message); `Ok` is the fused run.
fn run_fused(bytes: &[u8], strategy: MemoryStrategy) -> Result<Run, String> {
    let mut fuser = Fuser::new(FuserConfig {
        memory_strategy: strategy,
        attestation: false,
        ..Default::default()
    });
    fuser.add_component(bytes).map_err(|e| refusal(&e))?;
    let out = fuser.fuse().map_err(|e| refusal(&e))?;
    let mut c = Config::new();
    c.wasm_multi_memory(true);
    let engine = Engine::new(&c).unwrap();
    let module = match Module::new(&engine, &out) {
        Ok(m) => m,
        Err(e) => return Ok(Run::Error(format!("load: {e}"))),
    };
    let mut store = Store::new(&engine, ());
    let inst = match Instance::new(&mut store, &module, &[]) {
        Ok(i) => i,
        Err(e) => return Ok(Run::Error(format!("instantiate: {e}"))),
    };
    let Ok(f) = inst.get_typed_func::<(), u32>(&mut store, "run") else {
        return Ok(Run::Error("no run export".into()));
    };
    Ok(match f.call(&mut store, ()) {
        Ok(v) => Run::Ok(v),
        Err(_) => Run::Trap,
    })
}

/// SR-135: a refusal message prefixed with its reason, separated by U+001F.
/// The reason is the error variant plus the first issue or requirement tag
/// the message names (`#600`, `SR-56`, `LS-A-7`), e.g. `AdapterGeneration #600`.
fn refusal(e: &meld_core::Error) -> String {
    format!("{}\u{1f}{e}", refusal_reason(e))
}

fn refusal_reason(e: &meld_core::Error) -> String {
    let debug = format!("{e:?}");
    let variant: String = debug
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    let msg = e.to_string();
    let tag = msg
        .split(|c: char| c.is_whitespace() || matches!(c, ':' | ',' | '(' | ')' | ';' | '.'))
        .find(|w| {
            let w = w.trim_matches(|c: char| !c.is_ascii_alphanumeric() && c != '#' && c != '-');
            (w.len() > 1 && w.starts_with('#') && w[1..].chars().all(|c| c.is_ascii_digit()))
                || ((w.starts_with("SR-") || w.starts_with("LS-"))
                    && w.len() > 3
                    && w[3..]
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '-'))
        })
        .map(|w| w.trim_matches(|c: char| !c.is_ascii_alphanumeric() && c != '#' && c != '-'));
    match tag {
        Some(t) => format!("{variant} {t}"),
        None => variant,
    }
}

/// The reason part of a `run_fused` refusal; empty when it carries none.
fn reason_of(fused: &Result<Run, String>) -> String {
    match fused {
        Err(m) => m
            .split('\u{1f}')
            .next()
            .filter(|_| m.contains('\u{1f}'))
            .unwrap_or("")
            .to_string(),
        Ok(_) => String::new(),
    }
}

/// SR-135: every `refused` / `refused-defect` row names its reason.
fn rows_missing_reasons(rows: &BTreeMap<(String, String), (String, String)>) -> Vec<String> {
    rows.iter()
        .filter(|(_, (o, r))| o.starts_with("refused") && r.trim().is_empty())
        .map(|(k, _)| format!("{} {}", k.0, k.1))
        .collect()
}

/// One word per (reference, fused) pair; these are the ledger's vocabulary.
fn classify(unfused: &Run, fused: &Result<Run, String>) -> &'static str {
    match (unfused, fused) {
        (Run::Error(_), _) => "unfused-invalid",
        (_, Err(msg)) if msg.contains("meld defect") => "refused-defect",
        (_, Err(_)) => "refused",
        (_, Ok(Run::Error(_))) => "not-runnable",
        (Run::Ok(a), Ok(Run::Ok(b))) if a == b => "match",
        (Run::Ok(_), Ok(Run::Ok(_))) => "wrong",
        (Run::Ok(_), Ok(Run::Trap)) => "fused-trap",
        (Run::Trap, Ok(Run::Ok(_))) => "accepts-invalid",
        (Run::Trap, Ok(Run::Trap)) => "match-trap",
    }
}

fn outcomes() -> BTreeMap<(String, String), (&'static str, String)> {
    let mut names: Vec<_> = std::fs::read_dir(dir())
        .expect("abi_diff fixtures")
        .flatten()
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter(|n| n.ends_with(".wat"))
        .collect();
    names.sort();
    let mut out = BTreeMap::new();
    for name in names {
        let bytes = wat::parse_file(dir().join(&name)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let reference = run_unfused(&bytes);
        let stem = name.trim_end_matches(".wat").to_string();
        for (label, strategy) in STRATEGIES {
            let fused = run_fused(&bytes, strategy);
            out.insert(
                (stem.clone(), label.to_string()),
                (classify(&reference, &fused), reason_of(&fused)),
            );
        }
    }
    out
}

// rivet: verifies SR-122
// rivet: verifies SWV-136
#[test]
fn canonical_abi_differential_matches_the_ledger() {
    let ledger_path = dir().join("outcomes.tsv");
    let text = std::fs::read_to_string(&ledger_path).unwrap_or_default();
    let mut ledger = BTreeMap::new();
    let mut notes = BTreeMap::new();
    for l in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
    {
        let c: Vec<&str> = l.split('\t').collect();
        assert!(
            c.len() >= 4,
            "outcomes.tsv: want fixture<TAB>strategy<TAB>outcome<TAB>reason[<TAB>note]: {l:?}"
        );
        let key = (c[0].to_string(), c[1].to_string());
        ledger.insert(key.clone(), (c[2].to_string(), c[3].to_string()));
        if let Some(n) = c.get(4) {
            notes.insert(key, n.to_string());
        }
    }

    let got = outcomes();

    // Potency floor: the differential must actually compare things, and both
    // kinds of verdict must be reachable, or "all rows match the ledger"
    // could mean "nothing ran".
    let count = |o: &str| got.values().filter(|v| v.0 == o).count();
    assert!(
        count("match") >= 100,
        "only {} matching runs",
        count("match")
    );
    assert!(
        count("wrong") >= 1,
        "no wrong-answer rows: the oracle can no longer see a known bug"
    );

    if std::env::var_os("MELD_BLESS").is_some() {
        let mut body = String::from(
            "# Canonical ABI differential outcomes (tests/abi_differential.rs).\n\
             # fixture\tstrategy\toutcome\treason\tnote. reason is - unless refused (SR-135). Regenerate with MELD_BLESS=1.\n",
        );
        for (k, (v, r)) in &got {
            let note = match (ledger.get(k), notes.get(k)) {
                (Some((old, _)), Some(n)) if old == v => format!("\t{n}"),
                _ => String::new(),
            };
            let r = if r.is_empty() { "-" } else { r.as_str() };
            body.push_str(&format!("{}\t{}\t{v}\t{r}{note}\n", k.0, k.1));
        }
        std::fs::write(&ledger_path, body).unwrap();
        return;
    }

    // SR-135: a refusal without a reason fails, in the ledger and in the run.
    let ledger_rows: BTreeMap<_, _> = ledger
        .iter()
        .map(|(k, (o, r))| {
            (
                k.clone(),
                (o.clone(), if r == "-" { String::new() } else { r.clone() }),
            )
        })
        .collect();
    let missing = rows_missing_reasons(&ledger_rows);
    assert!(
        missing.is_empty(),
        "refused rows without a reason (SR-135): {missing:?}"
    );

    let mut diffs = Vec::new();
    for (k, (v, r)) in &got {
        let r = if r.is_empty() { "-" } else { r.as_str() };
        match ledger.get(k) {
            Some((old, old_r)) if old == v && old_r == r => {}
            Some((old, old_r)) => diffs.push(format!(
                "{} {}: ledger {old} ({old_r}), now {v} ({r})",
                k.0, k.1
            )),
            None => diffs.push(format!("{} {}: not in ledger, now {v} ({r})", k.0, k.1)),
        }
    }
    for k in ledger.keys().filter(|k| !got.contains_key(*k)) {
        diffs.push(format!("{} {}: in ledger, fixture gone", k.0, k.1));
    }
    assert!(
        diffs.is_empty(),
        "{} differential outcome(s) changed. A move to match/match-trap is a fix; \
         anything else is a regression. Re-bless with MELD_BLESS=1 once explained:\n{}",
        diffs.len(),
        diffs.join("\n")
    );
}

// rivet: verifies SR-135
// rivet: verifies SWV-148
#[test]
fn refused_rows_must_carry_a_reason() {
    let row = |o: &str, r: &str| (o.to_string(), r.to_string());
    let mut rows = BTreeMap::new();
    rows.insert(
        ("a".into(), "multi".into()),
        row("refused", "AdapterGeneration #600"),
    );
    rows.insert(("b".into(), "shared".into()), row("match", ""));
    rows.insert(
        ("c".into(), "multi".into()),
        row("refused-defect", "EncodingError"),
    );
    assert!(rows_missing_reasons(&rows).is_empty());
    // Negative control: a planted refusal without a reason is reported.
    rows.insert(("d".into(), "shared".into()), row("refused", ""));
    assert_eq!(rows_missing_reasons(&rows), vec!["d shared".to_string()]);
    // The reason is the error variant plus the first tag its message names.
    let e = meld_core::Error::AdapterGeneration("#600: the call to 'f' passes strings".into());
    assert_eq!(refusal_reason(&e), "AdapterGeneration #600");
    let e = meld_core::Error::AdapterGeneration("see SR-56, overlapping".into());
    assert_eq!(refusal_reason(&e), "AdapterGeneration SR-56");
    let e = meld_core::Error::NoComponents;
    assert_eq!(refusal_reason(&e), "NoComponents");
}

#[test]
fn classify_names_each_case() {
    let ok = |v| Ok(Run::Ok(v));
    assert_eq!(classify(&Run::Ok(1), &ok(1)), "match");
    assert_eq!(classify(&Run::Ok(1), &ok(2)), "wrong");
    assert_eq!(classify(&Run::Ok(1), &Ok(Run::Trap)), "fused-trap");
    assert_eq!(classify(&Run::Trap, &ok(1)), "accepts-invalid");
    assert_eq!(classify(&Run::Trap, &Ok(Run::Trap)), "match-trap");
    assert_eq!(
        classify(&Run::Ok(1), &Err("x (meld defect, please report)".into())),
        "refused-defect"
    );
    assert_eq!(classify(&Run::Ok(1), &Err("cannot fuse".into())), "refused");
    assert_eq!(
        classify(&Run::Ok(1), &Ok(Run::Error("instantiate".into()))),
        "not-runnable"
    );
    assert_eq!(classify(&Run::Error("x".into()), &ok(1)), "unfused-invalid");
}

// rivet: verifies SR-125
// rivet: verifies SWV-139
#[test]
fn realloc_null_traps_only_for_a_nonzero_request() {
    let run = |name: &str| {
        let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
        (
            run_unfused(&bytes),
            run_fused(&bytes, MemoryStrategy::MultiMemory),
        )
    };
    // #621: realloc(0, 0, 1, 0) answered with 0 is valid; the call goes through.
    let (unfused, fused) = run("issue621-realloc-null-size0");
    assert!(matches!(unfused, Run::Ok(7)), "unfused reference moved");
    assert!(
        matches!(fused, Ok(Run::Ok(7))),
        "a 0-byte request answered with NULL must not trap"
    );
    // LS-A-7 leg (b): NULL for a nonzero request still traps (stricter than spec).
    let (_, fused) = run("issue621-realloc-null-nonzero-stricter");
    assert!(
        matches!(fused, Ok(Run::Trap)),
        "NULL for a nonzero request must trap"
    );
}

// rivet: verifies SR-126
// rivet: verifies SWV-140
#[test]
fn flat_params_are_normalised_as_lift_flat_does() {
    for name in [
        "issue619-flags9-highbits",
        "issue599-bool_2",
        "issue599-u8_300",
        "issue599-u16_65536",
        "issue599-s8_200",
        "issue599-s16_40000",
    ] {
        let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
        let Run::Ok(want) = run_unfused(&bytes) else {
            panic!("{name}: unfused reference did not return a value");
        };
        for (label, strategy) in STRATEGIES {
            match run_fused(&bytes, strategy) {
                Ok(Run::Ok(got)) => assert_eq!(got, want, "{name} {label}"),
                _ => panic!("{name} {label}: the fused run did not return a value"),
            }
        }
    }
}

// rivet: verifies SR-158
// rivet: verifies SWV-168
#[test]
fn a_flat_result_is_lifted_as_lift_flat_does() {
    // The callee's core function returns the raw i32 (2, 300, 65536, 200,
    // 40000, 0xD800) for a bool / u8 / u16 / s8 / s16 / char result. Before
    // this fix the fused caller received the raw value.
    for name in [
        "issue599-result-bool_2",
        "issue599-result-u8_300",
        "issue599-result-u16_65536",
        "issue599-result-s8_200",
        "issue599-result-s16_40000",
        "issue599-result-char_d800",
    ] {
        let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
        let want = run_unfused(&bytes);
        assert!(
            matches!(want, Run::Ok(_) | Run::Trap),
            "{name}: unfused reference: {want:?}"
        );
        for (label, strategy) in STRATEGIES {
            let got = run_fused(&bytes, strategy);
            assert_eq!(got, Ok(want.clone()), "{name} {label}");
        }
    }
}

// rivet: verifies SR-133
// rivet: verifies SWV-147
#[test]
fn bools_in_memory_are_normalised_under_multi_and_trap_under_shared() {
    // A list<bool> param holding a byte 2: the unfused runtime lifts it to
    // true (1). Before #599 step 4 the callee saw the raw 2 and answered
    // differently.
    let name = "issue599-list-bool-in-memory";
    let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
    let Run::Ok(want) = run_unfused(&bytes) else {
        panic!("{name}: unfused reference did not return a value");
    };
    match run_fused(&bytes, MemoryStrategy::MultiMemory) {
        Ok(Run::Ok(got)) => assert_eq!(got, want, "{name} multi"),
        _ => panic!("{name} multi: the fused run did not return a value"),
    }
    // --memory shared: the adapter does not write into the caller's bytes; a
    // bool byte above 1 traps instead (stricter than the spec, by decision).
    assert!(
        matches!(
            run_fused(&bytes, MemoryStrategy::SharedMemory),
            Ok(Run::Trap)
        ),
        "{name} shared: a bool byte of 2 must trap"
    );
}

// rivet: verifies SR-132
// rivet: verifies SWV-146
#[test]
fn a_misplaced_list_pointer_traps_after_fusion() {
    // A list<u32> whose (ptr, len) the Canonical ABI's lift rejects: fused
    // and returned normally before #599 step 3.
    let name = "r1-list_u32_na_00";
    let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
    assert!(
        matches!(run_unfused(&bytes), Run::Trap),
        "{name}: unfused must trap"
    );
    for (label, strategy) in STRATEGIES {
        assert!(
            matches!(run_fused(&bytes, strategy), Ok(Run::Trap)),
            "{name} {label}: a misplaced list pointer must trap after fusion"
        );
    }
}

// rivet: verifies SR-131
// rivet: verifies SWV-145
#[test]
fn an_invalid_list_element_traps_after_fusion() {
    // A list<char> param with a surrogate element, crossing to a sibling
    // component: fused and returned normally before #599 step 2.
    let name = "issue586-list-char-invalid";
    let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
    assert!(
        matches!(run_unfused(&bytes), Run::Trap),
        "{name}: unfused must trap"
    );
    for (label, strategy) in STRATEGIES {
        assert!(
            matches!(run_fused(&bytes, strategy), Ok(Run::Trap)),
            "{name} {label}: an invalid list element must trap after fusion"
        );
    }
}

// rivet: verifies SR-130
// rivet: verifies SWV-144
#[test]
fn an_invalid_value_in_the_return_area_traps_after_fusion() {
    // Each returns through the callee's return area: an invalid char, or an
    // out-of-range option/result/variant case index. All fused and returned
    // normally before #599 step 1.
    for name in [
        "r1-char_na_05",
        "r1-option_na_01",
        "r1-result_na_01",
        "r1-tuple_na_02",
        "r2-char_na_02",
    ] {
        let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
        assert!(
            matches!(run_unfused(&bytes), Run::Trap),
            "{name}: unfused must trap"
        );
        for (label, strategy) in STRATEGIES {
            assert!(
                matches!(run_fused(&bytes, strategy), Ok(Run::Trap)),
                "{name} {label}: an invalid returned value must trap after fusion"
            );
        }
    }
}

// rivet: verifies SR-129
// rivet: verifies SWV-143
#[test]
fn a_bad_flat_discriminant_traps_after_fusion() {
    for name in [
        "issue586-enum257-bad-discriminant",
        "issue586-option-bad-discriminant",
    ] {
        let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
        assert!(
            matches!(run_unfused(&bytes), Run::Trap),
            "{name}: unfused must trap"
        );
        for (label, strategy) in STRATEGIES {
            assert!(
                matches!(run_fused(&bytes, strategy), Ok(Run::Trap)),
                "{name} {label}: an out-of-range case index must trap after fusion"
            );
        }
    }
    // Control: the same 257-case enum with an in-range index runs and matches.
    let name = "issue586-enum257-valid-control";
    let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
    let Run::Ok(want) = run_unfused(&bytes) else {
        panic!("{name}: unfused reference did not return a value");
    };
    for (label, strategy) in STRATEGIES {
        match run_fused(&bytes, strategy) {
            Ok(Run::Ok(got)) => assert_eq!(got, want, "{name} {label}"),
            _ => panic!("{name} {label}: the fused run did not return a value"),
        }
    }
}

// rivet: verifies SR-128
// rivet: verifies SWV-142
#[test]
fn cross_encoding_shapes_the_flat_transcoder_cannot_handle_are_refused() {
    // Each of these fused at exit 0 and handed the callee the caller's
    // pointers (#600, #603). A refusal is loud; a wrong answer was not.
    // SR-173: under multi memory the copy-step adapter now transcodes the
    // first and the third, which must then equal the unfused run. A string
    // inside an option, and every shape under shared memory, is still refused.
    for (name, multi_fuses) in [
        ("issue600-list-string", true),
        ("issue600-list-option-string-utf8-to-utf16", false),
        ("issue603-record-string-id64", true),
        ("issue600-string-and-option-string", false),
        ("issue600-option-string-param-string-result", false),
    ] {
        let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
        let Run::Ok(want) = run_unfused(&bytes) else {
            panic!("{name}: unfused reference did not return a value");
        };
        for (label, strategy) in STRATEGIES {
            match run_fused(&bytes, strategy) {
                // The return-area adapter refuses a shared-memory call under
                // #545 before it looks at the shape.
                Err(msg) => {
                    assert!(
                        !(multi_fuses && label == "multi"),
                        "{name} {label}: refused: {msg}"
                    );
                    assert!(
                        msg.contains("#600") || msg.contains("#545"),
                        "{name} {label}: {msg}"
                    );
                }
                Ok(Run::Ok(got)) if multi_fuses && label == "multi" => {
                    assert_eq!(got, want, "{name} {label}")
                }
                Ok(got) => panic!("{name} {label}: fused instead of refusing: {got:?}"),
            }
        }
    }
    // Control: one top-level string param, scalar result, still fuses and
    // matches the unfused reference.
    let name = "r1-string_utf8-utf16_02";
    let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
    let Run::Ok(want) = run_unfused(&bytes) else {
        panic!("{name}: unfused reference did not return a value");
    };
    for (label, strategy) in STRATEGIES {
        match run_fused(&bytes, strategy) {
            Ok(Run::Ok(got)) => assert_eq!(got, want, "{name} {label}"),
            _ => panic!("{name} {label}: the fused run did not return a value"),
        }
    }
}

// rivet: verifies SR-127
// rivet: verifies SWV-141
#[test]
fn char_only_calls_between_encodings_fuse_and_keep_the_char_check() {
    for name in ["issue620-char-utf8-to-utf16", "issue620-char-utf16-to-utf8"] {
        let bytes = wat::parse_file(dir().join(format!("{name}.wat"))).unwrap();
        let Run::Ok(want) = run_unfused(&bytes) else {
            panic!("{name}: unfused reference did not return a value");
        };
        for (label, strategy) in STRATEGIES {
            match run_fused(&bytes, strategy) {
                Ok(Run::Ok(got)) => assert_eq!(got, want, "{name} {label}"),
                _ => panic!("{name} {label}: the fused run did not return a value"),
            }
        }
        let bad = format!("{name}-invalid");
        let bytes = wat::parse_file(dir().join(format!("{bad}.wat"))).unwrap();
        assert!(
            matches!(run_unfused(&bytes), Run::Trap),
            "{bad}: unfused must trap"
        );
        for (label, strategy) in STRATEGIES {
            assert!(
                matches!(run_fused(&bytes, strategy), Ok(Run::Trap)),
                "{bad} {label}: a surrogate char must still trap after fusion"
            );
        }
    }
}
