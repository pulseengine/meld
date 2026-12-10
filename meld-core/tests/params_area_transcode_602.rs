//! #602: a call with more than 16 flat params passes them in a params area
//! (one pointer). When the two components use different string encodings and
//! the area holds a string, meld has no adapter that copies the area and
//! transcodes the string inside it. It must refuse such a call. It must never
//! emit an adapter that hands the callee the caller's area pointer.

#[path = "support/abi_fixture.rs"]
mod abi_fixture;
use abi_fixture::{Run, three_ways};

/// The fused run equals the unfused one, or meld refused naming #602.
fn same_or_refused(name: &str) {
    let (reference, multi, shared) = three_ways(name);
    assert!(matches!(reference, Run::Ok(_)), "{name}: {reference:?}");
    for (strategy, got) in [("multi", multi), ("shared", shared)] {
        match &got {
            Run::Refused(msg) if msg.contains("#602") => {}
            other => assert_eq!(*other, reference, "{name}, --memory {strategy}"),
        }
    }
}

/// A string and 15 `u32` params (17 flat values) AND a string result: the
/// result routes the call to the return-area transcoding adapter, which
/// copied no params area. Under `--memory multi` the callee got the caller's
/// area address, read its own memory there, and trapped where the unfused
/// component returns.
// rivet: verifies SR-172
// rivet: verifies SWV-182
#[test]
fn spilled_params_with_a_string_result_are_not_forwarded_unconverted() {
    for name in [
        "r1-string_utf16-utf8_03",
        "r1-string_latin1utf16-utf8_05",
        "r1-string_utf8-latin1utf16_07",
    ] {
        same_or_refused(name);
    }
}

/// The reduced fixtures of the issue (flat result): refused, and the
/// same-encoding control still fuses and matches. c472fb2 already refused
/// these two under #600, so for them this pins the reason the error gives and
/// is not evidence of a change in behaviour.
// rivet: verifies SR-172
// rivet: verifies SWV-182
#[test]
fn spilled_params_with_a_flat_result_are_refused_and_the_control_matches() {
    same_or_refused("issue602-params-ptr-utf16-utf8");
    same_or_refused("issue602-params-ptr-utf8-utf16");
    let (reference, multi, _) = three_ways("issue602-params-ptr-utf8-utf8-control");
    assert_eq!(reference, Run::Ok(131144));
    assert_eq!(multi, reference, "same-encoding control, --memory multi");
}
