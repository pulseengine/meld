//! #600 / #603: a cross-encoding call either gives the unfused answer or is
//! refused at fuse time. It never fuses into a module that hands the callee a
//! string it was not given: the caller's pointer, or the caller's encoding.

#[path = "support/abi_fixture.rs"]
mod abi_fixture;
use abi_fixture::{Run, three_ways};

/// The unfused run gives `want`. Each fused run gives the same or is a
/// refusal; with `multi_must_fuse`, `--memory multi` must give `want`.
fn check(name: &str, want: u32, multi_must_fuse: bool) {
    let (reference, multi, shared) = three_ways(name);
    assert_eq!(reference, Run::Ok(want), "{name}: unfused reference");
    if multi_must_fuse {
        assert_eq!(multi, reference, "{name}: --memory multi");
    }
    for (strategy, got) in [("multi", multi), ("shared", shared)] {
        assert!(
            got == reference || matches!(got, Run::Refused(_)),
            "{name}, --memory {strategy}: {got:?}, unfused {reference:?}"
        );
    }
}

/// `list<string>`, utf16 to utf8, one element "AB" stored at caller address
/// 80. The callee returns len * 0x10000 + ptr of the element it received:
/// 2 bytes at 1032 in its own memory. Fused it used to get (80, 0).
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn list_of_strings_is_transcoded_per_element_under_multi_memory() {
    check("issue600-list-string", 2 * 0x10000 + 1032, true);
}

/// A second string behind an option's discriminant is not one of the
/// unconditional (ptr, len) pairs. The single-string transcoder converted the
/// first string and forwarded the option's pointer and UTF-16 length as they
/// were.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_string_behind_an_option_next_to_a_top_level_string_is_not_forwarded_raw() {
    check("issue600-string-and-option-string", 37945921, false);
}

/// The same hidden string when the call returns a string, which selects the
/// return-area transcoding adapter.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn an_option_string_param_with_a_string_result_is_not_forwarded_raw() {
    check("issue600-option-string-param-string-result", 1069, false);
}
