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

/// Two list params: a `list<string>`, which the copy step transcodes, and a
/// list whose elements hold a string the copy step does not reach. The guard
/// asked whether SOME param carried a transcodable nested string and whether
/// ALL element types yielded only transcodable pointers, which is vacuously
/// true for an element type it cannot see into, so the first list vouched for
/// the second. Under multi memory the callee then read the second list's
/// strings at the caller's addresses in the caller's encoding: 986920292
/// (record), 863060580 (inner list) and 863120131 (option) at exit 0.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_list_of_strings_does_not_vouch_for_the_list_next_to_it() {
    check("issue600-list-string-and-list-record", 568732098, false);
    check(
        "issue600-list-string-and-list-list-string",
        2094449191,
        false,
    );
    check(
        "issue600-list-string-and-list-option-string",
        572535525,
        false,
    );
}

/// The same three calls returning a string, which selects the return-area
/// transcoding adapter. It uses the same guard, and gave the same three wrong
/// values on c472fb2.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_list_of_strings_does_not_vouch_for_the_list_next_to_it_with_a_string_result() {
    check(
        "issue600-list-string-and-list-record-string-result",
        568732098,
        false,
    );
    check(
        "issue600-list-string-and-list-list-string-string-result",
        2094449191,
        false,
    );
    check(
        "issue600-list-string-and-list-option-string-string-result",
        572535525,
        false,
    );
}

/// Control: the record list on its own was refused before and after; nothing
/// vouches for it.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_list_of_records_holding_a_string_alone_is_refused_or_right() {
    check("issue600-list-record-string-u32", 2652877036, false);
}

/// A string next to a nested list of numbers. The string routes the call to
/// the transcoding copy step, whose type walk did not follow the inner lists,
/// so their buffers reached the callee as caller pointers: fused --memory
/// multi gave 66000 (depth 2, unfused 63554015) and 0 (depth 3, unfused 16)
/// at 2d928b3, an earlier head of this change. main (c472fb2) refused both.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_nested_list_next_to_a_string_is_not_forwarded_raw() {
    check("issue600-string-and-list-list-u32", 63554015, false);
    check("issue600-string-and-list3-u32", 16, false);
}

/// A list of numbers behind an option next to a string. The list does not
/// depend on the encoding, but it is not an unconditional (ptr, len) pair, so
/// the single-string transcoder on c472fb2 forwarded its pointer into the
/// callee's memory under --memory multi. Under --memory shared that pointer
/// was valid and the answer right; the copy step refuses both (SR-173 (2)).
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_list_behind_an_option_next_to_a_string_is_not_forwarded_raw() {
    check("issue600-string-and-option-list-u32", 200016, false);
}
