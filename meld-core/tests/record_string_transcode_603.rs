//! #603: a string that is a field of a flat-passed record, behind another
//! field, is transcoded from its own flat slots. The fixture passes
//! `record { id: u32, name: string, tag: char }` from a utf16 caller to a
//! utf8 callee that hashes id, length, every byte and tag.
//!
//! Under `--memory multi` the call fuses and gives the unfused answer. Under
//! `--memory shared` it is still refused (#600): the copy-step adapter that
//! transcodes it does not copy within one memory.

#[path = "support/abi_fixture.rs"]
mod abi_fixture;
use abi_fixture::{Run, three_ways};

fn multi_matches_and_shared_is_not_wrong(name: &str, want: u32) {
    let (reference, multi, shared) = three_ways(name);
    assert_eq!(reference, Run::Ok(want), "{name}: unfused reference");
    assert_eq!(multi, reference, "{name}: --memory multi");
    assert!(
        shared == reference || matches!(&shared, Run::Refused(m) if m.contains("#600")),
        "{name}: --memory shared: {shared:?}"
    );
}

/// `id` is not a valid address: reading the string from the record's first
/// two flat slots (`id`, `ptr`) trapped.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_string_field_behind_another_field_is_transcoded() {
    multi_matches_and_shared_is_not_wrong("issue603-record-string", 3561624250);
}

/// All six pairs of differing encodings, one call that passes the record AND a
/// `list<string>` (#600): name is "a", e-acute, euro sign, so every direction
/// changes the bytes, and into latin1+utf16 it must come out utf16-tagged.
/// The callee hashes its own representation, so two directions with the same
/// callee encoding give the same answer.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn record_and_list_strings_are_transcoded_in_every_direction() {
    for (name, want) in [
        ("issue603-record-list-utf8-to-utf16", 2224315852),
        ("issue603-record-list-latin1utf16-to-utf16", 2224315852),
        ("issue603-record-list-utf16-to-utf8", 3179489908),
        ("issue603-record-list-latin1utf16-to-utf8", 3179489908),
        ("issue603-record-list-utf8-to-latin1utf16", 4089624756),
        ("issue603-record-list-utf16-to-latin1utf16", 4089624756),
    ] {
        multi_matches_and_shared_is_not_wrong(name, want);
    }
}

/// `id` = 64 is a valid address: the same misreading gave a wrong hash.
// rivet: verifies SR-173
// rivet: verifies SWV-183
#[test]
fn a_string_field_behind_a_field_that_looks_like_a_pointer_is_transcoded() {
    multi_matches_and_shared_is_not_wrong("issue603-record-string-id64", 546085388);
}
