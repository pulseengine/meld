//! #517: a variant whose cases flatten to different core types has payload
//! slots of the joined type. `variant { a(u64), b(list<string>) }` puts the
//! list pointer in an i64 slot. The adapter that copies the `b` payload reads
//! that slot wrapped to i32 and writes the callee-side pointer back extended,
//! and leaves an `a` payload untouched.

#[path = "support/abi_fixture.rs"]
mod abi_fixture;
use abi_fixture::assert_all;

/// b(["hi", "yo!"]) = 200000 + 5000 + (104+105+121+111+33) = 205474;
/// a(0x5_0000_0040) = 0x40 + 5 = 69.
// rivet: verifies SR-171
// rivet: verifies SWV-181
#[test]
fn list_payload_in_an_i64_joined_slot_is_copied() {
    assert_all("issue517-variant-i64-join-list-string", 205474 + 69);
}

/// The same variant behind a string argument: ("yo!", b([..])) =
/// 30000000 + 121 + 205474, ("hi", a(..)) = 104 + 69.
// rivet: verifies SR-171
// rivet: verifies SWV-181
#[test]
fn string_then_variant_with_an_i64_joined_slot_is_copied() {
    assert_all(
        "issue517-string-then-variant-i64-join",
        30_000_000 + 121 + 205474 + 104 + 69,
    );
}

/// The same call returning `tuple<u32, u32>` (answer, 7), so it goes through
/// the return-area adapter: 205474 + 7 + 69 + 7.
// rivet: verifies SR-171
// rivet: verifies SWV-181
#[test]
fn list_payload_in_an_i64_joined_slot_is_copied_on_the_retptr_route() {
    assert_all("issue517-variant-i64-join-retptr", 205474 + 7 + 69 + 7);
}

/// `variant { a(u64), b(option<string>) }`: the option's discriminant is the
/// i64 slot. b(some("hi")) = 2000 + 209, b(none) = 7, a(0x5_0000_0001) = 6.
/// The a-case low half is 1, which read as the option discriminant alone
/// would mean "some": the copy must also be guarded by the variant's own case.
// rivet: verifies SR-171
// rivet: verifies SWV-181
#[test]
fn option_discriminant_in_an_i64_joined_slot_guards_the_copy() {
    assert_all("issue517-variant-i64-join-option-string", 2209 + 7 + 6);
}
