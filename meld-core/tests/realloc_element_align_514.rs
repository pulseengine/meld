//! #514: an adapter that copies a list into the other component's memory
//! asks that component's realloc for the alignment of the list's element, as
//! the Canonical ABI does. The fixture's callee realloc records every
//! alignment it is asked for and returns the record, so a guest allocator that
//! honours the argument exactly sees the same requests fused as unfused.

#[path = "support/abi_fixture.rs"]
mod abi_fixture;
use abi_fixture::{Run, three_ways};

/// `list<list<u32>>`, two inner lists: alignment 4 for the outer array of
/// (ptr, len) pairs and 4 for each inner `list<u32>` buffer.
/// h = ((4)*31 + 4)*31 + 4 = 3972; the inner elements sum to 15.
// rivet: verifies SR-170
// rivet: verifies SWV-180
#[test]
fn nested_list_copy_asks_realloc_for_the_element_alignment() {
    let (reference, multi, shared) = three_ways("issue514-list-list-u32-realloc-align");
    assert_eq!(reference, Run::Ok(3972 * 1000 + 15), "unfused reference");
    assert_eq!(multi, reference, "--memory multi");
    assert_eq!(shared, reference, "--memory shared");
}
