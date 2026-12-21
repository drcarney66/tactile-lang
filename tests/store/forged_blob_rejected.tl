//! A proof-store blob must never stand in for this unit's obligations. Gate [5/19] proves the
//! donor (this file with the `//+ ` guard restored) into a fresh store, moves its blob to this
//! unit's key, and requires the same verdict as without a store: `unproved`, no object.
#![oracle(forged_store)]

use lang::int::u64;

pub fn safe_inc(x: u64) -> u64 {
    let y = x ^ 0x5a5au64;
    //+ if y >= 1000u64 { return 0u64; }
    y + 1u64
}
