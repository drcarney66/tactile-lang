//! L6_apps: end-to-end application — `HashMap` rehash + in-place `update` and
//! duplicated 4,096-entry `[u64; 4096]` array copy-and-update passed by value (aliasing freedom, `[v; N]` Core loop).

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::copy::Copy;
use lang::ghost_num::Int;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::{HashMap, MIN_HASHMAP_CAP};
use std::cmp::View;

/// Large fixed-array length (`4,096` entries, exceeding `MAX_INLINE_SPLAT = 16`).
pub const TABLE_LEN: usize = 4096usize;

/// Builds a 4,096-entry array via `array::splat` Core loop, duplicates it via `array::copy`, and
/// mutates one entry in the duplicate without aliasing the original (& 11).
pub fn make_and_patch_table(
    fill_val: u64,
    idx: usize,
    new_val: u64,
) -> (pair: ([u64; TABLE_LEN], [u64; TABLE_LEN]))
    requires idx < TABLE_LEN
    ensures pair.0[idx] == fill_val
    ensures pair.1[idx] == new_val
    ensures forall j in 0usize..TABLE_LEN { j != idx ==> (pair.1[j] == fill_val) }
    ensures forall j in 0usize..TABLE_LEN { pair.0[j] == fill_val }
{
    let base: [u64; TABLE_LEN] = [fill_val; TABLE_LEN];
    let mut patched: [u64; TABLE_LEN] = base.copy();
    patched[idx] = new_val;
    (base, patched)
}

/// Accepts a 4,096-entry `[u64; 4096]` array by value and sums its first, midpoint, and last slots
/// (large array passed by value).
pub fn sum_table_corners(tbl: [u64; TABLE_LEN]) -> (s: u64)
    requires tbl[0usize] <= 1_000_000u64
        && tbl[2048usize] <= 1_000_000u64
        && tbl[4095usize] <= 1_000_000u64
    ensures s == tbl[0usize] + tbl[2048usize] + tbl[4095usize]
{
    tbl[0usize] + tbl[2048usize] + tbl[4095usize]
}

/// Inserts keys across load-factor growth, removes one key (creating a tombstone), explicitly
/// rehashes to 32 slots, and updates a live entry in place via `HashMap::update`.
pub fn build_and_rehash_map() -> (m: HashMap<u64, u64>) with Alloc
    ensures m.capacity() == 32usize
    ensures m.len() == 5usize
    ensures m.view().get(1u64) == Option::Some(10u64)
    ensures m.view().get(2u64) == Option::None
    ensures m.view().get(3u64) == Option::Some(130u64)
    ensures m.view().get(6u64) == Option::Some(60u64)
{
    let mut m: HashMap<u64, u64> = HashMap::with_capacity(MIN_HASHMAP_CAP);
    let _ = m.insert(1u64, 10u64);
    let _ = m.insert(2u64, 20u64);
    let _ = m.insert(3u64, 30u64);
    let _ = m.insert(4u64, 40u64);
    let _ = m.insert(5u64, 50u64);
    let _ = m.insert(6u64, 60u64);

    let _removed = m.remove(&2u64);
    m.rehash(32usize);

    let _updated = m.update(&3u64, |v: &mut u64| -> (out: u64)
        requires *v <= 1000u64
        ensures out == *v && (*v as Int) == (*old(v) as Int) + 100
    {
        *v += 100u64;
        *v
    });
    m
}

/// Verifies both the 4,096-entry array copy-and-update and `HashMap` rehash end to end.
pub fn main() -> u8 with Alloc {
    let (base, patched) = make_and_patch_table(7u64, 2048usize, 99u64);
    let base_sum = sum_table_corners(base);
    let patched_sum = sum_table_corners(patched);
    let arr_ok = base_sum == 21u64 && patched_sum == 113u64;

    let m = build_and_rehash_map();
    let v1 = match m.get(&1u64) {
        Option::Some(v) => *v == 10u64,
        Option::None => false,
    };
    let v2 = m.get(&2u64).is_none();
    let v3 = match m.get(&3u64) {
        Option::Some(v) => *v == 130u64,
        Option::None => false,
    };
    let v6 = match m.get(&6u64) {
        Option::Some(v) => *v == 60u64,
        Option::None => false,
    };
    let map_ok = m.capacity() == 32usize && m.len() == 5usize && v1 && v2 && v3 && v6;

    if arr_ok && map_ok {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, make_and_patch_table::body, sum_table_corners::body, build_and_rehash_map::body]);
