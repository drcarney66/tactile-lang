//! Certified zero-cost abstraction pair: 4 KB fixed-array copy (`[u8; 4096]`) lowers to one
//! `array::copy` bulk call, never 1,024 load/store pairs (`tests/zero_cost/array_4kb_copy.tl`).
//!
//! Backs `tools/benches/runner.tl` and `tools/benches/cost_sync.tl`:
//! - Copying a 4,096-byte page `[u8; 4096]` (`PAGE_BYTES > MAX_INLINE_SPLAT`) via `Copy::copy`
//!   (`copy_page_abstract`) or copying and updating one byte (`copy_and_patch_page_abstract`)
//!   must lower through `#[lang("array_copy")]` to a single bulk `array::copy` call, emitting the
//!   exact same A64 instruction sequence (up to register renaming) as calling `std::array::copy`
//!   directly (`copy_page_direct` / `copy_and_patch_page_direct`) and NEVER unrolling into 1,024
//!   load/store pairs.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, usize};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::array::{MAX_INLINE_SPLAT, copy, splat};
use std::cmp::View;
use tools::benches::runner::{ZERO_COST_MAX_RATIO_MILLI, ZeroCostTwinSpec};

// ---- 4 KB Page Constants ----------------------------------------------------------------------------

/// Fixed 4 KiB page size in bytes (`4096 > MAX_INLINE_SPLAT = 16`).
pub const PAGE_BYTES: usize = 4096usize;

// ---- Certified Zero-Cost Pair: `Copy::copy` Trait vs Direct `std::array::copy` ----------------------

/// Abstract twin: duplicates a 4 KB page via `impl Copy for [T; N]` (`src.copy()`).
///
/// Certified zero-cost target paired with `copy_page_direct` (`[bench::array_4kb_copy]`):
/// must emit one `array::copy` call, never 1,024 load/store pairs.
pub fn copy_page_abstract(src: &[u8; 4096]) -> (dst: [u8; 4096])
    ensures dst == *src
    ensures dst.view() == src.view()
{
    src.copy()
}

/// Hand-written twin: duplicates a 4 KB page by calling `std::array::copy` directly.
pub fn copy_page_direct(src: &[u8; 4096]) -> (dst: [u8; 4096])
    ensures dst == *src
    ensures dst.view() == src.view()
{
    copy::<u8, 4096>(src)
}

/// Abstract copy-then-update twin ("a copy of an aggregate that is then updated
/// -> one call to `array::copy`").
pub fn copy_and_patch_page_abstract(
    src: &[u8; 4096],
    idx: usize,
    val: u8,
) -> (dst: [u8; 4096])
    requires idx < PAGE_BYTES
    ensures dst[idx] == val
    ensures forall j in 0usize..PAGE_BYTES { j != idx ==> dst[j] == src[j] }
{
    let mut dst = src.copy();
    dst[idx] = val;
    dst
}

/// Hand-written copy-then-update twin using direct `std::array::copy`.
pub fn copy_and_patch_page_direct(
    src: &[u8; 4096],
    idx: usize,
    val: u8,
) -> (dst: [u8; 4096])
    requires idx < PAGE_BYTES
    ensures dst[idx] == val
    ensures forall j in 0usize..PAGE_BYTES { j != idx ==> dst[j] == src[j] }
{
    let mut dst = copy::<u8, 4096>(src);
    dst[idx] = val;
    dst
}

/// Canonical `ZeroCostTwinSpec` registered with `tools::benches::runner` for `[bench::array_4kb_copy]`.
pub fn zero_cost_twin_spec() -> (spec: ZeroCostTwinSpec) with Alloc
    ensures spec.require_code_equiv && spec.max_ratio_milli == ZERO_COST_MAX_RATIO_MILLI
{
    ZeroCostTwinSpec {
        abstract_symbol: String::from_str("copy_page_abstract"),
        handwritten_symbol: String::from_str("copy_page_direct"),
        require_code_equiv: true,
        max_ratio_milli: ZERO_COST_MAX_RATIO_MILLI,
    }
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Exercises both 4 KB page copy twins and copy-and-patch twins, verifying exact elementwise
/// agreement at start, middle, patched, and final byte offsets.
pub fn main() -> u8 {
    let base: [u8; 4096] = splat::<u8, 4096>(0x5au8);
    let c_abs = copy_page_abstract(&base);
    let c_dir = copy_page_direct(&base);
    if c_abs[0usize] != 0x5au8
        || c_abs[2048usize] != 0x5au8
        || c_abs[4095usize] != 0x5au8
        || c_dir[0usize] != c_abs[0usize]
        || c_dir[2048usize] != c_abs[2048usize]
        || c_dir[4095usize] != c_abs[4095usize]
    {
        return 1u8;
    }

    let p_abs = copy_and_patch_page_abstract(&base, 1024usize, 0xa5u8);
    let p_dir = copy_and_patch_page_direct(&base, 1024usize, 0xa5u8);
    if p_abs[1024usize] != 0xa5u8
        || p_dir[1024usize] != 0xa5u8
        || p_abs[1023usize] != 0x5au8
        || p_dir[1023usize] != 0x5au8
        || p_abs[1025usize] != 0x5au8
        || p_dir[1025usize] != 0x5au8
    {
        return 2u8;
    }

    0u8
}

// ---- Equivalence & Threshold Laws -------------------------------------------------------------------

/// `PAGE_BYTES` (`4096`) strictly exceeds `MAX_INLINE_SPLAT` (`16`), guaranteeing the bulk loop path.
pub law page_exceeds_inline_splat_threshold()
    ensures PAGE_BYTES > MAX_INLINE_SPLAT
    by bv;

/// `copy_page_abstract` and `copy_page_direct` produce identical `[u8; 4096]` values for all inputs.
pub law copy_page_twins_agree(src: &[u8; 4096])
    ensures copy_page_abstract(src) == copy_page_direct(src)
    by crush([copy_page_abstract::ensures(src), copy_page_direct::ensures(src)]);

/// `copy_and_patch_page_abstract` and `copy_and_patch_page_direct` agree pointwise for every index.
pub law copy_and_patch_twins_agree(src: &[u8; 4096], idx: usize, val: u8)
    requires idx < PAGE_BYTES
    ensures forall j in 0usize..PAGE_BYTES {
        copy_and_patch_page_abstract(src, idx, val)[j]
            == copy_and_patch_page_direct(src, idx, val)[j]
    }
    by crush([
        copy_and_patch_page_abstract::ensures(src, idx, val),
        copy_and_patch_page_direct::ensures(src, idx, val),
    ]);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body, copy_page_abstract::body, copy_page_direct::body, copy_and_patch_page_abstract::body, copy_and_patch_page_direct::body]);
