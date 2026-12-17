//! Client program compiled with the userland `MulPow2` MIR pass registered in `tl.toml`
//! (`examples/mul_pow2_pass/main.tl`).
//!
//! Every wrapping 64-bit multiplication by a power-of-two constant (`8`, `64`, `4096`) is
//! strength-reduced to a left shift by `mul_pow2::MulPow2` and certified by `Sim<MirMir>` via
//! `law_ref(std::num::mul_pow2_is_shl)` and `law_ref(mul_pow2::pow2_mul_is_shl)`.

mod mul_pow2;

use lang::int::{u8, u64};
use std::num::mul_pow2_is_shl;

/// Computes an 8-byte word stride offset (`x.wrapping_mul(8u64)` -> `x << 3u32`).
pub open(pub) fn word_offset(index: u64) -> (off: u64)
    ensures off == (index << 3u32)
{
    assert index.wrapping_mul(1u64 << 3u32) == (index << 3u32) by mul_pow2_is_shl(index, 3u32);
    index.wrapping_mul(8u64)
}

/// Computes a 4 KiB page byte offset using left-hand constant operand (`4096u64.wrapping_mul(page)`).
pub open(pub) fn page_offset(page: u64) -> (off: u64)
    ensures off == (page << 12u32)
{
    assert (1u64 << 12u32).wrapping_mul(page) == (page << 12u32)
        by mul_pow2::pow2_mul_is_shl(page, 12u32);
    4096u64.wrapping_mul(page)
}

/// Combines cache-line stride (`64`) and word stride (`8`) into a single wrapping byte index.
pub fn cache_line_word(line: u64, slot: u64) -> (addr: u64)
    ensures addr == (line << 6u32).wrapping_add(slot << 3u32)
{
    let line_off = line.wrapping_mul(64u64);
    let slot_off = word_offset(slot);
    assert line.wrapping_mul(1u64 << 6u32) == (line << 6u32) by mul_pow2_is_shl(line, 6u32);
    line_off.wrapping_add(slot_off)
}

/// Verifies `word_offset`, `page_offset`, and `cache_line_word` on concrete inputs.
pub fn main() -> (code: u8)
    ensures code == 0u8
{
    let a = word_offset(5u64);
    let b = page_offset(3u64);
    let c = cache_line_word(2u64, 4u64);
    if a == 40u64 && b == 12_288u64 && c == 160u64 {
        0u8
    } else {
        1u8
    }
}

/// Release check confirming `main()` returns `0u8`.
pub law main_returns_zero()
    ensures main() == 0u8
    by eval([main::body, cache_line_word::body]);
