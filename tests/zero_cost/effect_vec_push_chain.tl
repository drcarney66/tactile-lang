//! Certified zero-cost effect benchmark pair: 5-deep `Vec::push` call chain under a static
//! `Alloc` handler within 1–2% of C in instructions retired
//! (`tests/zero_cost/effect_vec_push_chain.tl`).
//!
//! Backs `tools/benches/runner.tl` and `tools/benches/cost_sync.tl`:
//! - Passes the `Alloc` capability through 5 nested helper frames (`push_depth_5` -> `push_depth_4`
//!   -> `push_depth_3` -> `push_depth_2` -> `push_depth_1` -> `Vec::push`) under a static `Alloc`
//!   handler (`std::alloc::alloc::run_with_mmap_alloc` / `_start`'s static handler).
//! - Because static tail-resumptive handlers compile to direct calls with zero extra evidence-pointer
//!   overhead per frame and small wrappers inline via `inst`, retired instructions for
//!   `vec_push_chain_5_abstract` stay within 1–2% (`ZERO_COST_MAX_RATIO_MILLI = 1020`) of the
//!   equivalent C twin and flat direct loop `vec_push_flat_direct`.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::ghost_num::{Int, Nat};
use lang::int::{isize, u8, u64, usize};
use lang::seq::Seq;
use lang::world::World;
use std::alloc::alloc::{Alloc, run_with_mmap_alloc};
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::mem::size_of;
use tools::benches::runner::{ZERO_COST_MAX_RATIO_MILLI, ZeroCostTwinSpec};

// ---- Ghost Specification ----------------------------------------------------------------------------

/// Pure ghost sequence `[0u64, 1u64, ..., (n - 1) as u64]`.
pub open(pub) ghost fn seq_iota_u64(n: usize) -> (s: Seq<u64>)
    ensures s.len() == (n as Nat)
    decreases n
{
    if n == 0usize {
        Seq::empty()
    } else {
        seq_iota_u64(n - 1usize).push((n as u64).wrapping_sub(1u64))
    }
}

/// Pure wrapping sum step over `u64`.
pub open(pub) ghost fn wrap_add_u64(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}

/// Pure wrapping sum of `s: Seq<u64>`.
pub open(pub) ghost fn sum_u64_seq(s: Seq<u64>) -> u64 {
    s.fold(0u64, wrap_add_u64)
}

// ---- 5-Deep `Vec::push` Call Chain Under `with Alloc` -----------------------------------------------

/// Call-chain depth 1: directly appends `x` to `v`.
pub fn push_depth_1(v: &mut Vec<u64>, x: u64) with Alloc
    ensures v.view() == old(v).view().push(x)
{
    v.push(x);
}

/// Call-chain depth 2: forwards `Alloc` capability to `push_depth_1`.
pub fn push_depth_2(v: &mut Vec<u64>, x: u64) with Alloc
    ensures v.view() == old(v).view().push(x)
{
    push_depth_1(v, x);
}

/// Call-chain depth 3: forwards `Alloc` capability to `push_depth_2`.
pub fn push_depth_3(v: &mut Vec<u64>, x: u64) with Alloc
    ensures v.view() == old(v).view().push(x)
{
    push_depth_2(v, x);
}

/// Call-chain depth 4: forwards `Alloc` capability to `push_depth_3`.
pub fn push_depth_4(v: &mut Vec<u64>, x: u64) with Alloc
    ensures v.view() == old(v).view().push(x)
{
    push_depth_3(v, x);
}

/// Call-chain depth 5: forwards `Alloc` capability to `push_depth_4`.
pub fn push_depth_5(v: &mut Vec<u64>, x: u64) with Alloc
    ensures v.view() == old(v).view().push(x)
{
    push_depth_4(v, x);
}

/// Sums all elements of slice `xs: &[u64]` with wrapping addition.
pub fn sum_slice_u64(xs: &[u64]) -> (acc: u64)
    ensures acc == sum_u64_seq(xs.view())
{
    let mut acc: u64 = 0u64;
    for i in 0usize..xs.len()
        invariant acc == sum_u64_seq(xs.view().subrange(0, i as Nat))
    {
        acc = acc.wrapping_add(xs[i]);
    }
    acc
}

// ---- Certified Zero-Cost Pair: 5-Deep Effect Chain vs Flat Direct Loop ------------------------------

/// Abstract twin: pushes `0..n` through the 5-deep `Alloc` call chain and returns the wrapping sum.
///
/// Certified zero-cost target paired with `vec_push_flat_direct` (`[bench::effect_vec_push_chain]`).
pub fn vec_push_chain_5_abstract(n: usize) -> (sum: u64) with Alloc
    requires n <= 1_000_000usize
    ensures sum == sum_u64_seq(seq_iota_u64(n))
{
    let mut v = Vec::<u64>::new();
    for i in 0usize..n
        invariant v.len() == i
        invariant v.view() == seq_iota_u64(i)
    {
        push_depth_5(&mut v, i as u64);
    }
    sum_slice_u64(v.as_slice())
}

/// Hand-written flat twin: pushes `0..n` directly via `Vec::push` with zero intermediate frames.
pub fn vec_push_flat_direct(n: usize) -> (sum: u64) with Alloc
    requires n <= 1_000_000usize
    ensures sum == sum_u64_seq(seq_iota_u64(n))
{
    let mut v = Vec::<u64>::new();
    for i in 0usize..n
        invariant v.len() == i
        invariant v.view() == seq_iota_u64(i)
    {
        v.push(i as u64);
    }
    sum_slice_u64(v.as_slice())
}

/// Installs `std`'s static `mmap` `Alloc` handler around the 5-deep chain benchmark.
pub fn run_chain_5_under_static_alloc(n: usize) -> (sum: u64) with World
    requires n <= 1_000_000usize
    ensures true
{
    run_with_mmap_alloc(|| vec_push_chain_5_abstract(n))
}

/// Canonical `ZeroCostTwinSpec` registered with `tools::benches::runner` for
/// `[bench::effect_vec_push_chain]` (strictly within 2% = `1020` milli-ratio vs C).
pub fn zero_cost_twin_spec() -> (spec: ZeroCostTwinSpec) with Alloc
    ensures !spec.require_code_equiv && spec.max_ratio_milli == ZERO_COST_MAX_RATIO_MILLI
{
    ZeroCostTwinSpec {
        abstract_symbol: String::from_str("vec_push_chain_5_abstract"),
        handwritten_symbol: String::from_str("vec_push_flat_direct"),
        require_code_equiv: false,
        max_ratio_milli: ZERO_COST_MAX_RATIO_MILLI,
    }
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Runs both `vec_push_chain_5_abstract(64)` and `vec_push_flat_direct(64)` and verifies both
/// return `0 + 1 + ... + 63 = 2016`.
pub fn main() -> u8 with Alloc {
    let r_chain = vec_push_chain_5_abstract(64usize);
    let r_flat = vec_push_flat_direct(64usize);
    if r_chain != r_flat || r_chain != 2016u64 {
        return 1u8;
    }
    0u8
}

// ---- Equivalence Laws -------------------------------------------------------------------------------

/// The 5-deep `Vec::push` chain and the flat direct loop return identical sums under every valid
/// `Alloc` handler.
pub law chain_5_equals_flat_direct(n: usize) with Alloc
    requires n <= 1_000_000usize
    ensures vec_push_chain_5_abstract(n) == vec_push_flat_direct(n)
    by crush([vec_push_chain_5_abstract::ensures(n), vec_push_flat_direct::ensures(n)]);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, vec_push_chain_5_abstract::body, vec_push_flat_direct::body, push_depth_5::body, sum_slice_u64::body, push_depth_4::body, push_depth_3::body, push_depth_2::body, push_depth_1::body]);
