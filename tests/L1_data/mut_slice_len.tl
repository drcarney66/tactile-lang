//! L1_data: second-class `&mut [T]` intrinsic length preservation, `IndexMut::update` place sugar
//! (`xs[i] = e`, `xs[i] += d`, `&mut xs[a..b]` call args, `xs[a..b].swap(..)`), `split_at_mut`,
//! and `update_slice`.
#![oracle(pass)]
#![run(30)]

use lang::ghost_num::Int;
use lang::int::{u8, u32, usize};

/// Fills every element of a second-class `&mut [u32]` with `val`, preserving slice length.
pub fn fill_const(xs: &mut [u32], val: u32)
    ensures xs.len() == old(xs).len()
    ensures forall i in 0usize..xs.len() { xs[i] == val }
{
    for i in 0usize..xs.len()
        invariant xs.len() == old(xs).len()
        invariant forall j in 0usize..i { xs[j] == val }
    {
        xs[i] = val;
    }
}

/// Adds `delta` in place to every element of `xs` via compound index assignment `xs[i] += delta`.
pub fn add_in_place(xs: &mut [u32], delta: u32)
    requires forall i in 0usize..xs.len() { (xs[i] as Int) + (delta as Int) <= (u32::MAX as Int) }
    ensures xs.len() == old(xs).len()
    ensures forall i in 0usize..xs.len() { xs[i] == old(xs)[i] + delta }
{
    for i in 0usize..xs.len()
        invariant xs.len() == old(xs).len()
        invariant forall j in 0usize..i { xs[j] == old(xs)[j] + delta }
        invariant forall j in i..xs.len() { xs[j] == old(xs)[j] }
    {
        xs[i] += delta;
    }
}

/// Applies index assignment, mutable sub-slice call-arg sugar (`&mut xs[1..4]`), sub-slice `swap`,
/// and closure-scoped `split_at_mut` to a 5-element `&mut [u32]`, preserving length `5usize`.
pub fn transform_five(xs: &mut [u32])
    requires xs.len() == 5usize
    ensures xs.len() == 5usize
    ensures xs[0usize] == 5u32
        && xs[1usize] == 4u32
        && xs[2usize] == 6u32
        && xs[3usize] == 4u32
        && xs[4usize] == 11u32
{
    xs[0usize] = 6u32;
    xs[4usize] = 8u32;
    // `&mut xs[1..4]` desugars via `IndexMut::update` on `Range<usize>`.
    fill_const(&mut xs[1usize..4usize], 4u32);
    // Now xs == [6, 4, 4, 4, 8]. Swap indices 0 and 2 of the prefix [0..3] -> [4, 4, 6, 4, 8].
    xs[0usize..3usize].swap(0usize, 2usize);
    // Closure-scoped mutable split preserves both sub-slice lengths intrinsically.
    xs.split_at_mut(
        2usize,
        |lo: &mut [u32], hi: &mut [u32]| -> ()
            requires lo.len() == 2usize && hi.len() == 3usize
            requires lo[0usize] == 4u32 && lo[1usize] == 4u32
            requires hi[0usize] == 6u32 && hi[1usize] == 4u32 && hi[2usize] == 8u32
            ensures lo.len() == 2usize && hi.len() == 3usize
            ensures lo[0usize] == 5u32 && lo[1usize] == 4u32
            ensures hi[0usize] == 6u32 && hi[1usize] == 4u32 && hi[2usize] == 11u32
        {
            add_in_place(&mut lo[0usize..1usize], 1u32);
            hi[2usize] += 3u32;
        },
    );
}

/// Sums a slice of bounded `u32` elements.
pub fn sum_small(xs: &[u32]) -> (total: u32)
    requires xs.len() <= 16usize
    requires forall i in 0usize..xs.len() { xs[i] <= 100u32 }
    ensures total <= 1600u32
{
    let mut acc: u32 = 0u32;
    for i in 0usize..xs.len()
        invariant (acc as Int) <= (i as Int) * 100
    {
        acc += xs[i];
    }
    acc
}

/// Exercises second-class `&mut [u32]` operations on a stack array via `update_slice`, returning `30u8`.
pub fn main() -> u8 {
    let mut arr: [u32; 5usize] = [1u32, 2u32, 3u32, 4u32, 5u32];
    arr.update_slice(
        |s: &mut [u32]| -> ()
            requires s.len() == 5usize
            ensures s.len() == 5usize
            ensures s[0usize] == 5u32
                && s[1usize] == 4u32
                && s[2usize] == 6u32
                && s[3usize] == 4u32
                && s[4usize] == 11u32
        {
            transform_five(s);
        },
    );
    let total: u32 = sum_small(arr.as_slice());

    // [5, 4, 6, 4, 11] sums to 30.
    if arr.len() == 5usize && total == 30u32 {
        u8::narrow(total)
    } else {
        1u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(30)]`.
pub law main_returns_run()
    ensures main() == 30u8
    by eval([main::body, transform_five::body, sum_small::body, fill_const::body, add_in_place::body]);
