//! Appending a slice onto `&mut Vec<u32>` using `++` and prefix slicing `[..i]`.
//!
//! Demonstrates:
//! - second-class `&mut Vec<u32>` copy-in/copy-out borrowing with `old(dst)` in contracts and
//!   loop invariants;
//! - sequence concatenation `++` and prefix slice notation `src.view()[..i]` in specifications;
//! - an erased `assert .. by Seq::take_succ;` step linking `src.view()[..i + 1]` to `push`.

use lang::int::{u8, u32, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::slice;

/// Appends every element of `src` onto the back of `dst` in order.
pub fn push_all(dst: &mut Vec<u32>, src: &[u32]) with Alloc
    ensures dst.view() == old(dst).view() ++ src.view()
{
    for i in 0usize..src.len()
        invariant dst.view() == old(dst).view() ++ src.view()[..i]
    {
        assert src.view()[..i + 1] == src.view()[..i].push(src[i]) by Seq::take_succ;
        dst.push(src[i]);
    }
}

/// Exercises `push_all` starting from a non-empty `Vec<u32>`.
pub fn main() -> u8 with Alloc {
    let mut dst: Vec<u32> = Vec::new();
    dst.push(1u32);
    dst.push(2u32);
    let extra = [3u32, 4u32, 5u32];
    push_all(&mut dst, &extra);
    if dst.len() == 5usize && dst[0usize] == 1u32 && dst[2usize] == 3u32 && dst[4usize] == 5u32 {
        0u8
    } else {
        1u8
    }
}
