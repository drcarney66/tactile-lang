//! Re-pointing a `&` reborrow of a `&mut` parameter once wrote into the caller's value, so the
//! postcondition proved and the caller kept its 3.
#![oracle(unproved("proof failed for law `look_safe_post_0`"))]

use lang::int::{u8, u64};

const B: u64 = 100u64;

fn look(p: &mut u64) -> u64
    ensures *p == 100u64
{
    let mut s: &u64 = &mut *p;
    s = &B;
    *s
}

pub fn main() -> u8 {
    let mut mine = 3u64;
    let _ = look(&mut mine);
    if mine != 100u64 { return 1u8; }
    0u8
}
