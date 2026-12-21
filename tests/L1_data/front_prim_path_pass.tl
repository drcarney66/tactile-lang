//! A primitive's method called by path is the operation, not a call of an undefined symbol.
#![oracle(pass)]
#![run(204)]

use lang::int::{i8, u8, u32, u64};

fn mix(a: u64, b: u64) -> (r: u64)
    requires b != 0u64
{
    let q = u64::wrapping_div(a, b);
    let m = u64::wrapping_rem(a, b);
    let s = u64::wrapping_sub(q, m);
    let l = u64::wrapping_shl(s, 3u32);
    let h = u64::wrapping_shr(l, 1u32);
    let n = u64::wrapping_neg(h);
    u64::saturating_add(n, u64::saturating_sub(a, b))
}

pub fn main() -> (r: u64) {
    let x = 5u32;
    let y = &x;
    let e = u32::eq(y, &x);
    let c = u32::clone(&x);
    let d = u32::copy(y);
    let k = u8::cast_signed(200u8);
    let v = mix(100u64, 7u64);
    if e && u32::eq(&c, &d) { v.wrapping_add(c as u64).wrapping_add(i8::cast_unsigned(k) as u64) } else { 0u64 }
}
