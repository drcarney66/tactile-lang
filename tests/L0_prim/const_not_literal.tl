//! `!` of an unsuffixed literal takes the type its context asks for (in a constant it was lowered
//! as `bool` negation, and the kernel rejected the definition).
#![oracle(pass)]
#![run(0)]

use lang::int::{i8, u8, u16, u32, u64, usize};

const A: u8 = !0;
const B: u64 = !0;
const C: i8 = !0;
const D: u8 = !!7;
const E: u8 = !(1 + 2);
const F: u8 = !0 >> 4;
const G: u16 = !0 & 15;
const H: u32 = !0 - 1;
const I: u8 = !0 / 3;
const J: u8 = !0 % 7;
const K: i8 = !127;
const L: u8 = !1 & 3;
const M: usize = !0;

law unsigned()
    ensures A == 255u8 && B == u64::MAX && D == 7u8 && E == 252u8 && F == 15u8 && G == 15u16
{}

law arithmetic()
    ensures H == 4294967294u32 && I == 85u8 && J == 3u8 && L == 2u8 && M == usize::MAX
{}

law signed()
    ensures C == -1i8 && K == -128i8
{}

pub fn main() -> u8 {
    if A != 255u8 || B != 18446744073709551615u64 || C != -1i8 || D != 7u8 { return 1u8; }
    if E != 252u8 || F != 15u8 || G != 15u16 || H != 4294967294u32 { return 2u8; }
    if I != 85u8 || J != 3u8 || K != -128i8 || L != 2u8 || M != !0usize { return 3u8; }
    0u8
}
