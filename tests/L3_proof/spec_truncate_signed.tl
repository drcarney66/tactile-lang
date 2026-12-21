//! H12: `u32::truncate` of a signed value sign-extends, as the compiled code does. The verifier
//! used to zero-extend and pass `r == 200` while the executable returns 4294967240.
#![oracle(unproved("unable to synthesize"))]

use lang::int::{u32, u8};

pub fn sign_lost() -> (r: u32)
    ensures r == 200u32
{
    let y: i8 = 200u8.cast_signed();
    u32::truncate(y)
}

pub fn main() -> u8 { 0u8 }
