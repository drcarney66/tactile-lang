//! Constants evaluate at their width, as x86_64 computes them, in contracts, exec code and at run
//! time: complement, signed shifts, division and remainder, wrapping and sign casts.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u16, u32, i8, i16};

const A: u8 = !0u8;
const C: i8 = -5i8;
const D: i8 = 3i8;
const W: i8 = 127i8.wrapping_add(1i8);

fn not_a() -> (r: u8)
    ensures r == 255u8
{
    A
}

fn not_c() -> (r: i8)
    ensures r == 4i8 && r == !C
{
    !C
}

fn neg_c() -> (r: i8)
    ensures r == 5i8
{
    -C
}

fn add() -> (r: i8)
    ensures r == -2i8
{
    C + D
}

fn div() -> (r: i8)
    ensures r == -1i8
{
    C / D
}

fn rem() -> (r: i8)
    ensures r == -2i8
{
    C % D
}

fn shl() -> (r: i8)
    ensures r == -10i8 && r == C << 1u32
{
    C << 1u32
}

fn shr() -> (r: i8)
    ensures r == -3i8 && r == C >> 1u32
{
    C >> 1u32
}

fn xor() -> (r: i8)
    ensures r == -8i8
{
    C ^ D
}

fn pick() -> (r: i8)
    ensures r == 3i8
{
    if C < D { D } else { C }
}

fn bits() -> (r: u8)
    ensures r == 251u8 && r == C.cast_unsigned()
{
    C.cast_unsigned()
}

fn wide() -> (r: i16)
    ensures r == -5i16
{
    C as i16
}

fn wrapped() -> (r: i8)
    ensures r == -128i8 && r == W && r == i8::MIN
{
    W
}

pub fn main() -> u8 {
    if not_a() != 255u8 || not_c() != 4i8 || neg_c() != 5i8 { return 1u8; }
    if add() != -2i8 || div() != -1i8 || rem() != -2i8 { return 2u8; }
    if shl() != -10i8 || shr() != -3i8 || xor() != -8i8 { return 3u8; }
    if pick() != 3i8 || bits() != 251u8 || wide() != -5i16 || wrapped() != i8::MIN { return 4u8; }
    0u8
}
