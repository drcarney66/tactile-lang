//! `as` through an alias converts as its primitive does.
#![oracle(pass)]

use lang::int::{u32, u64, u8};

type Wide = u64;
type Wider = Wide;

fn widen(x: u8) -> (r: u64)
    requires x == 200u8
    ensures r == 200u64
{
    x as Wider
}

fn through(x: u8) -> (r: u64)
    requires x == 200u8
    ensures r == 200u64
{
    (x as u32) as lang::int::u64
}
