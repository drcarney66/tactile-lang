//! verified 9-arg execution + zero-fake-cert litmus (exit 99, cert_funs=0/2).
use lang::int::{u8, u64};

fn pick9(
    _a: u64, _b: u64, _c: u64, _d: u64,
    _e: u64, _f: u64, _g: u64, _h: u64,
    i: u64,
) -> (r: u64)
    ensures r == i
{
    i
}

pub fn main() -> (r: u8)
    ensures r == 99u8
{
    let v = pick9(1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64, 99u64);
    u8::truncate(v)
}
