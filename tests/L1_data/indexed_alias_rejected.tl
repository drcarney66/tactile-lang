//! An alias of an indexed place is elaborated as a copy, so the write of 7 is lost. It used to
//! pass and exit 1.
#![oracle(rejected)]

pub struct C { pub v: u64, pub w: u64 }

fn main() -> u8 {
    let mut a = [C { v: 1u64, w: 0u64 }, C { v: 2u64, w: 0u64 }];
    {
        let s = &mut a[0usize].v;
        *s = 7u64;
    }
    u8::truncate(a[0usize].v)
}
