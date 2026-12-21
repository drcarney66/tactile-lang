//! `run` reaches `zztag` through trait dispatch alone. Its array is 2^32 bytes, so MIR lowering
//! drops it, and a dropped generic body was once excused: the back end's refusal of tuple `==`
//! never ran, and `assert e` passed although `e` is false at run time.
#![oracle(rejected)]

use lang::int::{u8, u64, usize};

trait Zz {
    fn zztag(&self) -> u8;
}

struct W<T> {
    t: T,
}

impl<T> Zz for W<T> {
    fn zztag(&self) -> u8 {
        let big = [0u64; 536870912usize];
        let x = (1u64, 2u64);
        let y = (1u64, 3u64);
        let e = x == y;
        assert e;
        if e { 0u8 } else { 1u8 }
    }
}

fn run<X: Zz>(x: &X) -> u8 {
    x.zztag()
}

pub fn main() -> u8 {
    run(&W { t: 0u8 })
}
