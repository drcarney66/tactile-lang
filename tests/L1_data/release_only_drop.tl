//! Skipping these changes nothing: a destructor that only lets `self`'s fields go (it just
//! leaks) and a `defer` with only ghost code.
#![oracle(pass)]
#![run(5)]

use lang::drop::Drop;

pub struct Pair { pub a: u64, pub b: u64 }

impl Drop for Pair {
    fn drop(self) {
        let Pair { a, b } = self;
        let _ = (a, b);
    }
}

fn main() -> u8 {
    let p = Pair { a: 2u64, b: 3u64 };
    let n = u8::truncate(p.a) + u8::truncate(p.b);
    {
        defer { ghost 0u64; }
    }
    n
}
