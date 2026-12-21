//! Elaboration never calls destructors, so `g`'s write of 7 is missing from Core0 and from
//! the object. It used to pass and exit 3.
#![oracle(rejected)]

use lang::drop::Drop;

pub struct Guard<'a> { pub flag: &'a mut u64 }

impl<'a> Drop for Guard<'a> {
    fn drop(self) { *self.flag = 7u64; }
}

fn main() -> u8 {
    let mut x = 3u64;
    {
        let _g = Guard { flag: &mut x };
    }
    u8::truncate(x)
}
