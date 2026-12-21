//! A method receiver and an argument that reaches back into it.
#![oracle(check_err("aliased-mut-borrows"))]

use lang::int::u32;

pub struct C { pub n: u32, pub m: u32 }

impl C {
    fn wr(&mut self, b: &mut u32) -> (out: u32)
        requires *b == 1u32
        ensures out == 1u32
    {
        self.n = 5u32;
        *b
    }
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    let w = &mut *c;
    w.n = 1u32;
    w.wr(&mut c.n)
}
