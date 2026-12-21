//! A `&mut self` method may not keep a borrow of its argument: its caller would not see it.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::u64;

pub struct C { pub n: u64 }
pub struct H<'a> { pub p: &'a C }

impl<'a> H<'a> {
    pub fn put(&mut self, v: &'a C)
        ensures self.p == v
    {
        self.p = v;
    }
}

pub fn f() -> (r: u64)
    ensures r == 5u64
{
    let mut x = C { n: 5u64 };
    let y = C { n: 0u64 };
    let mut h = H { p: &y };
    h.put(&x);
    x.n = 7u64;
    h.p.n
}
