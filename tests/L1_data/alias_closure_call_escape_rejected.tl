//! A method may not return a reference to its local through a closure value.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct W { pub k: u64 }

impl W {
    pub fn pick(&self) -> &C {
        let local = C { n: self.k };
        let g = || &local;
        g()
    }
}

pub fn main() -> u8 {
    0u8
}
