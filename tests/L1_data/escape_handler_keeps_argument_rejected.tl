//! What an operation's argument borrows may end with the perform, so a handler arm may not put it
//! in a variable it captured.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

pub effect Emit {
    fn emit(x: &[u64]);
}

fn run(n: u64) with Emit {
    for i in 0u64..n {
        let a = [i];
        Emit::emit(&a);
    }
}

fn f(n: u64) -> u64 {
    let start = [0u64];
    let mut out: &[u64] = &start;
    handle run(n) with {
        Emit::emit(x) => {
            out = x;
            resume
        }
    }
    out[0usize]
}

pub fn main() -> u8 { 0u8 }
