//! A closure that consumes a linear ghost value may be called only once, so it cannot go where
//! `Fn` is required.
#![oracle(check_err("fn-once"))]

use lang::fnops::Fn;
use lang::int::u8;

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

fn run<F: Fn()>(f: F) { f(); }

fn f(ghost t: Tok) {
    run(|| { ghost eat(t); });
}

pub fn main() -> u8 { 0u8 }
