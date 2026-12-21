//! A closure that moves a captured value goes where `FnOnce` is required: a bound, the standard
//! library's `Option::map`, a method it is forwarded to, or `drop`.
#![oracle(unproved("calling a closure or function value is not supported"))]

use lang::fnops::FnOnce;
use lang::int::{u32, u8};
use lang::option::Option;
use std::mem::drop;

struct Big { n: u32 }

fn take(b: Big) -> u32 { b.n }

fn once<F: FnOnce() -> u32>(f: F) -> u32 { f() }

struct S {}

impl S {
    fn run<F: FnOnce() -> u32>(&self, f: F) -> u32 { f() }
}

fn forward<F: FnOnce() -> u32>(s: &S, f: F) -> u32 { s.run(f) }

fn unused<F: FnOnce() -> u32>(f: F) {
    drop(f);
}

fn main() -> u8 {
    let a = Big { n: 1u32 };
    let b = Big { n: 2u32 };
    let c = Big { n: 3u32 };
    let d = Big { n: 4u32 };
    let s = S {};
    let x = once(move || take(a));
    let y = forward(&s, move || take(b));
    let z = Option::Some(1u32).map(move |k| take(c));
    let g = move || take(d);
    let w = g();
    unused(move || x);
    0u8
}
