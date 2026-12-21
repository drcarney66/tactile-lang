//! Matching `&mut` closures and generic path calls are accepted.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Bump { fn bump(s: &mut S); fn read(s: &S) -> (r: u64); }
pub struct B;
impl Bump for B {
    fn bump(s: &mut S) { s.n = s.n.wrapping_add(1u64); }
    fn read(s: &S) -> (r: u64) { s.n }
}

pub trait Set { fn set(&mut self); }
impl Set for S { fn set(&mut self) { self.n = self.n.wrapping_add(10u64); } }

fn run<T: Bump>(x: &mut S) -> (r: u64) {
    T::bump(x);
    T::read(x)
}

fn set_all<T: Set>(x: &mut T) { T::set(x); }

fn apply<F: Fn(&mut S)>(x: &mut S, f: F) { f(x); }

fn look<F: Fn(&S) -> u64>(x: &S, f: F) -> u64 { f(x) }

fn call_ref<F: Fn(&mut S)>(x: &mut S, f: &F) { f(x); }

pub fn main() -> u8 {
    let mut a = S { n: 0u64 };
    let k = run::<B>(&mut a);
    set_all(&mut a);
    let g = |q: &mut S| q.n = q.n.wrapping_add(1000u64);
    call_ref(&mut a, &g);
    apply(&mut a, |p| p.n = p.n.wrapping_add(10000u64));
    apply(&mut a, |p: &mut S| p.n = p.n.wrapping_add(100000u64));
    let v = look(&a, |p| p.n);
    let w = look(&mut a, |p| p.n);
    if k == 1u64 && v == 111011u64 && w == 111011u64 { 0u8 } else { 1u8 }
}
