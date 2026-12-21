//! Trait arguments that bounds, `where` clauses, defaults, supertraits, associated type bounds and
//! `impl` conditions write agree.
#![oracle(pass)]

use lang::int::{u32, u8};
use lang::bool::bool;

struct Tok { n: u32 }

trait Eat<T> { fn eat(&self, t: T) -> u32; }

struct S;

impl<T> Eat<T> for S { fn eat(&self, t: T) -> u32 { 0u32 } }

fn use_eat<X: Eat<Tok>>(x: &X) -> u32 { x.eat(Tok { n: 1u32 }) }

fn use_where<X>(x: &X) -> u32 where X: Eat<u32> { x.eat(1u32) }

trait Feeds<T>: Eat<T> {}
impl Feeds<u32> for S {}

fn via_super<X: Feeds<u32>>(x: &X) -> u32 { use_where(x) }

trait Same<Rhs = Self> { fn same(&self, r: &Rhs) -> bool; }
impl Same for Tok { fn same(&self, r: &Tok) -> bool { self.n == r.n } }
fn use_same<X: Same>(a: &X, b: &X) -> bool { a.same(b) }
fn use_same_explicit<X: Same<X>>(a: &X, b: &X) -> bool { use_same(a, b) }

trait Source { type Item: Same<Self::Item>; fn get(&self) -> Self::Item; }
impl Source for S { type Item = Tok; fn get(&self) -> Tok { Tok { n: 2u32 } } }
fn use_source<X: Source>(x: &X) -> bool { let a = x.get(); let b = x.get(); use_same(&a, &b) }

struct Wrap<T> { t: T }
impl<T: Eat<u32>> Eat<bool> for Wrap<T> { fn eat(&self, b: bool) -> u32 { self.t.eat(2u32) } }
fn use_bool<X: Eat<bool>>(x: &X) -> u32 { x.eat(true) }

trait Pair<A, B = A>: Eat<A> + Eat<B> {}
impl Pair<u32> for S {}
fn use_pair<X: Pair<u32>>(x: &X) -> u32 { use_where(x) }

fn main() -> u8 {
    let s = S;
    let a = use_eat(&s);
    let b = use_where(&s);
    let c = via_super(&s);
    let t = Tok { n: 3u32 };
    let d = use_same_explicit(&t, &t);
    let e = use_source(&s);
    let w: Wrap<S> = Wrap { t: S };
    let f = use_bool(&w);
    let g = use_pair(&s);
    0u8
}
