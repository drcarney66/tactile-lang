//! Closures that write what they capture go where the write is tracked: called, `let`-bound,
//! passed as `FnMut` or `FnOnce` (also through `&mut`), or kept by an `FnMut` parameter. Two
//! closures may write different variables and read the same one.
#![oracle(unproved("calling a closure or function value is not supported"))]

use lang::fnops::{Fn, FnMut, FnOnce};
use lang::int::{u8, u64};

fn call_mut<effect E, F: FnMut() with E>(mut f: F) with E { f(); }
fn call_once<effect E, F: FnOnce() with E>(f: F) with E { f(); }
fn forward<effect E, G: FnMut() with E>(g: G) with E { call_mut(g); }
fn join<effect E, F: FnOnce() with E, G: FnOnce() with E>(f: F, g: G) with E { f(); g(); }

struct Holder<F> { f: F }
impl<effect E, F: FnMut() with E> Holder<F> {
    fn new(f: F) -> Holder<F> { Holder { f } }
    fn run(&mut self) with E { (self.f)(); }
}

pub fn main() -> u8 with trap {
    let mut n = 0u64;
    call_mut(|| n += 1u64);
    call_once(|| n += 1u64);
    forward(|| n += 1u64);
    let mut g = || n += 1u64;
    g();
    call_mut(&mut g);
    let mut h = Holder::new(|| n += 1u64);
    h.run();
    let mut a = 0u64;
    let mut b = 0u64;
    let k = 3u64;
    join(|| a += k, || b += k);
    join(|| { let x = n; }, || { let y = n; });
    u8::truncate(a + b)
}
