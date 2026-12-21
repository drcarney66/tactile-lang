//! Two closures passed to one call that both mutably borrow one linear ghost token.
#![oracle(check_err("borrow-conflict"))]

use lang::fnops::FnOnce;
use lang::int::{u8, u64};

linear ghost type Tally;
ghost fn eat(t: Tally) decreases 0u64 { eat(t) }

fn add(n: u64, ghost t: &mut Tally) {}
fn join<F: FnOnce(), G: FnOnce()>(f: F, g: G) { f(); g(); }

fn two(ghost t: Tally) {
    let ghost mut a = t;
    join(|| add(1u64, ghost &mut a), || add(1u64, ghost &mut a));
    ghost { eat(a); }
}

pub fn main() -> u8 { 0u8 }
