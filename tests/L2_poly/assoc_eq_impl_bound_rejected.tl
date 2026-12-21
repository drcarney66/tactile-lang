//! An `impl<T: Copy, I: Peek<Item = &T>>` fixes `T` only by the associated type: its bound is
//! checked against what `Item` is.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::copy::Copy;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

trait Peek { type Item; fn peek(&self) -> Self::Item; }

linear struct Holder { t: Tok }
impl Peek for Holder {
    type Item = &Tok;
    fn peek(&self) -> &Tok { &self.t }
}

struct Dup<I: ?Discard> { n: u32 }

impl<T: Copy, I: Peek<Item = &T> + ?Discard> Dup<I> {
    fn both(&self, i: &I) -> (T, T) {
        let r = i.peek();
        (*r, *r)
    }
}

fn main() -> u8 {
    let h = Holder { t: Tok { n: 1u32 } };
    let d: Dup<Holder> = Dup { n: 0u32 };
    let (a, b) = d.both(&h);
    let x = eat(a);
    let y = eat(b);
    let Holder { t } = h;
    let z = eat(t);
    0u8
}
