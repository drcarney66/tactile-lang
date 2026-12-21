//! A method call in a law's proof applies no lemma, so a `law` it names cannot be checked.
#![oracle(unproved("the `requires` of `small` is not checked"))]

use lang::int::{u8, u64};

struct W { x: u64 }

impl W {
    law small(self)
        requires self.x < 10u64
        ensures self.x == self.x
    { }
}

law uses(w: W)
    ensures w == w
{
    w.small();
}

pub fn main() -> u8 { 0u8 }
