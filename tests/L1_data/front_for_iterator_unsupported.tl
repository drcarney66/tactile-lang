//! A `for` loop over a custom iterator has no Core0 form and is rejected. It was modelled as a
//! loop of zero iterations, which proved this false contract.
#![oracle(unproved("`for` over something other than a range"))]

use lang::int::u64;
use lang::iter::Iterator;
use lang::option::Option;
use lang::seq::Seq;

pub struct Countdown {
    pub n: u64,
}

impl Iterator for Countdown {
    type Item = u64;

    ghost fn seen(&self) -> Seq<u64> { Seq::empty() }

    ghost fn remaining(&self) -> Seq<u64> { Seq::empty() }

    // Restated as every `impl` must, so that the `for` below is what refuses this unit.
    fn next(&mut self) -> (r: Option<u64>)
        ensures match r {
            Option::Some(x) => old(self).remaining().len() > 0 && x == old(self).remaining()[0]
                && self.seen() == old(self).seen().push(x) && self.remaining() == old(self).remaining()[1..],
            Option::None => old(self).remaining().len() == 0 && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.n == 0u64 {
            Option::None
        } else {
            self.n = self.n - 1u64;
            Option::Some(self.n)
        }
    }
}

fn mk() -> Countdown {
    Countdown { n: 3u64 }
}

fn count() -> (r: u64)
    ensures r == 0u64
{
    let mut r = 0u64;
    for x in mk()
        invariant r == 0u64
    {
        r = 7u64;
    }
    r
}

fn main() -> (r: u64)
    ensures r == 0u64
{
    count()
}
