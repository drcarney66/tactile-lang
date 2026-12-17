//! L1_data: module-boundary `S::invariant` packing/repacking versus module-private unpacked
//! `S.Raw` helpers, generated `self.invariant()` / `S::invariant::name`, and `View`.
#![oracle(pass)]
#![run(9)]

use lang::int::{u8, u32};

/// Inline child module establishing the module boundary for `BoundedCounter::invariant`.
mod bounded_counter {
    use lang::ghost_num::{Int, Nat};
    use lang::int::u32;
    use std::cmp::View;

    /// Counter whose private fields satisfy named invariants `range` and `limit_ok` at every
    /// module boundary (`pub` / `pub(crate)` items and trait impls).
    pub struct BoundedCounter {
        val: u32,
        limit: u32,
        ghost steps: Nat,
    } invariant range: {
        self.val <= self.limit
    } invariant limit_ok: {
        self.limit > 0u32 && self.limit < u32::MAX
    }

    impl View for BoundedCounter {
        ghost type V = u32;

        ghost fn view(&self) -> u32 {
            self.val
        }
    }

    impl BoundedCounter {
        /// Constructs a packed `BoundedCounter` starting at `0u32`.
        pub fn new(limit: u32) -> (c: BoundedCounter)
            requires limit > 0u32 && limit < u32::MAX
            ensures c.view() == 0u32 && c.cap() == limit && c.steps_taken() == 0
        {
            BoundedCounter { val: 0u32, limit, ghost steps: 0 }
        }

        /// Public reader returning the counter's upper bound (`ensures` keeps `cap` visible).
        pub fn cap(&self) -> (lim: u32)
            ensures lim > 0u32 && lim < u32::MAX
        {
            self.limit
        }

        /// Ghost observer for total ticks taken (body is module-open by default, abstract outside).
        pub ghost fn steps_taken(&self) -> (n: Nat)
            ensures self.view() <= self.cap()
        {
            self.steps
        }

        /// Module-private unpacked helper (`S.Raw`): increments `val` by `1u32`, which temporarily
        /// breaks `BoundedCounter::invariant::range` when `old(self).val == self.limit`!
        fn raw_step_unpacked(&mut self)
            requires self.invariant()
            ensures self.limit == old(self).limit
            ensures self.limit > 0u32 && self.limit < u32::MAX
            ensures (self.val as Int) == (old(self).val as Int) + 1
            ensures self.steps == old(self).steps + 1
        {
            self.val += 1u32;
            ghost self.steps = self.steps + 1;
        }

        /// Module-private unpacked helper (`S.Raw`): wraps `val > limit` back to `0u32`,
        /// re-establishing `self.invariant()`.
        fn raw_wrap_to_invariant(&mut self)
            requires self.limit > 0u32 && self.limit < u32::MAX
            requires (self.val as Int) <= (self.limit as Int) + 1
            ensures self.invariant()
            ensures self.limit == old(self).limit
            ensures self.steps == old(self).steps
            ensures self.val == if old(self).val > self.limit { 0u32 } else { old(self).val }
        {
            if self.val > self.limit {
                self.val = 0u32;
            }
        }

        /// Public module-boundary method: unpacks `S::invariant` on entry, calls private unpacked
        /// helpers across a temporary invariant break, and re-packs `S::invariant` on return.
        pub fn tick(&mut self) -> (v: u32)
            ensures self.cap() == old(self).cap()
            ensures self.steps_taken() == old(self).steps_taken() + 1
            ensures v == self.view()
            ensures self.view() == if old(self).view() == old(self).cap() {
                0u32
            } else {
                old(self).view() + 1u32
            }
        {
            self.raw_step_unpacked();
            self.raw_wrap_to_invariant();
            self.val
        }

        /// Advances the counter `n` times while preserving `BoundedCounter::invariant`.
        pub fn advance_by(&mut self, n: u32) -> (v: u32)
            ensures self.cap() == old(self).cap()
            ensures self.steps_taken() == old(self).steps_taken() + (n as Nat)
            ensures v == self.view()
        {
            let mut left: u32 = n;
            while left > 0u32
                invariant self.invariant()
                invariant self.cap() == old(self).cap()
                invariant self.steps_taken() + (left as Nat) == old(self).steps_taken() + (n as Nat)
                decreases left
            {
                let _ = self.tick();
                left -= 1u32;
            }
            self.val
        }
    }

    /// Module-private law citing the generated labelled invariant predicate `S::invariant::range`.
    law packed_satisfies_range(c: BoundedCounter)
        requires c.invariant()
        ensures BoundedCounter::invariant::range(&c)
        by crush;
}

use bounded_counter::BoundedCounter;

/// Exercises `BoundedCounter` solely through its packed module boundary, returning `9u8`.
pub fn main() -> u8 {
    let mut wrapped: BoundedCounter = BoundedCounter::new(4u32);
    // 6 ticks modulo 5 (0..=4): 0 -> 1 -> 2 -> 3 -> 4 -> 0 -> 1.
    let v1: u32 = wrapped.advance_by(6u32);

    let mut linear: BoundedCounter = BoundedCounter::new(10u32);
    let v2: u32 = linear.advance_by(8u32);

    if v1 == 1u32 && v2 == 8u32 {
        u8::narrow(v1 + v2)
    } else {
        0u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(9)]`.
pub law main_returns_run()
    ensures main() == 9u8
    by eval([
        main::body,
        bounded_counter::BoundedCounter::new::body,
        bounded_counter::BoundedCounter::advance_by::body,
        bounded_counter::BoundedCounter::cap::body,
        bounded_counter::BoundedCounter::tick::body,
    ]);
