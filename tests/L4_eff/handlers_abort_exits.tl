//! L4_eff: `ctl` abort handlers, `exits` postconditions, and module-boundary `&mut` struct
//! invariant repacking on abort.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::fail::Fail;
use lang::ghost_num::Int;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::effect::{Budget, with_budget};

/// Bounded account ledger whose invariant is unpacked on entry to module-visible items and
/// re-packed on both normal returns and `ctl` abort exits.
pub struct Ledger {
    balance: u64,
    limit: u64,
    ops: usize,
} invariant {
    self.balance <= self.limit
}

impl Copy for Ledger {
    open(pub) fn copy(&self) -> (r: Ledger)
        ensures r == *self
    {
        Ledger { balance: self.balance, limit: self.limit, ops: self.ops }
    }
}

impl Eq for Ledger {
    open(pub) fn eq(&self, other: &Ledger) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.balance == other.balance && self.limit == other.limit && self.ops == other.ops
    }
    law eq_spec(a, b) by crush([Ledger::eq]);
}

impl Ledger {
    /// Creates an empty ledger with cap `limit`.
    pub fn new(limit: u64) -> (acct: Ledger)
        ensures acct.balance() == 0u64 && acct.limit() == limit && acct.ops() == 0usize
    {
        Ledger { balance: 0u64, limit, ops: 0usize }
    }

    /// Current debited balance (`<= self.limit()`).
    pub fn balance(&self) -> (b: u64)
        ensures b <= self.limit()
    {
        self.balance
    }

    /// Configured balance ceiling.
    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// Number of debits applied so far.
    pub fn ops(&self) -> usize {
        self.ops
    }

    /// Applies one debit or aborts via `Fail<u8>` without violating `Ledger::invariant`.
    pub fn apply_one(&mut self, amt: u64) with Fail<u8>
        requires self.ops() < usize::MAX
        ensures self.limit() == old(self).limit()
        ensures self.balance() == old(self).balance() + amt
        ensures self.ops() == old(self).ops() + 1usize
        exits unchanged: self.limit() == old(self).limit()
            && self.balance() == old(self).balance()
            && self.ops() == old(self).ops()
    {
        if amt > (self.limit - self.balance) {
            Fail::fail(1u8);
        }
        self.balance += amt;
        self.ops += 1usize;
    }
}

/// Applies every debit in `amts` under both `Fail<u8>` and cooperative `Budget`, preserving
/// `Ledger::invariant` and monotonic `exits` bounds across both abort paths.
pub fn debit_batch(acct: &mut Ledger, amts: &[u64]) -> (total: u64) with Fail<u8> + Budget
    requires (acct.ops() as Int) + (amts.len() as Int) <= (usize::MAX as Int)
    ensures acct.limit() == old(acct).limit()
    ensures acct.balance() == old(acct).balance() + total
    ensures acct.ops() == old(acct).ops() + amts.len()
    exits mono: acct.limit() == old(acct).limit()
        && acct.balance() >= old(acct).balance()
        && acct.balance() <= acct.limit()
        && acct.ops() >= old(acct).ops()
{
    let mut total: u64 = 0u64;
    for i in 0usize..amts.len()
        invariant acct.limit() == old(acct).limit()
        invariant acct.balance() == old(acct).balance() + total
        invariant acct.ops() == old(acct).ops() + i
        invariant acct.balance() <= acct.limit()
    {
        Budget::tick();
        let amt = amts[i];
        acct.apply_one(amt);
        total += amt;
    }
    total
}

/// Runs `debit_batch` inside nested `Budget` and `Fail<u8>` handlers, returning the outcome and
/// final ledger balance (which remains bounded by `limit` even when either `ctl` effect exits).
pub fn run_debited(
    limit: u64,
    budget: u64,
    amts: &[u64],
) -> (res: (Result<Option<u64>, u8>, u64))
    ensures res.1 <= limit
{
    let mut acct = Ledger::new(limit);
    let outcome = handle Result::Ok(with_budget(budget, || debit_batch(&mut acct, amts))) with {
        Fail::fail(code) => Result::Err(code),
    };
    (outcome, acct.balance())
}

/// Even when `Fail<u8>` or `Budget` aborts mid-batch, `run_debited` returns a balance `<= limit`.
pub law abort_preserves_ledger_bound(limit: u64, budget: u64, amts: &[u64])
    ensures run_debited(limit, budget, amts).1 <= limit
    by crush([run_debited::ensures(limit, budget, amts)]);

/// Exercises normal completion, `Budget` exhaustion abort, and `Fail<u8>` over-limit abort.
pub fn main() -> u8 {
    let ok_amts: [u64; 3usize] = [10u64, 20u64, 15u64];
    let (r_ok, bal_ok) = run_debited(50u64, 5u64, ok_amts.as_slice());
    let ok_good = match r_ok {
        Result::Ok(Option::Some(sum)) => sum == 45u64 && bal_ok == 45u64,
        _ => false,
    };

    let (r_budget, bal_budget) = run_debited(50u64, 2u64, ok_amts.as_slice());
    let budget_good = match r_budget {
        Result::Ok(Option::None) => bal_budget == 30u64,
        _ => false,
    };

    let over_amts: [u64; 3usize] = [20u64, 40u64, 5u64];
    let (r_fail, bal_fail) = run_debited(50u64, 5u64, over_amts.as_slice());
    let fail_good = match r_fail {
        Result::Err(err_code) => err_code == 1u8 && bal_fail == 20u64,
        _ => false,
    };

    if ok_good && budget_good && fail_good {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body, run_debited::body, Ledger::new::body, Ledger::balance::body, Ledger::limit::body, debit_batch::body, Ledger::ops::body, Ledger::apply_one::body]);
