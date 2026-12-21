#![oracle(unproved("nothing checks it"))]
//! H1: nothing checks an implementation against a trait member contract, so one over a kernel
//! spec must not pass (this implementation returns the larger argument).

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub trait Pick {
    fn pick(a: u64, b: u64) -> (r: u64)
        ensures r == spec_min2(a, b);
}

pub struct S;

impl Pick for S {
    fn pick(a: u64, b: u64) -> (r: u64) {
        if a < b {
            b
        } else {
            a
        }
    }
}
