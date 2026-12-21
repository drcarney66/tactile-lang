//! A binder refused inside a `match` arm refuses the whole contract.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u8, u64};
use lang::option::Option;
use std::alloc::vec::Vec;

pub struct Node { pub v: u8, pub kids: Vec<Node> }

pub fn f(x: u8) -> (r: Option<u8>)
    ensures match r { Option::Some(v) => forall t: Node { t.v == v }, Option::None => true }
{
    Option::Some(x)
}

pub fn main() -> u8 { 0u8 }
