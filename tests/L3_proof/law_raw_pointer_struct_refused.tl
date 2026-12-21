//! A struct holding a pointer to its own type has values.
#![oracle(unproved("proof failed for law `bad`"))]

pub struct Node { pub next: *const Node }

pub law bad(n: Node) ensures forall x: Node { false }
    decreases n
{
    match n {
        Node { next } => { bad(*next); }
    }
}

pub fn main() -> u8 { 0u8 }
