//! No step of a `calc` is checked: a law holding a false one is refused, even where its `ensures`
//! follows without it.
#![oracle(unproved("`calc` blocks in a law are not checked"))]

pub law false_step(x: u64)
    ensures x == x
{
    calc {
        x;
        == 0u64 by crush;
    }
}

pub fn main() -> u8 { 0u8 }
