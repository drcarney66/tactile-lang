//! No prover walks a ghost `fn` that states nothing, so one holding a false `calc` step is refused.
#![oracle(unproved("an `assert`, `calc` or `induction` in a ghost `fn` is not checked"))]

ghost fn false_step(x: u64) -> u64 {
    calc {
        x;
        == 0u64 by crush;
    }
    x
}

pub fn main() -> u8 { 0u8 }
