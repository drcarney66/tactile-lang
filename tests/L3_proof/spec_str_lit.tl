//! String literals are unmodelled values, so comparing them proves nothing (they used to be
//! modelled as `true`, so `"ab" == "cd"` held).
#![oracle(unproved("non-decidable eq"))]

pub fn distinct() -> (r: bool)
    ensures r
{
    let a: &str = "ab";
    let b: &str = "cd";
    a == b
}

pub fn main() -> u8 { 0u8 }
