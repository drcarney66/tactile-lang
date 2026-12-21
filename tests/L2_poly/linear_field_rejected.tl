//! Only a `linear` struct or enum may hold a linear value: another would drop it unconsumed.
#![oracle(check_err("linear-field"))]

linear struct Tok { n: u32 }
struct Holder { t: Tok }
pub fn main() -> u8 { 0u8 }
