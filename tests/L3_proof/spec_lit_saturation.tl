//! H11: integer literals above `u64::MAX` keep their exact value in specifications (they used to
//! saturate to `u64::MAX`, which made this false equation provable).
#![oracle(unproved("proof failed for law `lit_saturation`"))]

pub law lit_saturation() ensures 340282366920938463463374607431768211455 == 18446744073709551615 by decide;

pub fn main() -> u8 { 0u8 }
