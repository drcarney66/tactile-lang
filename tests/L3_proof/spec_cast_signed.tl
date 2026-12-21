//! `cast_signed` reinterprets the bits as a two's complement value.
#![oracle(unproved("proof failed for law `signed_255`"))]

use lang::int::{u8, i8};

pub law signed_255() ensures 255u8.cast_signed() == 255 by decide;

pub fn main() -> u8 { 0u8 }
