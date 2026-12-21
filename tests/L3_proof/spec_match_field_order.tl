//! A cast of a struct-variant match binding truncates by the type of the field it binds.
#![oracle(unproved("proof failed"))]

use lang::int::{u64, u8};

pub enum E { B { a: u8, b: u64 } }
pub open(pub) ghost fn mk() -> E { E::B { a: 1u8, b: 1000u64 } }

pub law p() ensures { let e = mk(); (match e { E::B { b, a } => a }) as u8 } == 1000u64 by crush([mk]);

pub fn main() -> u8 { 0u8 }
