//! x86_64 execution test: `lang` `Option` and `Result` passed, returned and matched.
//! expect: 0
use lang::int::{u8, u64};
use lang::option::Option;
use lang::result::Result;
fn half(x: u64) -> Option<u64> { if x % 2u64 == 0u64 { Option::Some(x / 2u64) } else { Option::None } }
fn quarter(x: u64) -> Option<u64> {
    match half(x) { Option::Some(h) => half(h), Option::None => Option::None }
}
fn chk(x: u64) -> Result<u64, u8> { if x > 10u64 { Result::Err(7u8) } else { Result::Ok(x) } }
fn or0(o: Option<u64>) -> u64 { match o { Option::Some(v) => v, Option::None => 0u64 } }
pub fn main() -> u8 {
    if or0(quarter(12u64)) != 3u64 { return 1u8; }
    if or0(quarter(6u64)) != 0u64 { return 2u8; }
    let a = match chk(3u64) { Result::Ok(v) => v, Result::Err(e) => e as u64 };
    let b = match chk(30u64) { Result::Ok(v) => v, Result::Err(e) => e as u64 };
    if a != 3u64 { return 3u8; }
    if b != 7u64 { return 4u8; }
    if let Option::Some(v) = half(8u64) { if v != 4u64 { return 5u8; } } else { return 6u8; }
    let Option::Some(w) = half(10u64) else { return 7u8 };
    if w != 5u64 { return 8u8; }
    0u8
}
