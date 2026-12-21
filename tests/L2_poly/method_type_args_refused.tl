#![oracle(rejected)]
//! `w.get()` on a `W<u64>` means `W<u64>::get`, which returns 2. Methods are found by `Type::name`
//! alone, so the proof used `W<u32>::get` and accepted `r == 1`.
pub struct W<T> { v: T }

impl W<u32> {
    pub fn get(&self) -> (r: u32) ensures r == 1u32 { 1u32 }
}
impl W<u64> {
    pub fn get(&self) -> (r: u32) ensures r == 2u32 { 2u32 }
}

pub fn g() -> (r: u32)
    ensures r == 1u32
{
    let w: W<u64> = W { v: 0u64 };
    w.get()
}

pub fn main() -> u8 { if g() == 1u32 { 0u8 } else { 1u8 } }
