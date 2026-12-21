//! `T::val()` under `<T: V>` is the trait's `val` of whatever `T` is, not `struct T`'s inherent one.
#![oracle(unproved("proof failed for law `get_safe_post_0`"))]

pub trait V { fn val() -> u64; }
pub struct T {}
impl T { pub fn val() -> (r: u64) ensures r == 1u64 { 1u64 } }
pub struct S {}
impl V for S { fn val() -> u64 { 2u64 } }

pub fn get<T: V>(out: &mut u64) ensures *out == 1u64 { *out = T::val(); }

pub fn main() -> u8 {
    let mut a = 0u64;
    get::<S>(&mut a);
    u8::truncate(a)
}
