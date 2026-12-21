//! `k::<W<W<S>>>()` gave a trait-call cycle a larger type with no argument at all: the
//! function never returned and passed without `div`.
#![oracle(check_err("undeclared-div"))]

use lang::int::{u8, u64};
use lang::option::Option;
pub trait Tr { fn f() -> u64; }
pub struct S;
pub struct W<T> { pub x: T }
impl Tr for S { fn f() -> u64 { 1u64 } }
impl<T: Tr> Tr for W<T> { fn f() -> u64 { k::<W<W<S>>>() } }
pub fn k<V: Tr>() -> u64 { h::<V>(Option::None) }
pub fn h<U: Tr>(p: Option<&W<U>>) -> u64 { U::f() }
pub fn main() -> u8 { u8::truncate(h::<W<W<S>>>(Option::None)) }
