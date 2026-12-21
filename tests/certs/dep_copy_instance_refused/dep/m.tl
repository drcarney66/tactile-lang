use lang::copy::Copy;
use lang::int::u32;

pub struct W<T> { pub x: T }
impl Copy for W<u32> {}
