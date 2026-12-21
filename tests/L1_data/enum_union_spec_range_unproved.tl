//! A specification reading a union slot first must not give the value another variant's range.
#![oracle(unproved("proof failed for law `f_safe_assert_0`"))]
use lang::int::{u8, u64, usize};

pub struct Small { pub a: u8, pub b: u64 }
pub struct Wide { pub x: u64 }
pub enum E { A(Small), B(Wide) }
pub struct H { pub e: E, pub k: u64 }

fn f(h: H) -> u64
    requires match h.e { E::A(_) => true, E::B(w) => w.x <= 0xffffffffffffffffu64 }
{
    match h.e {
        E::A(_) => 0u64,
        E::B(w) => {
            let v = w.x;
            assert(v <= 255u64);
            v
        }
    }
}

pub fn main() -> u8 {
    let r = f(H { e: E::B(Wide { x: 2000u64 }), k: 0u64 });
    if r == 2000u64 { return 0u8; }
    1u8
}
