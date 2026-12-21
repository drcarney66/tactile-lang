//! The temporaries of a literal were numbered from its expression id, 64 apart: the 65th field of
//! the inner literal took the id holding `a`, so `a` was read from an operand of another block.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64};

struct C { f0: u64, f1: u64, f2: u64, f3: u64, f4: u64, f5: u64, f6: u64, f7: u64, f8: u64, f9: u64, f10: u64, f11: u64, f12: u64, f13: u64, f14: u64, f15: u64, f16: u64, f17: u64, f18: u64, f19: u64, f20: u64, f21: u64, f22: u64, f23: u64, f24: u64, f25: u64, f26: u64, f27: u64, f28: u64, f29: u64, f30: u64, f31: u64, f32: u64, f33: u64, f34: u64, f35: u64, f36: u64, f37: u64, f38: u64, f39: u64, f40: u64, f41: u64, f42: u64, f43: u64, f44: u64, f45: u64, f46: u64, f47: u64, f48: u64, f49: u64, f50: u64, f51: u64, f52: u64, f53: u64, f54: u64, f55: u64, f56: u64, f57: u64, f58: u64, f59: u64, f60: u64, f61: u64, f62: u64, f63: u64, f64: u64, }
struct P { a: u64, c: C }

fn mk(x: u64, flag: bool) -> (r: P)
    requires x < 100u64
    ensures r.a == x + 1
{
    P { a: x + 1u64, c: C { f0: 0u64, f1: 1u64, f2: 2u64, f3: 3u64, f4: 4u64, f5: 5u64, f6: 6u64, f7: 7u64, f8: 8u64, f9: 9u64, f10: 10u64, f11: 11u64, f12: 12u64, f13: 13u64, f14: 14u64, f15: 15u64, f16: 16u64, f17: 17u64, f18: 18u64, f19: 19u64, f20: 20u64, f21: 21u64, f22: 22u64, f23: 23u64, f24: 24u64, f25: 25u64, f26: 26u64, f27: 27u64, f28: 28u64, f29: 29u64, f30: 30u64, f31: 31u64, f32: 32u64, f33: 33u64, f34: 34u64, f35: 35u64, f36: 36u64, f37: 37u64, f38: 38u64, f39: 39u64, f40: 40u64, f41: 41u64, f42: 42u64, f43: 43u64, f44: 44u64, f45: 45u64, f46: 46u64, f47: 47u64, f48: 48u64, f49: 49u64, f50: 50u64, f51: 51u64, f52: 52u64, f53: 53u64, f54: 54u64, f55: 55u64, f56: 56u64, f57: 57u64, f58: 58u64, f59: 59u64, f60: 60u64, f61: 61u64, f62: 62u64, f63: 63u64, f64: if flag { 1u64 } else { 2u64 } } }
}

pub fn main() -> u8 {
    let p = mk(6u64, true);
    if p.a == 7u64 { 0u8 } else { 1u8 }
}
