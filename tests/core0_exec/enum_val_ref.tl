//! known-answer execution test: enum by value & `&Enum` match + payload deref (exit 200).
use lang::int::{u8, u64};

pub enum Op {
    Add(u64),
    Mul(u64),
    Neg,
}

fn eval_ref(o: &Op, v: u64) -> u64 {
    match o {
        Op::Add(k) => v + *k,
        Op::Mul(k) => v * *k,
        Op::Neg => 100u64 - v,
    }
}

fn tag_val(o: Op) -> u64 {
    match o {
        Op::Add(_) => 1u64,
        Op::Mul(_) => 2u64,
        Op::Neg => 3u64,
    }
}

pub fn main() -> u8 {
    let a = Op::Add(5u64);
    let b = Op::Mul(7u64);
    let c = Op::Neg;
    // eval_ref(&b, 15) = 105; eval_ref(&a, 10) = 15; eval_ref(&c, 26) = 74; tag_val(a)+tag_val(b)+tag_val(c) = 6
    // 105 + 15 + 74 + 6 = 200
    let total = eval_ref(&b, 15u64) + eval_ref(&a, 10u64) + eval_ref(&c, 26u64)
        + tag_val(a) + tag_val(b) + tag_val(c);
    u8::truncate(total)
}
