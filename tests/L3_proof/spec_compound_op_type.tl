//! An operator that does not apply to its operand type has no Core0 form. A compound assignment
//! used to be modelled as a plain assignment of its right-hand side, so `r == x` passed.
#![oracle(check_err("t12-invalid-binop-type"))]

pub fn twice(x: bool) -> (r: bool)
    ensures r == x
{
    let mut y = x;
    y += x;
    y
}

pub fn main() -> u8 { 0u8 }
