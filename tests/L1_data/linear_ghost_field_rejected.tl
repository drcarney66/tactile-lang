//! Ghost code moves a linear field out of its owner, so it cannot take the field twice.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

linear ghost struct Pair {
    a: Tok,
    b: Tok,
}

ghost fn f(p: Pair) {
    eat(p.a);
    eat(p.a);
    eat(p.b);
}
pub fn main() -> u8 { 0u8 }
