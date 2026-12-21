//! Ghost code cannot copy a linear value out from behind a reference.
#![oracle(check_err("move-out-of-ref"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

ghost fn f(t: &Tok) {
    eat(*t);
}
pub fn main() -> u8 { 0u8 }
