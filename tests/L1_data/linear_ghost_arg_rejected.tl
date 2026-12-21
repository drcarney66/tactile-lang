//! A ghost argument moves a linear ghost value, so passing it twice is refused.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

fn take(ghost t: Tok) {
    ghost { eat(t); }
}
fn f(ghost t: Tok) {
    take(ghost t);
    take(ghost t);
}
pub fn main() -> u8 { 0u8 }
