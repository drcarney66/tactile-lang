//! Splitting a linear ghost value consumes it: it cannot be split twice.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }
ghost fn split(t: Tok) -> (Tok, Tok) decreases 0u64 { split(t) }

fn f(ghost t: Tok) {
    let ghost (a, b) = split(t);
    let ghost (c, d) = split(t);
    ghost {
        eat(a);
        eat(b);
        eat(c);
        eat(d);
    }
}
pub fn main() -> u8 { 0u8 }
