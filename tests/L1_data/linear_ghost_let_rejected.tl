//! `let ghost` moves a linear ghost value, so binding one twice is refused.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

fn f(ghost t: Tok) {
    let ghost a = t;
    let ghost b = t;
    ghost {
        eat(a);
        eat(b);
    }
}
pub fn main() -> u8 { 0u8 }
