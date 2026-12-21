//! A closure that consumes a linear ghost value it captured can be called only once.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

fn f(ghost t: Tok) {
    let ghost g = || eat(t);
    ghost {
        g();
        g();
    }
}
pub fn main() -> u8 { 0u8 }
