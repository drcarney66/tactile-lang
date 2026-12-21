//! Linear ghost values consumed exactly once on every path: in both branches, and by a closure
//! called once.
#![oracle(pass)]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

fn branches(c: bool, ghost t: Tok) {
    if c {
        ghost { eat(t); }
    } else {
        ghost { eat(t); }
    }
}

fn once(ghost t: Tok) {
    let ghost g = || eat(t);
    ghost { g(); }
}

pub fn main() -> u8 { 0u8 }
