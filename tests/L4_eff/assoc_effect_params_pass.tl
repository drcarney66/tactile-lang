//! Rows naming each type parameter's own effect: methods, free and associated functions.
#![oracle(pass)]

use lang::int::u8;

pub trait Act {
    effect E;
    fn act() with Self::E;
    fn me(&self) with Self::E;
}

pub struct Quiet {}
impl Act for Quiet {
    effect E = ();
    fn act() {}
    fn me(&self) {}
}

impl Act for u8 {
    effect E = ();
    fn act() {}
    fn me(&self) {}
}

pub struct H<T> { pub t: T }

impl<T: Act> H<T> {
    pub fn run(&self) with T::E {
        T::act();
        self.t.me()
    }
}

fn inner<V: Act>(v: &V) with V::E { v.me() }

fn outer<T: Act, U: Act>(t: &T, u: &U) with T::E + U::E {
    inner(u);
    inner::<T>(t)
}

fn quiet() {
    let h = H { t: 0u8 };
    h.run();
    outer(&Quiet {}, &Quiet {})
}

pub fn main() -> u8 {
    quiet();
    0u8
}
