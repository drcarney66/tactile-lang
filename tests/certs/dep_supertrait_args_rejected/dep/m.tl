use lang::int::u32;

pub struct Tok {
    pub n: u32,
}

pub trait Eat<T> {
    fn eat(&self, t: T) -> u32;
}

pub trait Feeds<T>: Eat<T> {}

pub fn go<X: Eat<Tok>>(x: &X) -> u32 {
    x.eat(Tok { n: 1u32 })
}

pub fn one() -> u32 {
    1u32
}
