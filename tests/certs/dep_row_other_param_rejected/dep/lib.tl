use lang::world::World;

pub trait Speak {
    effect E;
    fn speak(&self) with Self::E;
}

pub struct Pair<X, Y> {
    pub x: X,
    pub y: Y,
}

impl<X: Speak, Y: Speak> Pair<X, Y> {
    pub fn go(&self) with X::E {
        self.y.speak();
    }
}
