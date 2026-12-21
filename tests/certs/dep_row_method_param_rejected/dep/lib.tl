use lang::world::World;

pub trait Speak {
    effect E;
    fn speak(&self) with Self::E;
}

pub struct Holder<Y> {
    pub y: Y,
}

impl<Y: Speak> Holder<Y> {
    pub fn go<X: Speak>(&self, x: &X) with X::E {
        self.y.speak();
    }
}
