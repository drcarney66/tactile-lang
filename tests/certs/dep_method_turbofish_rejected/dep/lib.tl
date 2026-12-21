use lang::world::World;

pub trait Speak {
    effect E;
    fn speak(&self) with Self::E;
}

pub struct Runner {}

impl Runner {
    pub fn run<T: Speak>(&self, t: &T) with T::E {
        t.speak();
    }
}
