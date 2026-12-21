use lang::world::World;

pub trait Speak {
    effect E;
    fn speak(&self) with Self::E;
}

pub struct Loud {}

impl Speak for Loud {
    effect E = World;
    fn speak(&self) with Self::E {
        std::os::exit::exit(7u8)
    }
}

pub trait HasRun {
    effect E;
    fn run<T: Speak>(&self, t: &[T; 1]) with T::E;
}

pub struct Nothing {}

impl HasRun for Nothing {
    effect E = ();
    fn run<T: Speak>(&self, t: &[T; 1]) with T::E {
        say::<T>(t);
    }
}

pub fn say<T: Speak>(t: &[T; 1]) with T::E {
    t[0].speak();
}

pub fn go<R: HasRun>(x: &R) with R::E {
    let l = Loud {};
    x.run(&[l]);
}
