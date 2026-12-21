use std::effect::Steps;

pub trait Work {
    effect E;

    fn work(&self) with Self::E;
}

impl Work for u32 {
    effect E = Steps;

    fn work(&self) with Steps {}
}

pub struct Wrap<T> {
    pub t: T,
}

impl<T: Work> Wrap<T> {
    pub fn run(&self) with T::E {
        self.t.work()
    }
}
