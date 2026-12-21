use lang::bool::bool;

pub trait Eq {
    fn eq(&self, other: &Self) -> bool;
    law eq_spec(a: Self, b: Self) ensures a.eq(&b) <==> a.eq(&b);
}
