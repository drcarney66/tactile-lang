//! L1_data: structs, tuple structs, unit structs, enums with unit/tuple/struct variants,
//! `#[derive(Copy, Eq)]`, bare scrutinee-enum pattern matching, `let .. else`, and `if .. && let`.
#![oracle(pass)]
#![run(17)]

use derive::copy::derive;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat};
use lang::int::{u8, u32, usize};
use lang::option::Option;

/// Unit marker struct.
#[derive(Copy, Eq)]
pub struct Origin;

/// Newtype tuple struct wrapping a scalar distance.
#[derive(Copy, Eq)]
pub struct Distance(pub u32);

/// Named-field record struct with public fields (no struct invariant).
#[derive(Copy, Eq)]
pub struct Point {
    pub x: u32,
    pub y: u32,
}

/// Enum combining unit, tuple, and named-field variants.
#[derive(Copy, Eq)]
pub enum Shape {
    Empty,
    Square(u32),
    Rect { w: u32, h: u32 },
}

impl Point {
    /// Translates `self` using struct-update syntax `Point { x: .., ..self }`.
    pub open(pub) fn shift_x(self, dx: u32) -> (p: Point)
        requires self.x + dx <= u32::MAX
        ensures p.x == self.x + dx && p.y == self.y
    {
        Point { x: self.x + dx, ..self }
    }

    /// Manhattan norm `x + y`.
    pub open(pub) fn manhattan(self) -> (d: Distance)
        requires self.x + self.y <= u32::MAX
        ensures (d.0 as Int) == (self.x as Int) + (self.y as Int)
    {
        Distance(self.x + self.y)
    }
}

/// Computes half-perimeter of a `Shape` using bare variant names resolved in the scrutinee enum.
pub open(pub) fn half_perimeter(s: Shape) -> (p: u32)
    requires match s {
        Empty => true,
        Square(side) => side <= 1000u32,
        Rect { w, h } => w <= 1000u32 && h <= 1000u32,
    }
    ensures p <= 2000u32
{
    match s {
        Empty => 0u32,
        Square(side) => side + side,
        Rect { w, h } => w + h,
    }
}

/// Extracts and scales an optional coordinate using `let .. else` and `if .. && let` chains.
pub fn decode_coord(opt: Option<Point>, use_y: bool) -> (val: u32)
    requires match opt {
        Option::Some(p) => p.x <= 100u32 && p.y <= 100u32,
        Option::None => true,
    }
    ensures val <= 200u32
{
    if use_y && let Option::Some(p) = opt {
        return p.y + 1u32;
    }
    let Option::Some(Point { x, y }) = opt else {
        return 0u32;
    };
    x + y
}

/// Shifting `x` then computing Manhattan distance increases the norm by `dx`.
pub law shift_x_adds_manhattan(p: Point, dx: u32)
    requires (p.x as Nat) + (p.y as Nat) + (dx as Nat) <= u32::MAX as Nat
    ensures p.shift_x(dx).manhattan().0 as Nat == (p.manhattan().0 as Nat) + (dx as Nat)
    by crush([Point::shift_x, Point::manhattan]);

/// Exercises structs, enums, fixed arrays, `let .. else`, and `if .. && let`, returning `17u8`.
pub fn main() -> u8 {
    let _o: Origin = Origin;
    let p0: Point = Point { x: 2u32, y: 3u32 };
    let p1: Point = p0.shift_x(4u32);
    let d: Distance = p1.manhattan();
    let shapes: [Shape; 3usize] = [
        Shape::Empty,
        Shape::Square(3u32),
        Shape::Rect { w: 2u32, h: 4u32 },
    ];
    let hp_sq: u32 = half_perimeter(shapes[1usize]);
    let hp_rc: u32 = half_perimeter(shapes[2usize]);
    let cy: u32 = decode_coord(Option::Some(p1), true);
    let cnone: u32 = decode_coord(Option::None, false);

    // p1 = (6, 3), d = 9, hp_sq = 6, hp_rc = 6, cy = 4, cnone = 0.
    // Check values and compute 9 + 4 + (6 - 2) = 17.
    if d == Distance(9u32) && hp_sq == 6u32 && hp_rc == 6u32 && cy == 4u32 && cnone == 0u32 {
        u8::narrow(d.0 + cy + 4u32)
    } else {
        1u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(17)]`.
pub law main_returns_run()
    ensures main() == 17u8
    by eval([main::body, decode_coord::body]);
