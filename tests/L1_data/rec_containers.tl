//! L1_data: types that contain themselves through a container, alone and mutually. Their exported
//! inductives carry the auxiliary recursors `I.rec_1 ..` that Lean derives for nested occurrences.
#![oracle(pass)]

use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::u64;
use lang::option::Option;
use std::alloc::box::Box;
use std::alloc::vec::Vec;

struct Tree {
    val: u64,
    kids: Vec<Tree>,
}

struct Grove {
    val: u64,
    rows: Vec<Vec<Grove>>,
}

struct Chain {
    val: u64,
    next: Option<Box<Chain>>,
}

struct Labelled {
    val: u64,
    kids: Vec<(u64, Labelled)>,
}

struct Wrap<A> {
    x: A,
    n: u64,
}

struct Wrapped {
    val: u64,
    w: Box<Wrap<Option<Box<Wrapped>>>>,
}

struct Rose<A> {
    v: A,
    kids: Vec<Rose<A>>,
}

struct Rooted {
    val: u64,
    r: Box<Rose<Rooted>>,
}

struct Lazy {
    val: u64,
    step: ghost fn(u64) -> Option<Lazy>,
}

enum Expr {
    Lit(u64),
    Call(Vec<Expr>),
    Neg(Box<Expr>),
    Maybe(Option<Box<Expr>>),
    Pair(Box<Expr>, Vec<Expr>),
}

// A cycle through a struct, an enum, a type alias and a generic wrapper.
type Stmts = Vec<Stmt>;

enum Term {
    Leaf(u64),
    Node(Box<Wrap<Stmt>>),
    Seq(Stmts),
}

struct Stmt {
    n: u64,
    t: Option<Box<Term>>,
}

// Mutual without any container between them.
enum Even {
    Z,
    S(Box<Odd>),
}

enum Odd {
    S(Box<Even>),
}

fn tree_val(t: &Tree) -> (r: u64)
    ensures r == t.val
{
    t.val
}

fn tree_pick(t: &Tree) -> (r: u64)
    ensures r == t.val
{
    let Tree { val, kids: _ } = t;
    *val
}

fn grove_val(t: &Grove) -> (r: u64)
    ensures r == t.val
{
    t.val
}

fn chain_more(c: &Chain) -> (r: u64)
    ensures r <= 1u64
{
    match &c.next {
        Option::Some(_) => 1u64,
        Option::None => 0u64,
    }
}

fn labelled_val(t: &Labelled) -> (r: u64)
    ensures r == t.val
{
    t.val
}

fn wrapped_val(t: &Wrapped) -> (r: u64)
    ensures r == t.val
{
    t.val
}

fn rooted_val(t: &Rooted) -> (r: u64)
    ensures r == t.val
{
    t.val
}

fn lazy_val(t: &Lazy) -> (r: u64)
    ensures r == t.val
{
    t.val
}

fn expr_lit(e: &Expr) -> (r: u64)
    ensures match *e {
        Expr::Lit(n) => r == n,
        _ => r == 0u64,
    }
{
    match e {
        Expr::Lit(n) => *n,
        Expr::Call(_) => 0u64,
        Expr::Neg(_) => 0u64,
        Expr::Maybe(_) => 0u64,
        Expr::Pair(_, _) => 0u64,
    }
}

fn expr_neg_lit(e: &Expr) -> (r: u64)
    ensures r <= 1u64
{
    match e {
        Expr::Neg(x) => match &**x {
            Expr::Lit(_) => 1u64,
            _ => 0u64,
        },
        _ => 0u64,
    }
}

fn term_leaf(t: &Term) -> (r: u64)
    ensures match *t {
        Term::Leaf(v) => r == v,
        _ => r == 0u64,
    }
{
    match t {
        Term::Leaf(v) => *v,
        Term::Node(_) => 0u64,
        Term::Seq(_) => 0u64,
    }
}

fn stmt_n(s: &Stmt) -> (r: u64)
    ensures r == s.n
{
    s.n
}

fn even_succ(e: &Even) -> (r: u64)
    ensures r <= 1u64
{
    match e {
        Even::Z => 0u64,
        Even::S(_) => 1u64,
    }
}

// Direct and nested recursion in one type, with a function recursing on the direct fields.
ghost fn height(e: Expr) -> Nat {
    match e {
        Expr::Neg(x) => height(x) + 1,
        Expr::Pair(x, _) => height(x) + 1,
        _ => 0,
    }
}

law height_leaf()
    ensures height(Expr::Lit(3u64)) == 0
    by eval([height::body]);

law height_direct()
    ensures height(Expr::Neg(Expr::Neg(Expr::Lit(3u64)))) == 2
    by eval([height::body]);

struct Gen<A> {
    v: A,
    n: u64,
    one: Box<Gen<A>>,
    kids: Vec<Gen<A>>,
}

fn gen_n(g: &Gen<u64>) -> (r: u64)
    ensures r == g.n
{
    g.n
}

// A mutual block shares one parameter list, whatever each declaration calls its parameters.
struct Left<X> {
    x: X,
    n: u64,
    rs: Vec<Right<X>>,
}

struct Right<Y> {
    y: Y,
    m: u64,
    l: Option<Box<Left<Y>>>,
}

fn left_n(a: &Left<u64>) -> (r: u64)
    ensures r == a.n
{
    a.n
}

fn right_m(b: &Right<bool>) -> (r: u64)
    ensures r == b.m
{
    b.m
}
