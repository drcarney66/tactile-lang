//! `Vec::push` appends to the contents a contract reads through `view()`.
#![oracle(pass)]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

#[derive(Copy, Clone, Eq)]
pub enum Node {
    Zero,
    Max(u32, u32),
}

pub struct Arena {
    pub nodes: Vec<Node>,
}

impl Arena {
    pub fn push_node(&mut self, node: Node) with Alloc
        ensures self.nodes.len() > old(self).nodes.len()
        ensures self.nodes.view() == old(self).nodes.view().push(node)
        ensures self.nodes.view().index_at(self.nodes.view().len() - 1usize) == node
    {
        self.nodes.push(node);
    }

    pub fn mk_max(&mut self, a: u32, b: u32) with Alloc
        ensures self.nodes.len() > old(self).nodes.len()
            ==> match self.nodes.view().index_at(self.nodes.view().len() - 1usize) {
                Node::Max(x, y) => x == a && y == b,
                _ => false,
            }
    {
        if a == 0u32 { return; }
        let node = Node::Max(a, b);
        self.push_node(node);
    }
}

pub fn push_word(v: &mut Vec<u32>, x: u32) with Alloc
    ensures v.view() == old(v).view().push(x)
    ensures v.view().index_at(old(v).view().len()) == x
{
    v.push(x);
}

pub struct S {
    pub a: u32,
}

pub fn push_field(v: &mut Vec<S>, x: u32) with Alloc
    ensures v.view().index_at(v.view().len() - 1usize).a == x
{
    v.push(S { a: x });
}
