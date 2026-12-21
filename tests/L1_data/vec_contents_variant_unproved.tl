//! The node pushed is a `Max`, not `Zero`.
#![oracle(unproved("proof failed for law `mk_max_safe_post_0`"))]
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
                Node::Zero => true,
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
