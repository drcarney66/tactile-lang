# Sketch: sealed functions and shared mutation

Future work, not scheduled. See [ROADMAP.md](../ROADMAP.md).

## Status

A design sketch, picked from three proposals and two judges. Nothing in it is implemented or proved. With library stubs and the new clauses removed, the ordinary syntax gets through `tlc`'s front end at 8932e21. Error messages shown in comments are the ones we'd want, not current output.

Postconditions stay ordinary old/new values, and ownership is declared where the data lives. Three new constructs: `writes`, `heap fn` with `owns`, and `invariant on`. Everything else is library. Sealing needs no new syntax (closed is already the default).

## 1. Sealed functions, short framing

```rust
pub struct Meter { hits: u64, limit: u64 }

impl Meter {
    pub fn bump(&mut self)                 // callers see only these clauses
        writes self.hits                   // NEW: the rest of `self` is unchanged
        requires self.hits < self.limit
        ensures self.hits == old(self).hits + 1u64
    { self.hits += 1u64; }
}

pub fn fill_up(m: &mut Meter)
    writes m.hits
    requires m.hits <= m.limit && m.limit == 100u64
    ensures m.hits == 100u64
{
    while m.hits < m.limit
        invariant m.hits <= m.limit        // no need to restate `limit == 100`
        decreases m.limit - m.hits
    { m.bump(); }
}
// Leave out bump's `writes` -> error at `m.bump()`: may change `m.limit`
```

`writes` defaults to all of every `&mut` parameter. Functions declare it; loops infer it. It elaborates to ordinary postconditions and loop invariants that the kernel checks.

## 2. User pointer structures (lists and trees only)

```rust
struct Node<T> { val: T, next: *mut Node<T> }

heap fn list<T>(p: *mut Node<T>) -> Seq<T> {        // NEW: owns exactly what it reads
    if p.is_null() { Seq::empty() }
    else { let n = own *p; Seq::cons(n.val, list(n.next)) }
}

pub struct Stack<T> { head: *mut Node<T> } owns items = list(self.head);   // NEW

impl<T> Stack<T> {                                  // `new` and `Drop` left out
    pub fn push(&mut self, x: T) with Alloc
        ensures self.items == Seq::cons(x, old(self).items)
    { self.head = alloc(Node { val: x, next: self.head }); }

    pub fn pop(&mut self) -> (r: Option<T>) with Alloc
        ensures match r {
            Option::Some(x) => old(self).items == Seq::cons(x, self.items),
            Option::None => old(self).items == Seq::empty() && self.items == Seq::empty(),
        }
    {
        if self.head.is_null() { return Option::None; }
        let Node { val, next } = free(self.head);   // no token argument to pass
        self.head = next;    // delete this -> error: `*self.head` freed, `head` still points to it
        Option::Some(val)
    }
}
```

Sugar over today's linear tokens, done by an untrusted elaborator and checked by the linearity check and the kernel.

## 3. Threads on separate data, and counting (library only)

```rust
pub fn paint(img: &mut [u32], width: usize) with World
    requires width > 0usize && img.len() % width == 0usize
    requires img.len() / width <= u32::MAX as usize
    ensures img.len() == old(img).len()
    ensures forall i in 0usize..img.len() { img[i] as usize == i / width }
{
    par::chunks_mut(img, width, |y: usize, row: &mut [u32]| row.fill(u32::narrow(y)));
}

pub fn two() -> (n: u64) with World
    ensures n == 2u64
{
    let (c, ghost mine) = Counter::new();
    let ghost (mut a, mut b) = mine.split();        // one tally per thread
    join(|| c.add(1u64, ghost &mut a),
         || c.add(1u64, ghost &mut b));
    c.into_inner(ghost a.merge(b))                  // needs the whole tally back
}
```

A closure with no clauses is visible to the function that writes it; giving it clauses seals it.

## 4. Shared data

```rust
pub struct SpinLock<T> { held: AtomicBool, data: *mut T }
    invariant on held {                    // NEW: true between any two instructions
        if !self.held { own *self.data }   // unlocked: the lock owns the value
    }

impl<T> SpinLock<T> {
    pub fn with_lock<R, effect E, F: FnOnce(&mut T) -> R with E>(&self, f: F) -> (r: R) with E + div
        requires forall v: T { valid(v) ==> f.requires(v) }
        ensures exists v: T, w: T { f.ensures(v, w, r) }
    {
        while self.held.swap(true) {}      // reading `false` hands us `*data`
        defer { self.held.store(false); }  // gives it back, on abort too
        self.data.with_mut(f)
    }
}

struct Account { credit: u64, debit: u64 } invariant { self.credit >= self.debit }

fn pay(lock: &SpinLock<Account>) with div {          // users write no ghost code
    lock.with_lock(|a: &mut Account| {
        if a.credit < u64::MAX { a.credit += 1u64; a.debit += 1u64; }
    });
}

fn balance(lock: &SpinLock<Account>) -> (r: u64) with div {
    lock.with_lock(|a: &mut Account| a.credit - a.debit)   // can't underflow
}
```

## Rules it depends on

- Type invariants are checked when a `&mut` borrow ends, not after every field write. Data taken from a lock assumes them on entry and owes them at every exit, including abort.
- Shared data changes only inside one atomic step. A tally changes only there, and `into_inner` needs the whole tally.
- Threads start only through `join` and `par` (no `spawn` or `scope`: today a spawned closure's borrow would end when `spawn` returns).
- Forked closures must not write captures or use the parent's effect handlers.
- Atomics are sequentially consistent only in the first version.
- Anything touching shared memory has no pure model (two loads need not be equal).
- Counting stays explicit (split and merge of a linear tally). Two sugared versions were unsound on paper: passing the same counter twice "proved" 1 where the answer is 2.

## Cost and dependencies

- Enforcing sealing isn't free. A checking agent's trial patch that hid callee bodies made the kernel gate (at `BigNat::shr`) and `compiler/proved/cc_expr.tl` fail. It needs stronger contracts and a prover that can chain contracts without bodies.
- M7 deletes "the obligation walker". If that is what today proves `&mut` callers from contracts only, keep that behaviour.
- Threads need a multi-threaded Core0 semantics, machine model and T2 statement. That is most of the work.
- Suggested order: enforce sealing; add the contracts callers then need (element writes, field frames, closure contracts, an I/O log); make token facts provable; fork-join on separate data; then locks and atomics.
- `heap fn` covers tree-shaped ownership only; doubly linked lists and graphs need a permission map (not designed). No deadlock freedom.

