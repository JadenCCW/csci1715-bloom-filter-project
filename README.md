# Verifying Bloom Filter Merges in Lean

Final project for Brown CSCI 1715, Fall 2026.

Two machines receive different batches of keys, and each builds a Bloom filter
locally. If they combine only their filters, by taking OR at every bit, do they
get exactly the filter they would have built by processing all the keys
together? This project implements the operations in Lean 4, proves that the
answer is yes whenever both machines use the same width and the same hash
functions, and proves that a key inserted on either machine still passes the
membership query after the merge.

A longer walk through the argument is in [REPORT.md](REPORT.md).

## Building

```
lake exe cache get
lake build BloomFilter
```

The toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.33.0`, the
version used by the course repository. With `elan` installed, it reads that
file and downloads the right version on first use.

Two files, `BloomFilter/Lattice.lean` and `BloomFilter/Sizing.lean`, use
Mathlib (the same version as the course repository). `lake exe cache get`
downloads Mathlib's prebuilt files so that it does not have to be compiled
locally. Every other file uses core Lean only.

The library root imports `Examples`, `Lattice` and `Sizing`, which between them
import everything else, so this one command checks every definition, every proof, and
every example. A wrong expected value
in `Examples.lean` is a build error.

## Module map

Imports run in one direction, top to bottom.

| File | Contents |
|---|---|
| `BloomFilter/Basic.lean` | The types `Bits` and `Hashes` and the executable operations `empty`, `positions`, `insert`, `query`, `build`, `merge`, `mergeAll`. |
| `BloomFilter/BitSpec.lean` | The specification predicates `Hits` and `Covered`, and the lemmas that say when a bit is on: `insert_bit`, `merge_bit`, `fold_bit`, `build_bit`, `covered_cons`, `covered_append`. |
| `BloomFilter/Correctness.lean` | The public theorems: `merge_build`, `query_merge_of_mem`, and the supporting `query_spec`, `query_build_of_mem`, `query_merge_build`, `mergeAll_build`. |
| `BloomFilter/Packed.lean` | The same operations on a `BitVec m`, the map `toBits` back to the model, the lemmas showing each operation agrees with the model, and the packed versions of `merge_build` and `query_merge_of_mem`. |
| `BloomFilter/Examples.lean` | Four keys, two hashes into `Fin 5`, and the checked bit patterns and query results, for both the model and the packed version. |
| `BloomFilter/Lattice.lean` | Filters as a lattice, using Mathlib: merge is the join and `empty` is the bottom element. The merge laws, `build_perm` and `build_toFinset` (order and repeats do not matter), and the monotonicity results `build_mono`, `query_mono`, `query_merge_left`. |
| `BloomFilter/Sizing.lean` | The usual sizing rule for a Bloom filter, using Mathlib's real numbers. It takes the textbook false-positive approximation as given and is separate from the verified filter. |
| `BloomFilter.lean` | Library root. Imports `Examples`, `Lattice` and `Sizing`, which pull in everything else. |
| `Bench.lean` | A separate benchmark executable comparing the packed filter with the model. |

## The model and why it looks this way

```lean
abbrev Bits (m : Nat) := Fin m → Bool
abbrev Hashes (α : Type u) (m : Nat) := List (α → Fin m)

empty     : Bits m
positions : Hashes α m → α → List (Fin m)
insert    : Hashes α m → Bits m → α → Bits m
query     : Hashes α m → Bits m → α → Bool
build     : Hashes α m → List α → Bits m
merge     : Bits m → Bits m → Bits m
```

**A filter is a function from indices to Booleans.** The questions this project
asks are all about which bits are set, and a function `Fin m → Bool` says
exactly that and nothing more. Equality of two filters then means reading the
same value at every index, which is the statement the merge theorem needs.

**`Fin m` carries the width.** Because a hash returns a `Fin m`, every hash
result is a valid index and no bounds check or modulus appears in the code.
Because `merge` takes two arguments of type `Bits m`, filters of different
widths cannot be merged at all. Neither fact needs a hypothesis in any theorem.

**Hash compatibility is one shared `H`.** Equal width is not enough: two
filters of the same width built with different hashes do not describe the same
thing. The theorems express compatibility by using a single variable `H` for
both builds and for the query. This avoids comparing functions at runtime.

**Nothing is assumed about the hashes.** `H` is an arbitrary list of arbitrary
functions. The results hold for bad hashes, colliding hashes, and repeated
hashes. Randomness never enters, because the theorems are about which bits are
set and not about how likely a false positive is.

**The operations follow the usual definitions.** `insert` turns on every
position of the key and leaves the other bits alone. `query` checks that all of
the key's positions are on. `build` folds `insert` over the batch starting from
`empty`. `merge` is OR at every index. The key type needs no decidable
equality; only indices are compared.

**Empty hash family.** With `H = []` a key has no positions, so no insertion
sets any bit and `query` checks nothing and returns `true` for every key. This
is the standard meaning of "all of zero conditions hold" and the code, the
examples, and the theorems all follow it. The widths and hash families in the
worked example are nonempty; the theorems cover every case.

**Mathlib only where it helps.** The definitions use only `List`, `Bool`, and
`Fin`, and the main proofs need only a handful of core lemmas about them, so
the model, the main theorems, the packed version, and the examples do not
import Mathlib. It comes in for two files: `Lattice.lean`, where its order and
lattice classes do real work, and `Sizing.lean`, which needs real numbers,
`exp` and `log`.

## Main results

All of these are in the namespace `BloomFilter`.

| Theorem | Location |
|---|---|
| `fold_bit` | `BloomFilter/BitSpec.lean` |
| `build_bit` | `BloomFilter/BitSpec.lean` |
| `merge_build` | `BloomFilter/Correctness.lean` |
| `query_merge_of_mem` | `BloomFilter/Correctness.lean` |
| `query_merge_build` | `BloomFilter/Correctness.lean` |
| `mergeAll_build` | `BloomFilter/Correctness.lean` |

**Exact bit specification.** After building from empty, bit `i` is on if and
only if some input key hashes to `i`.

```lean
def Hits (H : Hashes α m) (x : α) (i : Fin m) : Prop := i ∈ positions H x
def Covered (H : Hashes α m) (xs : List α) (i : Fin m) : Prop := ∃ x ∈ xs, Hits H x i

theorem build_bit (H : Hashes α m) (xs : List α) (i : Fin m) :
    build H xs i = true ↔ Covered H xs i
```

**Merge correctness.** Building separately and merging gives the same filter as
building once from all the keys.

```lean
theorem merge_build (H : Hashes α m) (xs ys : List α) :
    merge (build H xs) (build H ys) = build H (xs ++ ys)
```

**No false negatives after merging.** A key inserted on either side passes the
query on the merged filter.

```lean
theorem query_merge_of_mem (H : Hashes α m) {xs ys : List α} {x : α}
    (hx : x ∈ xs ∨ x ∈ ys) :
    query H (merge (build H xs) (build H ys)) x = true
```

**Queries agree, false positives included.** An immediate consequence of
`merge_build`: the merged filter gives the same answer as the single build for
every key, whether or not the key was inserted.

```lean
theorem query_merge_build (H : Hashes α m) (xs ys : List α) (x : α) :
    query H (merge (build H xs) (build H ys)) x = query H (build H (xs ++ ys)) x
```

None of the proofs uses `sorry`, `admit`, or a new axiom. `#print axioms` on
`merge_build`, `query_merge_of_mem`, and `mergeAll_build` reports only
`propext` and `Quot.sound`, which are part of Lean's standard foundations.
Results in `Lattice.lean` and `Sizing.lean` also depend on `Classical.choice`,
another standard axiom, which Mathlib's order instances and real numbers use.

## Proof strategy

The executable definitions are a fold and some Boolean ORs. The proofs never
reason about those directly for long. Instead, `BitSpec.lean` translates "this
bit is on" into a statement about keys, and everything afterwards is done on
that statement.

1. **One insertion** (`insert_bit`). After inserting `x` into `f`, bit `i` is on
   iff it was already on in `f` or `x` hits `i`.

2. **A whole batch** (`fold_bit`). After inserting the batch `xs` into a
   starting filter `f`, bit `i` is on iff it was already on in `f` or some key
   in `xs` hits `i`:

   ```lean
   theorem fold_bit (H : Hashes α m) (xs : List α) (f : Bits m) (i : Fin m) :
       xs.foldl (insert H) f i = true ↔ f i = true ∨ Covered H xs i
   ```

   This is the only induction the two main results need, and it is the reason the lemma is
   stated for an arbitrary `f` rather than for `empty`. `build` is a left fold,
   so after the first key is inserted the rest of the batch runs on a filter
   that already has bits set. An induction hypothesis that speaks only about
   the empty filter cannot be applied to that tail. Generalizing `f` gives a
   hypothesis that applies to any starting filter, in particular to
   `insert H f x`. The inductive step is then a chain of rewrites: unfold one
   step of the fold, apply the hypothesis to the tail, apply `insert_bit` to
   the head, and observe that a witness for `x :: rest` is either `x` or a
   witness for `rest` (`covered_cons`).

3. **From empty** (`build_bit`). Instantiate `fold_bit` at `empty`. No bit of
   the empty filter is on, so the "already on" alternative disappears.

4. **Merge** (`merge_build`). Two functions are equal if they agree at every
   index, so fix `i`. By `merge_bit` and `build_bit` the left side is on iff
   `xs` covers `i` or `ys` covers `i`; by `build_bit` the right side is on iff
   `xs ++ ys` covers `i`. A key of `xs ++ ys` is a key of `xs` or a key of
   `ys` (`covered_append`), so the two conditions are the same.

5. **Queries** (`query_spec`, `query_build_of_mem`, `query_merge_of_mem`). A
   query succeeds iff every position of the key is on. If `x` is in the batch,
   then for each position of `x` the key `x` itself witnesses that the position
   is covered, so by `build_bit` every one of those bits is on. For the merged
   filter, rewrite with `merge_build` and apply the single-build result to
   `xs ++ ys`.

Duplicate keys and colliding hashes need no separate cases anywhere. `Covered`
only asks for some witness, and it does not matter how many there are.

## The five-bit example

`Examples.lean` uses four keys and two hashes into `Fin 5`. Bits are written
from index 0 on the left to index 4 on the right.

| Key | First hash | Second hash | Left query | Right query | Merged query |
|---|---:|---:|---|---|---|
| A | 0 | 1 | true | false | true |
| B | 2 | 3 | false | true | true |
| C | 1 | 2 | false | false | true |
| D | 3 | 4 | false | false | false |

The left machine builds from `[A]` and gets `11000`. The right machine builds
from `[B]` and gets `00110`. Their merge is `11110`, and so is a single build
from `[A, B]`. Key C was never inserted and each machine alone rejects it, but
the merged filter accepts it, because the left machine supplies bit 1 and the
right machine supplies bit 2. The single build accepts C as well, which is what
`query_merge_build` says must happen.

The file also checks an empty batch on either side, a duplicate key, a hash
family whose two hashes land on the same index, the empty hash family, and a
three-batch `mergeAll`.

Every row above is a Lean `example` proved by `decide`, so it is verified by
`lake build BloomFilter`. To see the values printed, put the following in a
scratch file, for example `Scratch.lean` in the project directory, and run
`lake env lean Scratch.lean`:

```lean
import BloomFilter
open BloomFilter BloomFilter.Examples

#eval bits left                  -- [1, 1, 0, 0, 0]
#eval bits right                 -- [0, 0, 1, 1, 0]
#eval bits (merge left right)    -- [1, 1, 1, 1, 0]
#eval bits (build H [.A, .B])    -- [1, 1, 1, 1, 0]
#eval query H left .C            -- false
#eval query H right .C           -- false
#eval query H (merge left right) .C   -- true
```

## Packed implementation

`BloomFilter/Packed.lean` implements the same operations on a `BitVec m`, where
the whole filter is one number. A merge is a single bitwise OR.

```lean
def setBit (f : BitVec m) (i : Fin m) : BitVec m := f ||| BitVec.twoPow m i

def insert (H : Hashes α m) (f : BitVec m) (x : α) : BitVec m :=
  H.foldl (fun f h => setBit f (h x)) f

def query (H : Hashes α m) (f : BitVec m) (x : α) : Bool :=
  H.all fun h => f.getLsbD (h x)

def build (H : Hashes α m) (xs : List α) : BitVec m := xs.foldl (insert H) empty
def merge (f g : BitVec m) : BitVec m := f ||| g
```

The function model from `Basic.lean` is the specification for this code.
`toBits` reads a packed filter as a function `Fin m → Bool`, and each packed
operation is shown to agree with the model's operation:

```lean
theorem toBits_insert : toBits (insert H f x) = BloomFilter.insert H (toBits f) x
theorem toBits_merge  : toBits (merge f g) = BloomFilter.merge (toBits f) (toBits g)
theorem toBits_build  : toBits (build H xs) = BloomFilter.build H xs
theorem query_eq      : query H f x = BloomFilter.query H (toBits f) x
```

Two bit vectors with the same bits are equal (`toBits_injective`), so the main
theorems carry over to the packed filter:

```lean
theorem Packed.merge_build (H : Hashes α m) (xs ys : List α) :
    merge (build H xs) (build H ys) = build H (xs ++ ys)

theorem Packed.query_merge_of_mem (H : Hashes α m) {xs ys : List α} {x : α}
    (hx : x ∈ xs ∨ x ∈ ys) :
    query H (merge (build H xs) (build H ys)) x = true
```

These proofs do not repeat the argument. They translate the packed statement
into the model with the `toBits` lemmas and then apply the model's theorem. The
only bit-level fact needed is `toBits_setBit`: OR-ing in a one-bit mask turns
on that bit and leaves the others alone. `toBits_setBits` extends it to a list
of positions by induction, again with the starting filter generalized.

On cost: the model's filter is a chain of closures that grows with every
insertion, so reading a bit after `n` insertions takes `n` steps. The packed
filter is always `m` bits. A merge is one OR over the number, and the cost of
an insert or a query no longer depends on how many keys were inserted before.
A `BitVec` is an immutable number, though, so setting one bit still produces a
new `m`-bit value. An implementation on a mutable array of machine words would
make that constant time, and is not done here.

`Bench.lean` is a small benchmark that compares the two. It builds a filter
from `n` keys and then queries the same `n` keys, with the packed version and
with the model:

```
lake exe bench            # 1000, 2000 and 4000 keys
lake exe bench 500 2000   # your own sizes
```

It is a separate executable, so `lake build BloomFilter` does not compile it.

## Filters as a lattice

`BloomFilter/Lattice.lean` looks at filters through Mathlib's order classes.
Mathlib already orders `Fin m → Bool` pointwise: `f ≤ g` means every bit that
is on in `f` is on in `g` (`le_iff`). Under that order merge is the join and
the empty filter is the bottom element, and both facts hold by definition:

```lean
theorem merge_eq_sup (f g : Bits m) : merge f g = f ⊔ g := rfl
theorem empty_eq_bot : (empty : Bits m) = ⊥ := rfl
```

Three groups of results follow.

**Merge laws.** `merge_comm`, `merge_assoc`, `merge_self`, `merge_empty` and
`empty_merge` are the semilattice laws restated for `merge`. Together with
`merge_build` they say that machines can merge their filters in any order and
any number of times and still end up with the filter of all the keys.
`build_append` restates the main theorem in this language:
`build H (xs ++ ys) = build H xs ⊔ build H ys`.

**Order and repeats do not matter.** A build depends only on which keys are in
the input:

```lean
theorem build_congr (H : Hashes α m) {xs ys : List α} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    build H xs = build H ys

theorem build_perm (H : Hashes α m) {xs ys : List α} (h : xs.Perm ys) :
    build H xs = build H ys

theorem build_toFinset [DecidableEq α] (H : Hashes α m) {xs ys : List α}
    (h : xs.toFinset = ys.toFinset) : build H xs = build H ys
```

`build_congr` comes straight from `build_bit`: whether bit `i` is on only asks
whether some key in the list hashes to `i`. The other two are special cases.

**Monotonicity.** More keys can only turn bits on, and more bits can only make
more queries pass:

```lean
theorem build_mono (H : Hashes α m) {xs ys : List α} (h : xs ⊆ ys) :
    build H xs ≤ build H ys

theorem query_mono (H : Hashes α m) (x : α) : Monotone fun f : Bits m => query H f x

theorem query_merge_left (H : Hashes α m) (f g : Bits m) (x : α)
    (h : query H f x = true) : query H (merge f g) x = true
```

So a merge never turns a "yes" into a "no". It can only add positives, which
is what the key C in the example shows.

## Sizing rule (from an assumed formula)

`BloomFilter/Sizing.lean` is different in kind from the rest of the project,
and it is important to be clear about what it does and does not show.

**What is assumed.** The file does not prove anything about false-positive
rates. It takes the textbook approximation for the false-positive rate of a
filter with `m` bits, `k` hashes and `n` inserted keys as a definition:

```lean
/-- The textbook approximation of the false-positive rate. Assumed, not derived. -/
noncomputable def fpApprox (m n k : ℝ) : ℝ :=
  (1 - exp (-(k * n / m))) ^ k
```

That formula comes from modelling the hashes as random and independent, which
the verified filter never does (its theorems hold for arbitrary fixed hashes).
Even under that model the formula is only an approximation, because it treats
the bits as independent and they are not. Nothing in this file connects
`fpApprox` to the `query` function from `Basic.lean`.

**What is proved.** Only the algebra from that formula to the usual sizing
rule. With the standard choices

```lean
noncomputable def hashesFor (m n : ℝ) : ℝ := m / n * log 2          -- k = (m/n) ln 2
noncomputable def bitsFor (n p : ℝ) : ℝ := -(n * log p) / (log 2) ^ 2  -- m = -n ln p / (ln 2)²
```

the results are:

```lean
theorem fpApprox_hashesFor (hm : 0 < m) (hn : 0 < n) :
    fpApprox m n (hashesFor m n) = (1 / 2) ^ hashesFor m n

theorem fpApprox_bitsFor (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) :
    fpApprox (bitsFor n p) n (hashesFor (bitsFor n p) n) = p

theorem bitsFor_half (hp : 0 < p) : bitsFor n (p / 2) = bitsFor n p + n / log 2
```

In words: with `k = (m/n) ln 2` hashes the approximate rate is `(1/2)^k`; with
`bitsFor n p` bits and that many hashes the approximate rate is exactly the
target `p`; and halving the target costs `n / ln 2` more bits, about 1.44 bits
per key.

**What is not proved.** That `k = (m/n) ln 2` is the choice of `k` that
minimizes `fpApprox`. That is a calculus argument and is not done here. The
file also treats `m`, `n` and `k` as real numbers, while a real filter needs
whole numbers of bits and hashes.

## Extension: many batches

Beyond the two main results, `mergeAll` merges a list of filters, with the
merge of no filters defined as `empty`, and `mergeAll_build` shows that merging
the filters of any number of batches equals one build over all the batches
concatenated:

```lean
theorem mergeAll_build (H : Hashes α m) (xss : List (List α)) :
    mergeAll (xss.map (build H)) = build H xss.flatten
```

The proof is an induction on the list of batches that uses `merge_build` at
each step.

## Scope and limitations

- **The packed filter is a bit vector, not a mutable array.** The function
  model is the specification and `Packed.lean` is the implementation proved
  against it. The packed filter stores `m` bits and merges with one OR, but
  each bit it sets builds a new `m`-bit number. A version on a mutable array
  of machine words, with constant-time inserts, would need its own refinement
  proof.
- **Insertion only.** There is no deletion. Standard Bloom filters do not
  support it, and the merge theorem relies on bits only ever being turned on.
- **No probabilities.** The project proves which bits are set and that there
  are no false negatives. It does not prove how often false positives occur,
  which would require a model of random hashes. `Sizing.lean` works from the
  textbook approximation as an assumption and does not close that gap.
- **Compatibility is assumed in the statement.** The theorems apply when both
  filters were built with the same `H`. Nothing detects or repairs a merge of
  filters built with different hashes.
