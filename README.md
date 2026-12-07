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
lake build BloomFilter
```

The toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.33.0`, the
version used by the course repository. With `elan` installed, it reads that
file and downloads the right version on first use. The project depends only on
core Lean, so there is nothing else to fetch and a build from scratch takes a
few seconds.

The library root imports the last module of the chain, so this one command
checks every definition, every proof, and every example. A wrong expected value
in `Examples.lean` is a build error.

## Module map

Imports run in one direction, top to bottom.

| File | Contents |
|---|---|
| `BloomFilter/Basic.lean` | The types `Bits` and `Hashes` and the executable operations `empty`, `positions`, `insert`, `query`, `build`, `merge`, `mergeAll`. |
| `BloomFilter/BitSpec.lean` | The specification predicates `Hits` and `Covered`, and the lemmas that say when a bit is on: `insert_bit`, `merge_bit`, `fold_bit`, `build_bit`, `covered_cons`, `covered_append`. |
| `BloomFilter/Correctness.lean` | The public theorems: `merge_build`, `query_merge_of_mem`, and the supporting `query_spec`, `query_build_of_mem`, `query_merge_build`, `mergeAll_build`. |
| `BloomFilter/Examples.lean` | Four keys, two hashes into `Fin 5`, and the checked bit patterns and query results. |
| `BloomFilter.lean` | Library root. Imports `Examples`, which pulls in everything else. |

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

**No Mathlib.** The definitions use only `List`, `Bool`, and `Fin`, and the
proofs need only a handful of core lemmas about them. Leaving Mathlib out keeps
the build to a few seconds and makes the whole development easy to read end to
end.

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

- **The model is a specification, not a storage format.** A filter here is a
  closure, not a packed bit array. Each insertion wraps the previous filter in
  another function, so reading one bit after `n` insertions walks through `n`
  closures. The code runs, and the examples evaluate it, but it says nothing
  about the time or memory use of a real implementation. Connecting a packed
  representation to this model would be a separate refinement proof.
- **Insertion only.** There is no deletion. Standard Bloom filters do not
  support it, and the merge theorem relies on bits only ever being turned on.
- **No probabilities.** The project proves which bits are set and that there
  are no false negatives. It does not estimate how often false positives
  occur, which would require assumptions about the hashes.
- **Compatibility is assumed in the statement.** The theorems apply when both
  filters were built with the same `H`. Nothing detects or repairs a merge of
  filters built with different hashes.
