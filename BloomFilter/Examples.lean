import BloomFilter.Packed

/-
  A small example: four keys, two hashes, five bits.
  Bits are listed from index 0 on the left to index 4 on the right.
-/

namespace BloomFilter.Examples

inductive Key
  | A | B | C | D

open Key

def h₁ : Key → Fin 5
  | A => 0 | B => 2 | C => 1 | D => 3

def h₂ : Key → Fin 5
  | A => 1 | B => 3 | C => 2 | D => 4

def H : Hashes Key 5 := [h₁, h₂]

-- show a filter as a list of 0s and 1s
def bits {m : Nat} (f : Bits m) : List Nat :=
  List.ofFn fun i => (f i).toNat

-- machine 1 only saw A, machine 2 only saw B
def left : Bits 5 := build H [A]
def right : Bits 5 := build H [B]

example : bits left = [1, 1, 0, 0, 0] := by decide
example : bits right = [0, 0, 1, 1, 0] := by decide
example : bits (merge left right) = [1, 1, 1, 1, 0] := by decide
example : bits (build H [A, B]) = [1, 1, 1, 1, 0] := by decide

-- Query A, B, C, D on each filter.
-- C hashes to 1 and 2, so both machines reject it but the merged filter
-- accepts it (a false positive). D needs bit 4, which is never set.
example : [A, B, C, D].map (query H left) = [true, false, false, false] := by decide
example : [A, B, C, D].map (query H right) = [false, true, false, false] := by decide
example : [A, B, C, D].map (query H (merge left right)) = [true, true, true, false] := by decide
example : [A, B, C, D].map (query H (build H [A, B])) = [true, true, true, false] := by decide

-- merging with an empty filter
example : bits (merge (build H []) left) = [1, 1, 0, 0, 0] := by decide
example : bits (merge left (build H [])) = [1, 1, 0, 0, 0] := by decide
example : bits (merge (build H []) (build H [])) = [0, 0, 0, 0, 0] := by decide

-- inserting a key twice changes nothing
example : bits (build H [A, A]) = bits (build H [A]) := by decide

-- both hashes land on the same index
def Hsame : Hashes Key 5 := [fun _ => 2, fun _ => 2]

example : positions Hsame A = [2, 2] := by decide
example : bits (build Hsame [A]) = [0, 0, 1, 0, 0] := by decide
example : query Hsame (build Hsame [A]) A = true := by decide

-- no hashes at all: nothing gets set and every query returns true
def Hnone : Hashes Key 5 := []

example : bits (build Hnone [A, B, C, D]) = [0, 0, 0, 0, 0] := by decide
example : [A, B, C, D].map (query Hnone (build Hnone [A, B])) = [true, true, true, true] := by
  decide

-- three batches at once
example : bits (mergeAll ([[A], [], [B]].map (build H))) = bits (build H [A, B]) := by decide

-- The packed version on the same keys. Index 0 is the lowest bit, so the
-- bits 1 1 1 1 0 from above are the number 0b01111.
def pleft : BitVec 5 := Packed.build H [A]
def pright : BitVec 5 := Packed.build H [B]

example : pleft = 0b00011#5 := by decide
example : pright = 0b01100#5 := by decide
example : Packed.merge pleft pright = 0b01111#5 := by decide
example : Packed.build H [A, B] = 0b01111#5 := by decide
example : bits (Packed.toBits (Packed.merge pleft pright)) = [1, 1, 1, 1, 0] := by decide
example : [A, B, C, D].map (Packed.query H pleft) = [true, false, false, false] := by decide
example : [A, B, C, D].map (Packed.query H pright) = [false, true, false, false] := by decide
example : [A, B, C, D].map (Packed.query H (Packed.merge pleft pright)) =
    [true, true, true, false] := by decide

end BloomFilter.Examples
