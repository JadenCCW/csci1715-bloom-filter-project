/-
  Bloom filter definitions.

  A filter with m bits is a function `Fin m → Bool`, and the hashes are a list
  of functions into `Fin m`. Using `Fin m` means a hash can't be out of bounds
  and two filters of the same type always have the same width.
-/

namespace BloomFilter

universe u

abbrev Bits (m : Nat) := Fin m → Bool
abbrev Hashes (α : Type u) (m : Nat) := List (α → Fin m)

variable {α : Type u} {m : Nat}

/-- all bits off -/
def empty : Bits m :=
  fun _ => false

/-- the indices a key hashes to (can have repeats) -/
def positions (H : Hashes α m) (x : α) : List (Fin m) :=
  H.map (· x)

/-- turn on every position of `x` -/
def insert (H : Hashes α m) (f : Bits m) (x : α) : Bits m :=
  fun i => f i || decide (i ∈ positions H x)

/-- a key passes if all of its positions are on.
With no hashes this is always true. -/
def query (H : Hashes α m) (f : Bits m) (x : α) : Bool :=
  (positions H x).all f

/-- insert a list of keys, starting from the empty filter -/
def build (H : Hashes α m) (xs : List α) : Bits m :=
  xs.foldl (insert H) empty

/-- bitwise OR of two filters -/
def merge (f g : Bits m) : Bits m :=
  fun i => f i || g i

/-- merge a whole list of filters -/
def mergeAll (fs : List (Bits m)) : Bits m :=
  fs.foldr merge empty

end BloomFilter
