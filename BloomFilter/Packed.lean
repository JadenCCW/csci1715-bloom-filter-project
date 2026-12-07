import BloomFilter.Correctness

/-
  A packed version of the filter.

  Here a filter is a `BitVec m`, so all the bits live in one number and a
  merge is a single bitwise OR. `toBits` reads a packed filter as the function
  model from Basic.lean. The lemmas below show that every packed operation
  agrees with the model, and then the two main theorems carry over.
-/

namespace BloomFilter.Packed

universe u

variable {α : Type u} {m : Nat}

def empty : BitVec m := 0#m

/-- turn on bit `i` -/
def setBit (f : BitVec m) (i : Fin m) : BitVec m :=
  f ||| BitVec.twoPow m i

def insert (H : Hashes α m) (f : BitVec m) (x : α) : BitVec m :=
  H.foldl (fun f h => setBit f (h x)) f

def query (H : Hashes α m) (f : BitVec m) (x : α) : Bool :=
  H.all fun h => f.getLsbD (h x)

def build (H : Hashes α m) (xs : List α) : BitVec m :=
  xs.foldl (insert H) empty

def merge (f g : BitVec m) : BitVec m :=
  f ||| g

/-- read a packed filter as a function from indices to bits -/
def toBits (f : BitVec m) : Bits m :=
  fun i => f.getLsbD i

-- two packed filters with the same bits are the same filter
theorem toBits_injective {f g : BitVec m} (h : toBits f = toBits g) : f = g :=
  BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i, hi⟩

theorem toBits_empty : toBits (empty : BitVec m) = BloomFilter.empty :=
  funext fun _ => BitVec.getLsbD_zero

theorem toBits_merge (f g : BitVec m) :
    toBits (merge f g) = BloomFilter.merge (toBits f) (toBits g) :=
  funext fun _ => BitVec.getLsbD_or

theorem toBits_setBit (f : BitVec m) (i j : Fin m) :
    toBits (setBit f i) j = (toBits f j || decide (j = i)) := by
  simp [toBits, setBit, Fin.ext_iff, eq_comm]

-- setting a list of positions one at a time
theorem toBits_setBits (ps : List (Fin m)) (f : BitVec m) (j : Fin m) :
    toBits (ps.foldl setBit f) j = (toBits f j || decide (j ∈ ps)) := by
  induction ps generalizing f with
  | nil => simp
  | cons p ps ih => simp [ih, toBits_setBit, Bool.or_assoc]

-- `insert` folds over the hashes directly; this is the same as setting each position
theorem insert_eq (H : Hashes α m) (f : BitVec m) (x : α) :
    insert H f x = (positions H x).foldl setBit f := by
  rw [insert, positions, List.foldl_map]

theorem toBits_insert (H : Hashes α m) (f : BitVec m) (x : α) :
    toBits (insert H f x) = BloomFilter.insert H (toBits f) x := by
  funext j
  rw [insert_eq]
  exact toBits_setBits (positions H x) f j

theorem toBits_foldl (H : Hashes α m) (xs : List α) (f : BitVec m) :
    toBits (xs.foldl (insert H) f) = xs.foldl (BloomFilter.insert H) (toBits f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x rest ih => rw [List.foldl_cons, ih, toBits_insert, List.foldl_cons]

/-- A packed build has exactly the bits of the model's build. -/
theorem toBits_build (H : Hashes α m) (xs : List α) :
    toBits (build H xs) = BloomFilter.build H xs := by
  rw [build, toBits_foldl, toBits_empty, BloomFilter.build]

theorem query_eq (H : Hashes α m) (f : BitVec m) (x : α) :
    query H f x = BloomFilter.query H (toBits f) x := by
  rw [query, BloomFilter.query, positions, List.all_map]
  rfl

/-- Merge correctness for the packed filter, from the model's `merge_build`. -/
theorem merge_build (H : Hashes α m) (xs ys : List α) :
    merge (build H xs) (build H ys) = build H (xs ++ ys) := by
  apply toBits_injective
  rw [toBits_merge, toBits_build, toBits_build, toBits_build, BloomFilter.merge_build]

/-- No false negatives after merging packed filters. -/
theorem query_merge_of_mem (H : Hashes α m) {xs ys : List α} {x : α}
    (hx : x ∈ xs ∨ x ∈ ys) :
    query H (merge (build H xs) (build H ys)) x = true := by
  rw [query_eq, toBits_merge, toBits_build, toBits_build]
  exact BloomFilter.query_merge_of_mem H hx

end BloomFilter.Packed
