import BloomFilter.BitSpec

/-
  Main results:
  - `merge_build`: merging two builds gives the same filter as building once
  - `query_merge_of_mem`: no false negatives after a merge

  Both filters have to use the same hashes, so there is one H in each statement.
-/

namespace BloomFilter

universe u

variable {α : Type u} {m : Nat}

/-- Merging two builds is the same as building from all the keys. -/
theorem merge_build (H : Hashes α m) (xs ys : List α) :
    merge (build H xs) (build H ys) = build H (xs ++ ys) := by
  -- check each bit: both sides are on iff some key in xs or ys hashes there
  funext i
  rw [Bool.eq_iff_iff, merge_bit, build_bit, build_bit, build_bit, covered_append]

-- same thing for any number of batches
theorem mergeAll_build (H : Hashes α m) (xss : List (List α)) :
    mergeAll (xss.map (build H)) = build H xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    show merge (build H xs) (mergeAll (rest.map (build H))) = build H (xs ++ rest.flatten)
    rw [ih, merge_build]

theorem query_spec (H : Hashes α m) (f : Bits m) (x : α) :
    query H f x = true ↔ ∀ i ∈ positions H x, f i = true := by
  rw [query, List.all_eq_true]

-- a key that was inserted always passes (x itself covers each of its positions)
theorem query_build_of_mem (H : Hashes α m) {xs : List α} {x : α} (hx : x ∈ xs) :
    query H (build H xs) x = true := by
  rw [query_spec]
  intro i hi
  exact (build_bit H xs i).mpr ⟨x, hx, hi⟩

/-- No false negatives: a key inserted on either side still passes after merging. -/
theorem query_merge_of_mem (H : Hashes α m) {xs ys : List α} {x : α}
    (hx : x ∈ xs ∨ x ∈ ys) :
    query H (merge (build H xs) (build H ys)) x = true := by
  rw [merge_build]
  exact query_build_of_mem H (List.mem_append.mpr hx)

-- the merged filter answers every query the same way as the single build,
-- false positives included
theorem query_merge_build (H : Hashes α m) (xs ys : List α) (x : α) :
    query H (merge (build H xs) (build H ys)) x = query H (build H (xs ++ ys)) x := by
  rw [merge_build]

end BloomFilter
