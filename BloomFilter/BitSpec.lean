import BloomFilter.Basic

/-
  When is a bit on?

  The goal of this file is `build_bit`: bit i of `build H xs` is on iff some
  key in xs hashes to i.
-/

namespace BloomFilter

universe u

variable {α : Type u} {m : Nat}

/-- key `x` hashes to index `i` -/
def Hits (H : Hashes α m) (x : α) (i : Fin m) : Prop :=
  i ∈ positions H x

/-- some key in `xs` hashes to index `i` -/
def Covered (H : Hashes α m) (xs : List α) (i : Fin m) : Prop :=
  ∃ x ∈ xs, Hits H x i

theorem covered_cons (H : Hashes α m) (x : α) (xs : List α) (i : Fin m) :
    Covered H (x :: xs) i ↔ Hits H x i ∨ Covered H xs i := by
  simp only [Covered, List.mem_cons, exists_eq_or_imp]

theorem covered_append (H : Hashes α m) (xs ys : List α) (i : Fin m) :
    Covered H (xs ++ ys) i ↔ Covered H xs i ∨ Covered H ys i := by
  simp only [Covered, List.mem_append, or_and_right, exists_or]

-- after one insert, a bit is on if it was already on or x hits it
theorem insert_bit (H : Hashes α m) (f : Bits m) (x : α) (i : Fin m) :
    insert H f x i = true ↔ f i = true ∨ Hits H x i := by
  rw [insert, Bool.or_eq_true, decide_eq_true_eq, Hits]

theorem merge_bit (f g : Bits m) (i : Fin m) :
    merge f g i = true ↔ f i = true ∨ g i = true :=
  Bool.or_eq_true_iff

/-
  Same as `insert_bit` but for a whole list of keys.

  This needs to be about any starting filter f, not just `empty`. After the
  first insert the rest of the list runs on a filter that isn't empty anymore,
  so the induction hypothesis has to cover that case.
-/
theorem fold_bit (H : Hashes α m) (xs : List α) (f : Bits m) (i : Fin m) :
    xs.foldl (insert H) f i = true ↔ f i = true ∨ Covered H xs i := by
  induction xs generalizing f with
  | nil => simp [Covered]
  | cons x rest ih =>
    rw [List.foldl_cons, ih, insert_bit, covered_cons, or_assoc]

-- starting from empty, the "already on" case goes away
theorem build_bit (H : Hashes α m) (xs : List α) (i : Fin m) :
    build H xs i = true ↔ Covered H xs i := by
  rw [build, fold_bit]
  exact or_iff_right Bool.false_ne_true

end BloomFilter
