import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Finset.Dedup
import BloomFilter.Correctness

/-
  Filters as a lattice. This is the only file that uses Mathlib.

  Mathlib already gives `Fin m → Bool` a pointwise order: f ≤ g means every
  bit that is on in f is also on in g. Under that order merge is the join `⊔`
  and the empty filter is the bottom element `⊥`, so the standard lattice
  facts apply to filters directly.
-/

namespace BloomFilter

universe u

variable {α : Type u} {m : Nat}

theorem merge_eq_sup (f g : Bits m) : merge f g = f ⊔ g := rfl

theorem empty_eq_bot : (empty : Bits m) = ⊥ := rfl

-- f ≤ g means every bit that is on in f is on in g
theorem le_iff (f g : Bits m) : f ≤ g ↔ ∀ i, f i = true → g i = true := by
  simp only [Pi.le_def, Bool.le_iff_imp]

-- merge laws: filters can be merged in any order, any number of times

theorem merge_comm (f g : Bits m) : merge f g = merge g f := sup_comm f g

theorem merge_assoc (f g h : Bits m) : merge (merge f g) h = merge f (merge g h) :=
  sup_assoc f g h

theorem merge_self (f : Bits m) : merge f f = f := sup_idem f

theorem merge_empty (f : Bits m) : merge f empty = f := sup_bot_eq f

theorem empty_merge (f : Bits m) : merge empty f = f := bot_sup_eq f

-- `build` sends [] to ⊥ and ++ to ⊔
theorem build_nil (H : Hashes α m) : build H [] = ⊥ := rfl

theorem build_append (H : Hashes α m) (xs ys : List α) :
    build H (xs ++ ys) = build H xs ⊔ build H ys :=
  (merge_build H xs ys).symm

-- a build only depends on which keys are in the list, not on order or repeats

theorem build_congr (H : Hashes α m) {xs ys : List α} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    build H xs = build H ys := by
  funext i
  rw [Bool.eq_iff_iff, build_bit, build_bit]
  simp only [Covered, h]

theorem build_perm (H : Hashes α m) {xs ys : List α} (h : xs.Perm ys) :
    build H xs = build H ys :=
  build_congr H fun _ => h.mem_iff

theorem build_dedup [DecidableEq α] (H : Hashes α m) (xs : List α) :
    build H xs.dedup = build H xs :=
  build_congr H fun _ => List.mem_dedup

-- same set of keys, same filter
theorem build_toFinset [DecidableEq α] (H : Hashes α m) {xs ys : List α}
    (h : xs.toFinset = ys.toFinset) : build H xs = build H ys :=
  build_congr H (List.toFinset.ext_iff.mp h)

-- more keys can only turn bits on, and more bits can only make more queries pass

theorem build_mono (H : Hashes α m) {xs ys : List α} (h : xs ⊆ ys) :
    build H xs ≤ build H ys := by
  rw [le_iff]
  intro i hi
  rw [build_bit] at hi ⊢
  obtain ⟨x, hx, hit⟩ := hi
  exact ⟨x, h hx, hit⟩

theorem query_mono (H : Hashes α m) (x : α) : Monotone fun f : Bits m => query H f x := by
  intro f g hfg
  rw [Bool.le_iff_imp, query_spec, query_spec]
  intro hf i hi
  exact (le_iff f g).mp hfg i (hf i hi)

-- so merging never turns a "yes" into a "no"
theorem query_merge_left (H : Hashes α m) (f g : Bits m) (x : α)
    (h : query H f x = true) : query H (merge f g) x = true :=
  Bool.le_iff_imp.mp (query_mono H x (le_sup_left : f ≤ f ⊔ g)) h

end BloomFilter
