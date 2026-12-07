import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
  How big should a filter be? (uses Mathlib)

  NOTE: this file is separate from the verified filter. It does not prove
  anything about false-positive rates. It starts from the textbook
  approximation for the false-positive rate of a filter with m bits, k hashes
  and n inserted keys,

      (1 - exp (-k * n / m)) ^ k

  and takes that formula as given. The formula comes from assuming the hashes
  are random and independent, and even then it is only an approximation.

  What is proved here is the algebra from that formula to the usual sizing
  rule: with k = (m / n) * ln 2 hashes the rate is (1/2)^k, and to reach a
  target rate p you need m = -n * ln p / (ln 2)^2 bits.

  Not proved: that k = (m / n) * ln 2 is the best choice of k.
-/

namespace BloomFilter.Sizing

open Real

/-- The textbook approximation of the false-positive rate. Assumed, not derived. -/
noncomputable def fpApprox (m n k : ℝ) : ℝ :=
  (1 - exp (-(k * n / m))) ^ k

/-- the usual number of hashes for m bits and n keys -/
noncomputable def hashesFor (m n : ℝ) : ℝ :=
  m / n * log 2

/-- the usual number of bits for n keys and a target rate p -/
noncomputable def bitsFor (n p : ℝ) : ℝ :=
  -(n * log p) / (log 2) ^ 2

variable {m n p : ℝ}

-- with the usual number of hashes, each bit is on with "probability" 1/2
theorem exp_hashesFor (hm : 0 < m) (hn : 0 < n) :
    exp (-(hashesFor m n * n / m)) = 1 / 2 := by
  have h : hashesFor m n * n / m = log 2 := by
    unfold hashesFor
    field_simp
  rw [h, exp_neg, exp_log (by norm_num)]
  norm_num

/-- With k = (m / n) * ln 2 hashes, the approximate rate is (1/2)^k. -/
theorem fpApprox_hashesFor (hm : 0 < m) (hn : 0 < n) :
    fpApprox m n (hashesFor m n) = (1 / 2) ^ hashesFor m n := by
  rw [fpApprox, exp_hashesFor hm hn]
  norm_num

theorem bitsFor_pos (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) : 0 < bitsFor n p := by
  have hlog : log p < 0 := log_neg hp hp1
  have h2 : 0 < log 2 := log_pos (by norm_num)
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hn hlog)) (pow_pos h2 2)

-- for a target rate p this is log₂ (1/p) hashes
theorem hashesFor_bitsFor (hn : 0 < n) : hashesFor (bitsFor n p) n = -log p / log 2 := by
  have h2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  unfold hashesFor bitsFor
  field_simp

/-- The sizing rule: with `bitsFor n p` bits and the usual number of hashes,
the approximate rate is exactly the target p. -/
theorem fpApprox_bitsFor (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) :
    fpApprox (bitsFor n p) n (hashesFor (bitsFor n p) n) = p := by
  have h2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [fpApprox_hashesFor (bitsFor_pos hn hp hp1) hn, hashesFor_bitsFor hn,
    rpow_def_of_pos (by norm_num), one_div, log_inv]
  have : -log 2 * (-log p / log 2) = log p := by field_simp
  rw [this, exp_log hp]

-- halving the target rate costs n / ln 2 more bits, about 1.44 bits per key
theorem bitsFor_half (hp : 0 < p) : bitsFor n (p / 2) = bitsFor n p + n / log 2 := by
  have h2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  unfold bitsFor
  rw [log_div hp.ne' (by norm_num)]
  field_simp
  ring

end BloomFilter.Sizing
