/-
Copyright (c) 2026 WMW contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WMW contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Ring

/-!
# The alternating-sum telescope for a complemented half-period

Let `d : ℕ → ℤ` be a sequence of "digits" and let `c : ℤ` be a constant. If the second
half of a block of length `2 * m` is the `c`-complement of its first half, i.e.
`d (m + i) = c - d i` for `i < m`, then the alternating sum over the block telescopes:

* if the half-length `m = 2 * k` is **even** (block length `4 * k`), then
  `∑_{i < 4k} d i * (-1)^i = 0` (`sum_alternating_eq_zero_of_compl`);
* if the half-length `m = 2 * k + 1` is **odd** (block length `4 * k + 2`), then
  `∑_{i < 4k+2} d i * (-1)^i = ∑_{i < 2k+1} (2 * d i - c) * (-1)^i`
  (`sum_alternating_eq_of_compl_odd`).

For base-`b` digits (`d i ≤ b - 1`, complement `b - 1 - d i`) these are stated as
`midy_telescope` and `midy_reduce`.

These are the algebraic cores of Midy's theorem: when the period of `1 / p` in base
`b` has even length and its second half is the digitwise `(b - 1)`-complement of the
first half (which happens e.g. when the period is divisible by `4`), the period is a
"cyclic number" and the alternating digit sums satisfy the identities above. The
relation `∑_{i < T} d i * (-1)^i = -(b + 1) * h(-p)` to the class number `ℚ(√-p)` is
classical (Girstmair); the present file only contains the finite-sum algebra.

## Main results

* `sum_alternating_eq_zero_of_compl`
* `sum_alternating_eq_of_compl_odd`
* `midy_telescope`, `midy_reduce` (base-`b` digit versions)

## Tags

Midy's theorem, digits, alternating sum, telescoping
-/

@[expose] public section

open Finset

-- ============================================================
-- §1. Sign lemmas for `(-1) ^ i`
-- ============================================================

/-- `(-1) ^ (2 * m) = 1`. -/
lemma neg_one_pow_two_mul (m : ℕ) : (-1 : ℤ) ^ (2 * m) = 1 := by
  rw [pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]

/-- A shift by an even number does not change `(-1) ^ i`. -/
lemma neg_one_pow_add_two_mul (i m : ℕ) : (-1 : ℤ) ^ (i + 2 * m) = (-1 : ℤ) ^ i := by
  rw [pow_add, neg_one_pow_two_mul, mul_one]

/-- `(-1) ^ (i + 1) = -((-1) ^ i)`. -/
lemma neg_one_pow_add_one (i : ℕ) : (-1 : ℤ) ^ (i + 1) = -((-1 : ℤ) ^ i) := by
  rw [pow_succ]
  ring

/-- A shift by an odd number changes the sign. -/
lemma neg_one_pow_add_two_mul_add_one (i k : ℕ) :
    (-1 : ℤ) ^ (i + (2 * k + 1)) = -((-1 : ℤ) ^ i) := by
  rw [show i + (2 * k + 1) = i + 2 * k + 1 by omega]
  rw [neg_one_pow_add_one, pow_add, neg_one_pow_two_mul, mul_one]

/-- The alternating sum of the signs over an even number of terms vanishes. -/
lemma sum_neg_one_pow_two_mul (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (-1 : ℤ) ^ i = 0 := by
  have hg := geom_sum_mul (x := (-1 : ℤ)) (n := 2 * k)
  have hz : (∑ i ∈ Finset.range (2 * k), (-1 : ℤ) ^ i) * ((-1 : ℤ) - 1) = 0 := by
    rw [hg, neg_one_pow_two_mul]
    norm_num
  rcases mul_eq_zero.mp hz with hS | hneg
  · exact hS
  · norm_num at hneg

-- ============================================================
-- §2. Telescoping of a complemented half (integer form)
-- ============================================================

/-- **Even halving.** If the second half of the block of length `2 * (2 * k)` is the
`c`-complement of the first half, then the alternating sum over the block vanishes
(after telescoping, it is `c` times the alternating sum of `2 * k` signs, which is
`0`). -/
theorem sum_alternating_eq_zero_of_compl (c : ℤ) (k : ℕ) (d : ℕ → ℤ)
    (hcomp : ∀ i, i < 2 * k → d (2 * k + i) = c - d i) :
    ∑ i ∈ Finset.range (4 * k), d i * (-1 : ℤ) ^ i = 0 := by
  rw [show 4 * k = 2 * k + 2 * k by omega]
  rw [Finset.sum_range_add]
  have hsecond : (∑ i ∈ Finset.range (2 * k), d (2 * k + i) * (-1 : ℤ) ^ (2 * k + i))
      = ∑ i ∈ Finset.range (2 * k), (c - d i) * (-1 : ℤ) ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcomp i (Finset.mem_range.mp hi)]
    rw [show 2 * k + i = i + 2 * k by omega]
    rw [neg_one_pow_add_two_mul]
  rw [hsecond, ← Finset.sum_add_distrib]
  calc (∑ i ∈ Finset.range (2 * k),
          (d i * (-1 : ℤ) ^ i + (c - d i) * (-1 : ℤ) ^ i))
      = ∑ i ∈ Finset.range (2 * k), c * (-1 : ℤ) ^ i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = c * ∑ i ∈ Finset.range (2 * k), (-1 : ℤ) ^ i := by rw [Finset.mul_sum]
    _ = 0 := by rw [sum_neg_one_pow_two_mul k, mul_zero]

/-- **Odd halving.** If the second half of the block of length `2 * (2 * k + 1)` is the
`c`-complement of the first half, then the sign flips between the halves and the
alternating sum reduces to the weighted half-period sum
`∑_{i < 2k+1} (2 * d i - c) * (-1)^i`. -/
theorem sum_alternating_eq_of_compl_odd (c : ℤ) (k : ℕ) (d : ℕ → ℤ)
    (hcomp : ∀ i, i < 2 * k + 1 → d (2 * k + 1 + i) = c - d i) :
    ∑ i ∈ Finset.range (2 * (2 * k + 1)), d i * (-1 : ℤ) ^ i
      = ∑ i ∈ Finset.range (2 * k + 1), (2 * d i - c) * (-1 : ℤ) ^ i := by
  rw [show 2 * (2 * k + 1) = (2 * k + 1) + (2 * k + 1) by omega]
  rw [Finset.sum_range_add]
  have hsecond : (∑ i ∈ Finset.range (2 * k + 1),
        d (2 * k + 1 + i) * (-1 : ℤ) ^ (2 * k + 1 + i))
      = ∑ i ∈ Finset.range (2 * k + 1), (c - d i) * (-(-1 : ℤ) ^ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcomp i (Finset.mem_range.mp hi)]
    rw [show 2 * k + 1 + i = i + (2 * k + 1) by omega]
    rw [neg_one_pow_add_two_mul_add_one]
  rw [hsecond, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- ============================================================
-- §3. Base-`b` digit versions
-- ============================================================

/-- **Midy telescope.** Let `d` be the digit sequence of a period of length `4 * k` in
base `b` (`d i ≤ b - 1`) whose second half is the digitwise complement of the first
half, `d (2 * k + i) = b - 1 - d i`. Then the alternating digit sum of the period
vanishes:
`∑_{i < 4k} d i * (-1)^i = 0`. -/
theorem midy_telescope (b k : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, d i ≤ b - 1)
    (hcomp : ∀ i, i < 2 * k → d (2 * k + i) = b - 1 - d i) :
    ∑ i ∈ Finset.range (4 * k), (d i : ℤ) * (-1 : ℤ) ^ i = 0 := by
  refine sum_alternating_eq_zero_of_compl ((b - 1 : ℕ) : ℤ) k (fun i => (d i : ℤ)) ?_
  intro i hi
  rw [hcomp i hi]
  rw [Nat.cast_sub (hd i)]

/-- **Midy reduction.** Let `d` be the digit sequence of a period of length
`2 * (2 * k + 1)` in base `b` whose second half is the digitwise complement of the
first half. Then the alternating digit sum of the period equals the weighted
half-period sum `∑_{i < 2k+1} (2 * d i - (b - 1)) * (-1)^i`. -/
theorem midy_reduce (b k : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, d i ≤ b - 1)
    (hcomp : ∀ i, i < 2 * k + 1 → d (2 * k + 1 + i) = b - 1 - d i) :
    ∑ i ∈ Finset.range (2 * (2 * k + 1)), (d i : ℤ) * (-1 : ℤ) ^ i
      = ∑ i ∈ Finset.range (2 * k + 1),
          (2 * (d i : ℤ) - ((b - 1 : ℕ) : ℤ)) * (-1 : ℤ) ^ i := by
  refine sum_alternating_eq_of_compl_odd ((b - 1 : ℕ) : ℤ) k (fun i => (d i : ℤ)) ?_
  intro i hi
  rw [hcomp i hi]
  rw [Nat.cast_sub (hd i)]
