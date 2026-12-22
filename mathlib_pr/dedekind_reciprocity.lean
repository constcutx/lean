/-
Copyright (c) 2026 WMW contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WMW contributors
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dedekind sums: reciprocity and Sylvester's identity

The Dedekind sum of two integers `m`, `n` is

    s(m, n) = ∑_{k = 1}^{n - 1} ((k / n)) ((m * k / n)),

where `((x))` is the sawtooth function of Rademacher:

    ((x)) = x - ⌊x⌋ - 1 / 2  if `x ∉ ℤ`,   and   ((x)) = 0  otherwise.

This file defines the sawtooth function `sawtooth` via the standard nonnegative
residue `a % n` (which avoids case distinctions in the arguments), the Dedekind
sum `dedekindSum`, and proves:

* the elementary properties of `sawtooth` and `dedekindSum` (periodicity, oddness,
  reduction modulo `n`, the bound `|sawtooth n a| ≤ 1 / 2`);
* the classical formula `s(1, n) = (n - 1) * (n - 2) / (12 * n)`;
* **Sylvester's identity** `gapS a b = sylv a b` for coprime `a`, `b`, where
  `gapS` is the sum of the gaps `b * s - a * t` of the lattice points `(s, t)`
  below the line `b * x = a * y`, and `sylv` is Sylvester's polynomial
  `(a - 1) * (b - 1) * (2 * a * b - a - b - 1) / 12`;
* **the reciprocity law**
  `s(m, n) + s(n, m) = -1 / 4 + (m ^ 2 + n ^ 2 + 1) / (12 * m * n)`
  for coprime positive `m`, `n`.

## Main definitions

* `DedekindSum.sawtooth`: the sawtooth function `((a / n))`.
* `DedekindSum.dedekindSum`: the Dedekind sum `s(m, n)`.
* `DedekindSum.stair`, `DedekindSum.gapS`, `DedekindSum.sylv`: the staircase sum,
  the gap sum and Sylvester's polynomial.

## Main results

* `DedekindSum.dedekindSum_one_left`: `s(1, n) = (n - 1) * (n - 2) / (12 * n)`.
* `DedekindSum.gapS_eq_sylv`: Sylvester's identity.
* `DedekindSum.dedekindSum_reciprocity`: the Dedekind reciprocity law.

## References

* R. Dedekind, *Erläuterungen zu den Vorlesungen über Zahlentheorie* (1894).
* H. Rademacher, E. Grosswald, *Dedekind sums*, Carus Mathematical Monographs 16
  (1972).
* K. Girstmair, *Digit variance and Dedekind sums*, J. Number Theory 65 (1997)
  197–205.
-/

@[expose] public section

open scoped BigOperators

namespace DedekindSum

open Finset

/-! ## 1. The sawtooth function of Rademacher -/

/-- `sawtooth n a = ((a / n))` is the sawtooth function of Rademacher on `a / n`,
computed from the standard nonnegative residue `a % n`: it equals `0` when
`a % n = 0` and `(a % n) / n - 1 / 2` otherwise.

Note that for `n = 0` the definition is degenerate (`a % 0 = a` and division by zero
in `ℚ` gives `0`), so the nontrivial lemmas about `sawtooth` assume `0 < n`. -/
def sawtooth (n : ℕ) (a : ℤ) : ℚ :=
  if a % (n : ℤ) = 0 then 0 else ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) - 1 / 2

/-- `sawtooth` vanishes on multiples of `n`: `n ∣ a → ((a / n)) = 0`. -/
lemma sawtooth_of_dvd (n : ℕ) (a : ℤ) (h : (n : ℤ) ∣ a) : sawtooth n a = 0 := by
  simp [sawtooth, Int.dvd_iff_emod_eq_zero.mp h]

/-- Periodicity: `((a + n) / n) = ((a / n))`. -/
lemma sawtooth_add_n (n : ℕ) (a : ℤ) : sawtooth n (a + n) = sawtooth n a := by
  unfold sawtooth
  rw [Int.add_emod_right]

/-- Shifting by any multiple of `n`: `((a + n * j) / n) = ((a / n))`. -/
lemma sawtooth_add_mul (n : ℕ) (a j : ℤ) : sawtooth n (a + (n : ℤ) * j) = sawtooth n a := by
  unfold sawtooth
  rw [Int.add_mul_emod_self_left]

/-- Oddness of the sawtooth function: `((-a) / n) = -((a / n))` for `0 < n`. -/
lemma sawtooth_neg (n : ℕ) (hn : 0 < n) (a : ℤ) : sawtooth n (-a) = - sawtooth n a := by
  unfold sawtooth
  by_cases h : a % (n : ℤ) = 0
  · have hneg : (-a) % (n : ℤ) = 0 :=
      Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr (Int.dvd_iff_emod_eq_zero.mpr h))
    simp only [h, hneg, ↓reduceIte]
    norm_num
  · have hneg : (-a) % (n : ℤ) ≠ 0 := fun hc =>
      h (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mp (Int.dvd_iff_emod_eq_zero.mpr hc)))
    have hdvd : ¬ (n : ℤ) ∣ a := fun hd =>
      hneg (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr hd))
    simp only [h, hneg, ↓reduceIte]
    rw [Int.neg_emod, ite_eq_right hdvd, Int.natAbs_natCast]
    push_cast
    rw [sub_div, div_self]
    · ring
    · exact_mod_cast (ne_of_gt hn)

/-- Bound: `|((a / n))| ≤ 1 / 2` for `0 < n`. -/
lemma sawtooth_abs_le (n : ℕ) (hn : 0 < n) (a : ℤ) : |sawtooth n a| ≤ 1 / 2 := by
  by_cases h : a % (n : ℤ) = 0
  · simp [sawtooth, h]
  · have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hr0 : (0 : ℤ) ≤ a % (n : ℤ) := Int.emod_nonneg a hnz
    have hrn : a % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hn)
    have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    simp only [sawtooth, h, ↓reduceIte]
    rw [abs_le]
    constructor
    · have hge : (0 : ℚ) ≤ ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) :=
        div_nonneg (by exact_mod_cast hr0) hnq.le
      linarith
    · have hle : ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) ≤ 1 := by
        rw [div_le_one hnq]
        exact_mod_cast hrn.le
      linarith

/-- On the interval `0 < a < n` the sawtooth function equals
`((a / n)) = a / n - 1 / 2`. -/
lemma sawtooth_eq_of_pos_lt (n : ℕ) {a : ℤ} (ha0 : 0 < a) (han : a < (n : ℤ)) :
    sawtooth n a = (a : ℚ) / (n : ℚ) - 1 / 2 := by
  unfold sawtooth
  rw [Int.emod_eq_of_lt ha0.le han]
  simp [ne_of_gt ha0]

/-- The residue of a product depends only on the residue of the first factor:
`(m % n) * k % n = (m * k) % n`. -/
lemma emod_mul_mod_left (m k n : ℤ) : (m % n * k) % n = (m * k) % n := by
  calc (m % n * k) % n
      = ((m % n) % n * (k % n)) % n := by rw [Int.mul_emod]
    _ = (m % n * (k % n)) % n := by rw [Int.emod_emod]
    _ = (m * k) % n := by rw [Int.mul_emod m k n]

/-- `sawtooth` depends only on the residue class: `((m * k) / n) = (((m % n) * k) / n)`. -/
lemma sawtooth_mul_mod (n : ℕ) (m k : ℤ) : sawtooth n (m * k) = sawtooth n ((m % (n : ℤ)) * k) := by
  unfold sawtooth
  rw [← emod_mul_mod_left]

/-! ## 2. The Dedekind sum and its basic properties -/

/-- The Dedekind sum `s(m, n) = ∑_{k=1}^{n-1} ((k / n)) ((m * k) / n)` for `n : ℤ`
(for `n ≤ 0` the sum is empty and equals `0`). -/
def dedekindSum (m n : ℤ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (n.toNat - 1), sawtooth n.toNat (k : ℤ) * sawtooth n.toNat (m * (k : ℤ))

/-- `s(0, n) = 0`: every summand contains the factor `((0 * k) / n) = ((0)) = 0`. -/
lemma dedekindSum_zero (n : ℤ) : dedekindSum 0 n = 0 := by
  simp [dedekindSum, sawtooth]

/-- Periodicity in the first argument: `s(m + n, n) = s(m, n)`
(for `n ≤ 0` both sums are empty). -/
lemma dedekindSum_period (m n : ℤ) : dedekindSum (m + n) n = dedekindSum m n := by
  by_cases hn : 0 < n
  · have htoNat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
    unfold dedekindSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h1 : (m + n) * (k : ℤ) = m * (k : ℤ) + (n.toNat : ℤ) * (k : ℤ) := by
      rw [htoNat]; ring
    rw [h1, sawtooth_add_mul]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-- Oddness in the first argument: `s(-m, n) = -s(m, n)`. -/
lemma dedekindSum_neg (m n : ℤ) : dedekindSum (-m) n = - dedekindSum m n := by
  by_cases hn : 0 < n
  · have hN : 0 < n.toNat := by
      have : (0 : ℤ) < (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn.le]; exact hn
      exact_mod_cast this
    unfold dedekindSum
    trans ∑ k ∈ Finset.Icc 1 (n.toNat - 1),
        -(sawtooth n.toNat (k : ℤ) * sawtooth n.toNat (m * (k : ℤ)))
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [show (-m) * (k : ℤ) = -(m * (k : ℤ)) by ring, sawtooth_neg n.toNat hN (m * (k : ℤ))]
      ring
    · rw [Finset.sum_neg_distrib]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-- Reduction modulo `n`: `s(m % n, n) = s(m, n)`. -/
lemma dedekindSum_mod (m n : ℤ) : dedekindSum (m % n) n = dedekindSum m n := by
  by_cases hn : 0 < n
  · have htoNat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
    have hm : m % n = m % (n.toNat : ℤ) := by
      conv_lhs => rw [← htoNat]
    unfold dedekindSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hm, sawtooth_mul_mod n.toNat m (k : ℤ)]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-- Reflection symmetry: `s(n - m, n) = -s(m, n)` (the substitution
`k ↦ n - k` in the sum; equivalently `s(-m, n) = -s(m, n)` together with periodicity). -/
lemma dedekindSum_reflect (m n : ℤ) : dedekindSum (n - m) n = - dedekindSum m n := by
  by_cases hn : 0 < n
  · have hN : 0 < n.toNat := by
      have : (0 : ℤ) < (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn.le]; exact hn
      exact_mod_cast this
    have htoNat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
    unfold dedekindSum
    trans ∑ k ∈ Finset.Icc 1 (n.toNat - 1),
        -(sawtooth n.toNat (k : ℤ) * sawtooth n.toNat (m * (k : ℤ)))
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have h1 : (n - m) * (k : ℤ) = -(m * (k : ℤ)) + (n.toNat : ℤ) * (k : ℤ) := by
        rw [htoNat]; ring
      rw [h1, sawtooth_add_mul, sawtooth_neg n.toNat hN (m * (k : ℤ))]
      ring
    · rw [Finset.sum_neg_distrib]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-! ## 3. Auxiliary power sums -/

/-- `∑_{k=1}^{m} k = m * (m + 1) / 2` in `ℚ`. -/
lemma sum_range_succ_val (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℚ) + 1) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `∑_{k=1}^{m} k ^ 2 = m * (m + 1) * (2 * m + 1) / 6` in `ℚ`. -/
lemma sum_range_succ_sq (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℚ) + 1) ^ 2
      = (m : ℚ) * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The key sum `∑_{j=0}^{n-2} ((j + 1) / n - 1 / 2) ^ 2 = (n - 1) * (n - 2) / (12 * n)`. -/
lemma sum_range_centered_sq (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n - 1), (((j : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2
      = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hsucc : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by rw [hsub]; ring
  calc ∑ j ∈ Finset.range (n - 1), (((j : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2
      = ∑ j ∈ Finset.range (n - 1), ((1 / (n : ℚ)) ^ 2 * ((j : ℚ) + 1) ^ 2
          - (1 / (n : ℚ)) * ((j : ℚ) + 1) + 1 / 4) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = (1 / (n : ℚ)) ^ 2 * (∑ j ∈ Finset.range (n - 1), ((j : ℚ) + 1) ^ 2)
        - (1 / (n : ℚ)) * (∑ j ∈ Finset.range (n - 1), ((j : ℚ) + 1))
        + ((n - 1 : ℕ) : ℚ) * (1 / 4) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
        rw [sum_range_succ_sq, sum_range_succ_val, hsucc, hsub]
        field_simp
        ring

/-! ## 4. The classical formula for `s(1, n)` -/

/-- The classical formula for `m = 1`: `s(1, n) = (n - 1) * (n - 2) / (12 * n)` for all
`n : ℕ` (both sides vanish for `n = 0`).

For `1 ≤ k ≤ n - 1` we have `((k / n)) = k / n - 1 / 2`, hence
`s(1, n) = ∑_{k=1}^{n-1} (k / n - 1 / 2) ^ 2`, which evaluates to the stated value. -/
theorem dedekindSum_one_left (n : ℕ) :
    dedekindSum 1 (n : ℤ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · rw [hn0]
    norm_num [dedekindSum, sawtooth]
  · have hI : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      exact ⟨fun h => ⟨h.1, (Nat.le_sub_one_iff_lt hn).mp h.2⟩,
             fun h => ⟨h.1, (Nat.le_sub_one_iff_lt hn).mpr h.2⟩⟩
    have hcalc : dedekindSum 1 (n : ℤ)
        = ∑ k ∈ Finset.range (n - 1), (((k : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2 := by
      unfold dedekindSum
      rw [Int.toNat_natCast, hI, Finset.sum_Ico_eq_sum_range]
      simp only [one_mul]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : 1 + k < n := by
        have := Finset.mem_range.mp hk
        omega
      have h1 : (0 : ℤ) < ((1 + k : ℕ) : ℤ) := by positivity
      have h2 : ((1 + k : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hk'
      rw [sawtooth_eq_of_pos_lt n h1 h2]
      push_cast
      ring
    rw [hcalc, sum_range_centered_sq n hn]

/-! ## 5. Lattice points below a line: the gap sum and Sylvester's identity -/

/-- `Finset.Icc 1 (a - 1)` and `Finset.Ico 1 a` are the same set of naturals. -/
lemma icc_one_eq_ico (a : ℕ) : Finset.Icc 1 (a - 1) = Finset.Ico 1 a := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- A sum over `Finset.Icc 1 (a - 1)` rewritten as a sum over `Finset.range (a - 1)`
(shifting the index by one). -/
lemma sum_icc_one_eq_range (a : ℕ) (f : ℕ → ℚ) :
    (∑ s ∈ Finset.Icc 1 (a - 1), f s) = ∑ k ∈ Finset.range (a - 1), f (k + 1) := by
  rw [icc_one_eq_ico, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl (fun k _ => by rw [Nat.add_comm])

/-- A sum over `Finset.Icc 1 q` rewritten as a sum over `Finset.range q`. -/
lemma sum_icc_one_to (q : ℕ) (f : ℕ → ℚ) :
    (∑ t ∈ Finset.Icc 1 q, f t) = ∑ k ∈ Finset.range q, f (k + 1) := by
  have h : Finset.Icc 1 q = Finset.Ico 1 (q + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl (fun k _ => by rw [Nat.add_comm])

/-- `∑_{t = 1}^{q} t = q * (q + 1) / 2` in `ℚ`. -/
lemma sum_icc_one_id (q : ℕ) : (∑ t ∈ Finset.Icc 1 q, (t : ℚ)) = (q : ℚ) * ((q : ℚ) + 1) / 2 := by
  rw [sum_icc_one_to]
  have h2 : (∑ k ∈ Finset.range q, (↑(k + 1) : ℚ)) = ∑ k ∈ Finset.range q, ((k : ℚ) + 1) :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_val]

/-- `∑_{t = 1}^{q} t ^ 2 = q * (q + 1) * (2 * q + 1) / 6` in `ℚ`. -/
lemma sum_icc_one_sq (q : ℕ) :
    (∑ t ∈ Finset.Icc 1 q, (t : ℚ) ^ 2) = (q : ℚ) * ((q : ℚ) + 1) * (2 * (q : ℚ) + 1) / 6 := by
  rw [sum_icc_one_to]
  have h2 : (∑ k ∈ Finset.range q, (↑(k + 1) : ℚ) ^ 2) = ∑ k ∈ Finset.range q, ((k : ℚ) + 1) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_sq]

/-- `∑_{s = 1}^{a - 1} s = a * (a - 1) / 2` in `ℚ` for `1 ≤ a`. -/
lemma sum_icc_pred_id (a : ℕ) (ha : 1 ≤ a) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ)) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
  rw [sum_icc_one_eq_range]
  have h2 : (∑ k ∈ Finset.range (a - 1), (↑(k + 1) : ℚ))
      = ∑ k ∈ Finset.range (a - 1), ((k : ℚ) + 1) :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_val]
  have h : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  rw [h]; ring

/-- `∑_{s = 1}^{a - 1} s ^ 2 = a * (a - 1) * (2 * a - 1) / 6` in `ℚ` for `1 ≤ a`. -/
lemma sum_icc_pred_sq (a : ℕ) (ha : 1 ≤ a) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ) ^ 2)
      = (a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6 := by
  rw [sum_icc_one_eq_range]
  have h2 : (∑ k ∈ Finset.range (a - 1), (↑(k + 1) : ℚ) ^ 2)
      = ∑ k ∈ Finset.range (a - 1), ((k : ℚ) + 1) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_sq]
  have h : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  rw [h]; ring

/-- `∑_{s = 1}^{a - 1} s = ((a - 1) * a) / 2` in `ℚ` (natural-number form, also
valid for `a = 0`). -/
lemma sum_icc_pred_id_nat (a : ℕ) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ)) = (((a - 1) * a : ℕ) : ℚ) / 2 := by
  rcases Nat.eq_zero_or_pos a with h | ha
  · subst h; simp
  · rw [sum_icc_pred_id a ha]
    have h : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
    rw [Nat.cast_mul, h]
    ring

/-- `(Finset.Icc 1 (a - 1)).card = a - 1`. -/
lemma card_Icc_one (a : ℕ) : (Finset.Icc 1 (a - 1)).card = a - 1 := by
  have himg : Finset.Icc 1 (a - 1) = (Finset.range (a - 1)).image (fun k => k + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [himg, Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]

/-- `qval a b s = ⌊b * s / a⌋` as a rational number. -/
def qval (a b s : ℕ) : ℚ := (((b * s) / a : ℕ) : ℚ)

/-- The staircase sum
`stair a b = ∑_{s=1}^{a-1} (⌊b * s / a⌋ * (b * s) - a * ⌊b * s / a⌋ * (⌊b * s / a⌋ + 1) / 2)`.
For coprime `a`, `b` it equals `gapS a b`; this is the form in which the
Euclidean recursion is proved. -/
def stair (a b : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 (a - 1),
    (qval a b s * (b * s) - (a : ℚ) * qval a b s * (qval a b s + 1) / 2)

/-- The gap sum `gapS a b = ∑_{s=1}^{a-1} ∑_{t=1}^{b-1} max (b * s - a * t) 0`, the total
gap below the line `b * x = a * y` in the rectangle `[1, a - 1] × [1, b - 1]`. -/
def gapS (a b : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
    (if a * t < b * s then ((b * s - a * t : ℕ) : ℚ) else 0)

/-- Sylvester's polynomial `sylv a b = (a - 1) * (b - 1) * (2 * a * b - a - b - 1) / 12`. -/
def sylv (a b : ℕ) : ℚ :=
  ((a : ℚ) - 1) * ((b : ℚ) - 1) * (2 * (a : ℚ) * (b : ℚ) - (a : ℚ) - (b : ℚ) - 1) / 12

/-- For coprime `a`, `b` the staircase sum equals the gap sum. -/
lemma stair_eq_gapS (a b : ℕ) (hcop : Nat.Coprime a b) (hb : 1 ≤ b) :
    stair a b = gapS a b := by
  unfold stair gapS qval
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hs2 : s ≤ a - 1 := (Finset.mem_Icc.mp hs).2
  have hsa : s < a := by omega
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hndvd : ¬ a ∣ b * s := by
    intro hd
    have h1 : a ∣ s := hcop.dvd_of_dvd_mul_left hd
    have h0 : s = 0 := Nat.eq_zero_of_dvd_of_lt h1 hsa
    omega
  have hset : (Finset.Icc 1 (b - 1)).filter (fun t => a * t < b * s)
      = Finset.Icc 1 ((b * s) / a) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ht1, _⟩, hlt⟩
      refine ⟨ht1, ?_⟩
      rw [Nat.le_div_iff_mul_le ha0]
      rw [Nat.mul_comm]
      exact hlt.le
    · rintro ⟨ht1, hq⟩
      refine ⟨⟨ht1, ?_⟩, ?_⟩
      · have h2 : (b * s) / a < b := by
          rw [Nat.div_lt_iff_lt_mul ha0]
          exact Nat.mul_lt_mul_of_pos_left hsa hb0
        omega
      · have hle : t * a ≤ b * s := (Nat.le_div_iff_mul_le ha0).mp hq
        have hle' : a * t ≤ b * s := by rw [Nat.mul_comm a t]; exact hle
        have hne : t * a ≠ b * s := by
          intro heq
          exact hndvd ⟨t, by rw [← heq, Nat.mul_comm]⟩
        have hne' : a * t ≠ b * s := by rw [Nat.mul_comm a t]; exact hne
        exact lt_of_le_of_ne hle' hne'
  rw [← Finset.sum_filter, hset]
  have hterm : ∀ t ∈ Finset.Icc 1 ((b * s) / a),
      (((b * s - a * t : ℕ)) : ℚ) = (b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ) := by
    intro t ht
    have htq : t ≤ (b * s) / a := (Finset.mem_Icc.mp ht).2
    have hle : t * a ≤ b * s := (Nat.le_div_iff_mul_le ha0).mp htq
    have hle' : a * t ≤ b * s := by rw [Nat.mul_comm a t]; exact hle
    rw [Nat.cast_sub hle']
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, sum_icc_one_id]
  have hcard : (Finset.Icc 1 ((b * s) / a)).card = (b * s) / a := by
    have himg : Finset.Icc 1 ((b * s) / a)
        = (Finset.range ((b * s) / a)).image (fun k => k + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himg, Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]
  rw [hcard]
  simp only [nsmul_eq_mul]
  ring

/-- The gap sum is symmetric: `gapS a b = gapS b a` (transposition of the lattice). -/
lemma gapS_comm (a b : ℕ) : gapS a b = gapS b a := by
  have hpt : ∀ s t : ℕ,
      (if a * t < b * s then ((b * s - a * t : ℕ) : ℚ) else 0)
        = ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ))
          + (if b * s < a * t then ((a * t - b * s : ℕ) : ℚ) else 0) := by
    intro s t
    rcases lt_trichotomy (a * t) (b * s) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
      rw [Nat.cast_sub h.le]
      push_cast
      ring
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.ge)]
      have hcast : ((b : ℚ) * (s : ℚ)) = (a : ℚ) * (t : ℚ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, h]
      rw [hcast]
      ring
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
      rw [Nat.cast_sub (le_of_lt h)]
      push_cast
      ring
  have hzero : (∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
      ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ))) = 0 := by
    have hinner : ∀ s : ℕ, (∑ t ∈ Finset.Icc 1 (b - 1), ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ)))
        = ((b - 1 : ℕ) : ℚ) * ((b : ℚ) * (s : ℚ))
          - (a : ℚ) * (∑ t ∈ Finset.Icc 1 (b - 1), (t : ℚ)) := by
      intro s
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
      rw [nsmul_eq_mul, show ((Finset.Icc 1 (b - 1)).card : ℚ) = ((b - 1 : ℕ) : ℚ) from by
        rw [card_Icc_one]]
    rw [Finset.sum_congr rfl (fun s _ => hinner s)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [sum_icc_pred_id_nat a, sum_icc_pred_id_nat b]
    rw [nsmul_eq_mul, show ((Finset.Icc 1 (a - 1)).card : ℚ) = ((a - 1 : ℕ) : ℚ) from by
      rw [card_Icc_one]]
    push_cast
    ring
  calc gapS a b
      = ∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
          (((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ))
            + (if b * s < a * t then ((a * t - b * s : ℕ) : ℚ) else 0)) := by
        unfold gapS
        exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => hpt s t))
    _ = (∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
          ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ)))
        + (∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
          (if b * s < a * t then ((a * t - b * s : ℕ) : ℚ) else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ = gapS b a := by
        rw [hzero, zero_add]
        unfold gapS
        rw [Finset.sum_comm]

/-- Sylvester's polynomial is symmetric in its two arguments. -/
lemma sylv_comm (a b : ℕ) : sylv a b = sylv b a := by
  unfold sylv; ring

/-- Increment of Sylvester's polynomial along `c ↦ c + a`. -/
lemma sylv_step (a c : ℕ) :
    sylv a (c + a) - sylv a c
      = ((a : ℚ) - 1) * (a : ℚ) * ((c : ℚ) * (2 * (a : ℚ) - 1) + (a : ℚ) * ((a : ℚ) - 2)) / 6 := by
  unfold sylv; push_cast; ring

/-- `∑_{s = 1}^{a - 1} s * s = a * (a - 1) * (2 * a - 1) / 6` in `ℚ`. -/
lemma sum_icc_pred_mul_self (a : ℕ) (ha : 1 ≤ a) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ) * (s : ℚ))
      = (a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6 := by
  rw [← sum_icc_pred_sq a ha]
  exact Finset.sum_congr rfl (fun s _ => by ring)

/-- Increment of the staircase sum along `c ↦ c + a`; the increment matches the
one of Sylvester's polynomial (`sylv_step`). -/
lemma stair_step (a c : ℕ) (ha : 1 ≤ a) :
    stair a (c + a) = stair a c
      + ((a : ℚ) - 1) * (a : ℚ) * ((c : ℚ) * (2 * (a : ℚ) - 1) + (a : ℚ) * ((a : ℚ) - 2)) / 6 := by
  have ha0 : 0 < a := by omega
  have hdiv : ∀ s : ℕ, ((c + a) * s) / a = (c * s) / a + s := by
    intro s
    have h1 : (c + a) * s = c * s + s * a := by ring
    rw [h1, Nat.add_mul_div_right _ _ ha0]
  have hterm : ∀ s : ℕ,
      qval a (c + a) s * (((c + a : ℕ) : ℚ) * (s : ℚ))
          - (a : ℚ) * qval a (c + a) s * (qval a (c + a) s + 1) / 2
        = (qval a c s * ((c : ℚ) * (s : ℚ)) - (a : ℚ) * qval a c s * (qval a c s + 1) / 2)
          + ((c : ℚ) * (s : ℚ) * (s : ℚ) + (a : ℚ) / 2 * ((s : ℚ) * (s : ℚ) - (s : ℚ))) := by
    intro s
    have hq : qval a (c + a) s = qval a c s + (s : ℚ) := by
      unfold qval
      rw [hdiv s]
      push_cast
      ring
    rw [hq]
    push_cast
    ring
  have hquad : (∑ s ∈ Finset.Icc 1 (a - 1),
        ((c : ℚ) * (s : ℚ) * (s : ℚ) + (a : ℚ) / 2 * ((s : ℚ) * (s : ℚ) - (s : ℚ))))
      = ((c : ℚ) + (a : ℚ) / 2) * ((a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6)
        - (a : ℚ) / 2 * ((a : ℚ) * ((a : ℚ) - 1) / 2) := by
    have h1 : (∑ s ∈ Finset.Icc 1 (a - 1),
          ((c : ℚ) * (s : ℚ) * (s : ℚ) + (a : ℚ) / 2 * ((s : ℚ) * (s : ℚ) - (s : ℚ))))
        = ∑ s ∈ Finset.Icc 1 (a - 1),
          (((c : ℚ) + (a : ℚ) / 2) * ((s : ℚ) * (s : ℚ)) - (a : ℚ) / 2 * (s : ℚ)) :=
      Finset.sum_congr rfl (fun s _ => by ring)
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_icc_pred_mul_self a ha, sum_icc_pred_id a ha]
  unfold stair
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib, hquad]
  ring

/-- Iterated Euclidean step: `stair a (m * a + r)` is `stair a r` plus the
difference of the Sylvester polynomials. -/
lemma stair_chain (a m r : ℕ) (ha : 1 ≤ a) :
    stair a (m * a + r) = stair a r + (sylv a (m * a + r) - sylv a r) := by
  induction m with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      ring
  | succ m ih =>
      have h1 : (m + 1) * a + r = (m * a + r) + a := by ring
      have hstep := sylv_step a (m * a + r)
      rw [h1, stair_step a (m * a + r) ha, ih]
      linarith [hstep]

/-- The staircase sum equals Sylvester's polynomial (Euclidean recursion). -/
theorem stair_eq_sylv (a b : ℕ) (hcop : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    stair a b = sylv a b := by
  have key : ∀ N, ∀ a b : ℕ, a + b = N → Nat.Coprime a b → 1 ≤ a → 1 ≤ b →
      stair a b = sylv a b := by
    intro N
    refine Nat.strong_induction_on N ?_
    intro N ih a b hab hcop ha hb
    rcases eq_or_lt_of_le ha with h1 | ha2
    · subst h1
      simp [stair, sylv]
    rcases eq_or_lt_of_le hb with h2 | hb2
    · subst h2
      have hz : stair a 1 = 0 := by
        unfold stair
        refine Finset.sum_eq_zero (fun s hs => ?_)
        have hs2 : s ≤ a - 1 := (Finset.mem_Icc.mp hs).2
        have hsa : s < a := by omega
        have hq : s / a = 0 := Nat.div_eq_of_lt hsa
        simp [qval, hq]
      rw [hz]
      simp only [sylv]
      ring
    by_cases hab' : a < b
    · have hrpos : 0 < b % a := by
        rcases Nat.eq_zero_or_pos (b % a) with h | h
        · exfalso
          have hd : a ∣ b := Nat.dvd_of_mod_eq_zero h
          have h1 : a ∣ 1 := by
            have := Nat.dvd_gcd (dvd_refl a) hd
            rwa [hcop.gcd_eq_one] at this
          have h2 : a = 1 := Nat.dvd_one.mp h1
          omega
        · exact h
      have hrlt : b % a < a := Nat.mod_lt _ (by omega)
      have hbrec : (b / a) * a + b % a = b := by
        have h := Nat.div_add_mod b a
        rw [Nat.mul_comm a (b / a)] at h
        exact h
      have hcop' : Nat.Coprime a (b % a) := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec a b]
        exact hcop.gcd_eq_one
      have hlt : a + (b % a) < N := by omega
      have ih' := ih (a + b % a) hlt a (b % a) rfl hcop' ha hrpos
      calc stair a b
          = stair a ((b / a) * a + b % a) := by rw [hbrec]
        _ = stair a (b % a) + (sylv a ((b / a) * a + b % a) - sylv a (b % a)) :=
              stair_chain a (b / a) (b % a) ha
        _ = sylv a (b % a) + (sylv a ((b / a) * a + b % a) - sylv a (b % a)) := by rw [ih']
        _ = sylv a b := by rw [hbrec]; ring
    · have hne : b ≠ a := by
        intro h
        have hg : a.gcd a = 1 := by
          have hc := hcop.gcd_eq_one
          rw [h] at hc
          exact hc
        have hg2 := Nat.gcd_self a
        omega
      have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab') hne
      have hrpos : 0 < a % b := by
        rcases Nat.eq_zero_or_pos (a % b) with h | h
        · exfalso
          have hd : b ∣ a := Nat.dvd_of_mod_eq_zero h
          have h1 : b ∣ 1 := by
            have := Nat.dvd_gcd (dvd_refl b) hd
            rwa [hcop.symm.gcd_eq_one] at this
          have h2 : b = 1 := Nat.dvd_one.mp h1
          omega
        · exact h
      have hrec : (a / b) * b + a % b = a := by
        have h := Nat.div_add_mod a b
        rw [Nat.mul_comm b (a / b)] at h
        exact h
      have hmod : a % b < b := Nat.mod_lt _ (by omega)
      have hcop' : Nat.Coprime b (a % b) := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec b a]
        exact hcop.symm.gcd_eq_one
      have hlt : b + (a % b) < N := by omega
      have ih' := ih (b + a % b) hlt b (a % b) rfl hcop' hb hrpos
      have hsymm : stair a b = stair b a := by
        rw [stair_eq_gapS a b hcop hb, gapS_comm a b, ← stair_eq_gapS b a hcop.symm ha]
      calc stair a b = stair b a := hsymm
        _ = stair b ((a / b) * b + a % b) := by rw [hrec]
        _ = stair b (a % b) + (sylv b ((a / b) * b + a % b) - sylv b (a % b)) :=
              stair_chain b (a / b) (a % b) hb
        _ = sylv b (a % b) + (sylv b ((a / b) * b + a % b) - sylv b (a % b)) := by rw [ih']
        _ = sylv a b := by rw [hrec, sylv_comm b a]; ring
  exact key (a + b) a b rfl hcop ha hb

/-- **Sylvester's identity**: for coprime `a`, `b` the gap sum equals Sylvester's polynomial. -/
theorem gapS_eq_sylv (a b : ℕ) (hcop : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gapS a b = sylv a b := by
  rw [← stair_eq_gapS a b hcop hb]
  exact stair_eq_sylv a b hcop ha hb

/-! ## 6. Reduction of the Dedekind sum to `gapS` -/

/-- `((k / n)) = k / n - 1 / 2` on `0 < k < n`. -/
lemma sawtooth_n_cast (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    sawtooth n (k : ℤ) = (k : ℚ) / (n : ℚ) - 1 / 2 := by
  rw [sawtooth_eq_of_pos_lt n (by exact_mod_cast hk) (by exact_mod_cast hkn)]
  push_cast
  ring

/-- The sawtooth values over a full period sum to zero:
`∑_{k = 1}^{n - 1} ((k / n)) = 0`. -/
lemma sum_sawtooth_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ)) = 0 := by
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have h1 : (∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ))
      = ∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℚ) / (n : ℚ) - 1 / 2) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact sawtooth_n_cast n k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)
  rw [h1]
  have h3 : (∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℚ) / (n : ℚ) - 1 / 2))
      = ∑ k ∈ Finset.Icc 1 (n - 1), ((1 / (n : ℚ)) * (k : ℚ) - 1 / 2) :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    card_Icc_one, sum_icc_pred_id_nat]
  push_cast
  field_simp
  ring

/-- `⌊m * k / n⌋` as a sum of indicators: `#{i ∈ [1, m - 1] : n * i < m * k}`. -/
lemma div_eq_sum_ind (m n k : ℕ) (hcop : Nat.Coprime m n) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 (n - 1)) :
    (((m * k) / n : ℕ) : ℚ)
      = ∑ i ∈ Finset.Icc 1 (m - 1), (if n * i < m * k then (1 : ℚ) else 0) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
  have hkn : k < n := by omega
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hndvd : ¬ n ∣ m * k := by
    intro hd
    have h1 : n ∣ k := hcop.symm.dvd_of_dvd_mul_right (by rwa [Nat.mul_comm] at hd)
    have h0 : k = 0 := Nat.eq_zero_of_dvd_of_lt h1 hkn
    omega
  have hset : (Finset.Icc 1 (m - 1)).filter (fun i => n * i < m * k)
      = Finset.Icc 1 ((m * k) / n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, _⟩, hlt⟩
      refine ⟨hi1, ?_⟩
      rw [Nat.le_div_iff_mul_le hn0]
      rw [Nat.mul_comm]
      exact hlt.le
    · rintro ⟨hi1, hq⟩
      refine ⟨⟨hi1, ?_⟩, ?_⟩
      · have h2 : (m * k) / n < m := by
          rw [Nat.div_lt_iff_lt_mul hn0]
          exact Nat.mul_lt_mul_of_pos_left hkn hm0
        omega
      · have hle : i * n ≤ m * k := (Nat.le_div_iff_mul_le hn0).mp hq
        have hle' : n * i ≤ m * k := by rw [Nat.mul_comm n i]; exact hle
        have hne : n * i ≠ m * k := by
          intro heq
          exact hndvd ⟨i, by rw [heq]⟩
        exact lt_of_le_of_ne hle' hne
  have hbool : (∑ i ∈ Finset.Icc 1 (m - 1), (if n * i < m * k then (1 : ℚ) else 0))
      = ((Finset.Icc 1 ((m * k) / n)).card : ℚ) := by
    rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hbool]
  have hc : (Finset.Icc 1 ((m * k) / n)).card = (m * k) / n := by
    simp
  rw [hc]

/-- Shift identity `((m * k / n)) = m * ((k / n)) - ⌊m * k / n⌋ + (m - 1) / 2`. -/
lemma sawtooth_mul_shift (m n k : ℕ) (hcop : Nat.Coprime m n) (hn : 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 (n - 1)) :
    sawtooth n ((m : ℤ) * (k : ℤ))
      = (m : ℚ) * sawtooth n (k : ℤ) - (((m * k) / n : ℕ) : ℚ) + ((m : ℚ) - 1) / 2 := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
  have hkn : k < n := by omega
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have hndvd : ¬ n ∣ m * k := by
    intro hd
    have h1 : n ∣ k := hcop.symm.dvd_of_dvd_mul_right (by rwa [Nat.mul_comm] at hd)
    have h0 : k = 0 := Nat.eq_zero_of_dvd_of_lt h1 hkn
    omega
  have hkmod : (k : ℤ) % (n : ℤ) ≠ 0 := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hkn]
    exact_mod_cast (by omega : k ≠ 0)
  have hmkmod : ((m * k : ℕ) : ℤ) % (n : ℤ) ≠ 0 := by
    rw [← Int.natCast_emod]
    intro h
    exact hndvd (Nat.dvd_of_mod_eq_zero (by exact_mod_cast h))
  have hsplit : (m : ℤ) * (k : ℤ) = ((m * k : ℕ) : ℤ) := by push_cast; ring
  unfold sawtooth
  rw [hsplit, ite_eq_right hmkmod, ite_eq_right hkmod, ← Int.natCast_emod, ← Int.natCast_emod,
    Nat.mod_eq_of_lt hkn, Nat.mod_eq_sub_mul_div]
  push_cast
  have hle : n * ((m * k) / n) ≤ m * k := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (m * k) n
  rw [Nat.cast_sub hle]
  push_cast
  field_simp
  ring

-- Auxiliary: sums of indicators over all pairs.
/-- The two complementary indicators over all pairs count each pair exactly once:
`∑ (1_{n * i < m * k} + 1_{m * k < n * i}) = (m - 1) * (n - 1)`. -/
lemma ind_sum_eq (m n : ℕ) (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        ((if n * i < m * k then (1 : ℚ) else 0) + (if m * k < n * i then (1 : ℚ) else 0)))
      = (((m - 1) * (n - 1) : ℕ) : ℚ) := by
  have hp : ∀ k ∈ Finset.Icc 1 (n - 1), ∀ i ∈ Finset.Icc 1 (m - 1),
      ((if n * i < m * k then (1 : ℚ) else 0) + (if m * k < n * i then (1 : ℚ) else 0)) = 1 := by
    intro k hk i hi
    have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hi2 : i ≤ m - 1 := (Finset.mem_Icc.mp hi).2
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hne : n * i ≠ m * k := by
      intro h
      have hd : m ∣ n * i := ⟨k, h⟩
      have h1 : m ∣ i := hcop.dvd_of_dvd_mul_left hd
      have h0 : i = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      omega
    rcases lt_trichotomy (n * i) (m * k) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; norm_num
    · exact absurd h hne
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; norm_num
  rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i hi => hp k hk i hi))]
  have h2 : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ _i ∈ Finset.Icc 1 (m - 1), (1 : ℚ))
      = ((Finset.Icc 1 (n - 1)).card : ℚ) * ((Finset.Icc 1 (m - 1)).card : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2, card_Icc_one n, card_Icc_one m]
  push_cast
  ring

/-- The same with weight `i`:
`∑ (i * 1_{n * i < m * k} + i * 1_{m * k < n * i}) = (n - 1) * ∑ i`. -/
lemma ind_weight_eq (m n : ℕ) (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        ((if n * i < m * k then (i : ℚ) else 0) + (if m * k < n * i then (i : ℚ) else 0)))
      = ((n - 1 : ℕ) : ℚ) * (∑ i ∈ Finset.Icc 1 (m - 1), (i : ℚ)) := by
  have hp : ∀ k ∈ Finset.Icc 1 (n - 1), ∀ i ∈ Finset.Icc 1 (m - 1),
      ((if n * i < m * k then (i : ℚ) else 0) + (if m * k < n * i then (i : ℚ) else 0))
        = (i : ℚ) := by
    intro k hk i hi
    have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hi2 : i ≤ m - 1 := (Finset.mem_Icc.mp hi).2
    have hne : n * i ≠ m * k := by
      intro h
      have hd : m ∣ n * i := ⟨k, h⟩
      have h1 : m ∣ i := hcop.dvd_of_dvd_mul_left hd
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have h0 : i = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      omega
    rcases lt_trichotomy (n * i) (m * k) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; ring
    · exact absurd h hne
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
  rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i hi => hp k hk i hi))]
  rw [Finset.sum_const, nsmul_eq_mul, card_Icc_one n]

/-- Reduction of the Dedekind sum to the gap sum (the key computation of §6):
`∑_{k < n} ((k / n)) * ⌊m * k / n⌋ + ∑_{i < m} ((i / m)) * ⌊n * i / m⌋ = gapS n m / (m * n)`. -/
theorem sawtooth_sum_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ) * (((m * k) / n : ℕ) : ℚ))
      + (∑ i ∈ Finset.Icc 1 (m - 1), sawtooth m (i : ℤ) * (((n * i) / m : ℕ) : ℚ))
      = gapS n m / ((m : ℚ) * (n : ℚ)) := by
  have hmq : (m : ℚ) ≠ 0 := by
    have : (0 : ℕ) < m := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  set Y : ℚ := (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
      (if n * i < m * k then (k : ℚ) else 0)) with hY
  set Z : ℚ := (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
      (if n * i < m * k then (i : ℚ) else 0)) with hZdef
  set X : ℚ := (∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
      (if m * k < n * i then (i : ℚ) else 0)) with hX
  set S1 : ℚ := (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
      (if n * i < m * k then (1 : ℚ) else 0)) with hS1
  set S2 : ℚ := (∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
      (if m * k < n * i then (1 : ℚ) else 0)) with hS2
  have hA1 : (∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ) * (((m * k) / n : ℕ) : ℚ))
      = Y / (n : ℚ) - S1 / 2 := by
    have e1 : (∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ) * (((m * k) / n : ℕ) : ℚ))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            (if n * i < m * k then sawtooth n (k : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [div_eq_sum_ind m n k hcop hm hn hk, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : n * i < m * k
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [e1]
    have e2 : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if n * i < m * k then sawtooth n (k : ℤ) else 0))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            ((1 / (n : ℚ)) * (if n * i < m * k then (k : ℚ) else 0)
              - (1 / 2) * (if n * i < m * k then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i _ => ?_))
      by_cases h : n * i < m * k
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        rw [sawtooth_n_cast n k (Finset.mem_Icc.mp hk).1
          (by have := (Finset.mem_Icc.mp hk).2; omega)]
        ring
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        ring
    rw [e2]
    simp only [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [← hY, ← hS1]
    ring
  have hA2 : (∑ i ∈ Finset.Icc 1 (m - 1), sawtooth m (i : ℤ) * (((n * i) / m : ℕ) : ℚ))
      = X / (m : ℚ) - S2 / 2 := by
    have e1 : (∑ i ∈ Finset.Icc 1 (m - 1), sawtooth m (i : ℤ) * (((n * i) / m : ℕ) : ℚ))
        = ∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
            (if m * k < n * i then sawtooth m (i : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [div_eq_sum_ind n m i hcop.symm hn hm hi, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases h : m * k < n * i
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [e1]
    have e2 : (∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
          (if m * k < n * i then sawtooth m (i : ℤ) else 0))
        = ∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
            ((1 / (m : ℚ)) * (if m * k < n * i then (i : ℚ) else 0)
              - (1 / 2) * (if m * k < n * i then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun k _ => ?_))
      by_cases h : m * k < n * i
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        rw [sawtooth_n_cast m i (Finset.mem_Icc.mp hi).1
          (by have := (Finset.mem_Icc.mp hi).2; omega)]
        ring
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        ring
    rw [e2]
    simp only [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [← hX, ← hS2]
    ring
  have hgap : gapS n m = (m : ℚ) * Y - (n : ℚ) * Z := by
    unfold gapS
    have e1 : (∑ s ∈ Finset.Icc 1 (n - 1), ∑ t ∈ Finset.Icc 1 (m - 1),
          (if n * t < m * s then ((m * s - n * t : ℕ) : ℚ) else 0))
        = ∑ s ∈ Finset.Icc 1 (n - 1), ∑ t ∈ Finset.Icc 1 (m - 1),
            ((m : ℚ) * (if n * t < m * s then (s : ℚ) else 0)
              - (n : ℚ) * (if n * t < m * s then (t : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
      by_cases h : n * t < m * s
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        rw [Nat.cast_sub h.le]
        push_cast
        ring
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        ring
    rw [e1]
    simp only [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [← hY, ← hZdef]
  have hS : S1 + S2 = (((m - 1) * (n - 1) : ℕ) : ℚ) := by
    have hs2 : S2 = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        (if m * k < n * i then (1 : ℚ) else 0) := by rw [hS2, Finset.sum_comm]
    rw [hS1, hs2]
    have hcomb : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if n * i < m * k then (1 : ℚ) else 0))
        + (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if m * k < n * i then (1 : ℚ) else 0))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if n * i < m * k then (1 : ℚ) else 0)
              + (if m * k < n * i then (1 : ℚ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.sum_add_distrib).symm)
    rw [hcomb]
    exact ind_sum_eq m n hcop
  have hXZ2 : X + Z = (((m - 1) * (n - 1) : ℕ) : ℚ) * (m : ℚ) / 2 := by
    have hx2 : X = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        (if m * k < n * i then (i : ℚ) else 0) := by rw [hX, Finset.sum_comm]
    rw [hx2, hZdef]
    have hcomb : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if m * k < n * i then (i : ℚ) else 0))
        + (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if n * i < m * k then (i : ℚ) else 0))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if n * i < m * k then (i : ℚ) else 0)
              + (if m * k < n * i then (i : ℚ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => add_comm _ _)
    rw [hcomb, ind_weight_eq m n hcop, sum_icc_pred_id m hm]
    have hc : (((n - 1 : ℕ)) : ℚ) * ((m : ℚ) * ((m : ℚ) - 1) / 2)
        = (((m - 1) * (n - 1) : ℕ) : ℚ) * (m : ℚ) / 2 := by
      rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
      ring
    rw [hc]
  rw [hA1, hA2, hgap]
  have hrhs : ((m : ℚ) * Y - (n : ℚ) * Z) / ((m : ℚ) * (n : ℚ))
      = Y / (n : ℚ) - Z / (m : ℚ) := by
    field_simp
  rw [hrhs]
  have hXZ : X / (m : ℚ) + Z / (m : ℚ) = (S1 + S2) / 2 := by
    rw [← add_div, hXZ2, hS]
    field_simp
  linarith [hXZ]


/-! ## 7. The reciprocity law -/

/-- First half of the reciprocity step: `s(m, n) = m * s(1, n) - ∑_k ((k / n)) ⌊m * k / n⌋`. -/
lemma dedekindSum_half (m n : ℕ) (_hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    dedekindSum (m : ℤ) (n : ℤ)
      = (m : ℚ) * dedekindSum 1 (n : ℤ)
        - ∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ) * (((m * k) / n : ℕ) : ℚ) := by
  have hd : dedekindSum (m : ℤ) (n : ℤ)
      = ∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ) * sawtooth n ((m : ℤ) * (k : ℤ)) := by
    unfold dedekindSum
    rw [Int.toNat_natCast]
  have hd1 : dedekindSum 1 (n : ℤ)
      = ∑ k ∈ Finset.Icc 1 (n - 1), sawtooth n (k : ℤ) * sawtooth n (k : ℤ) := by
    unfold dedekindSum
    rw [Int.toNat_natCast]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp
  rw [hd, hd1]
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      sawtooth n (k : ℤ) * sawtooth n ((m : ℤ) * (k : ℤ))
        = (m : ℚ) * (sawtooth n (k : ℤ) * sawtooth n (k : ℤ))
          - sawtooth n (k : ℤ) * (((m * k) / n : ℕ) : ℚ)
          + ((m : ℚ) - 1) / 2 * sawtooth n (k : ℤ) := by
    intro k hk
    rw [sawtooth_mul_shift m n k hcop hn hk]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sawtooth_eq_zero n hn]
  ring

/-- Key step of the reciprocity proof:
`s(m, n) + s(n, m) = m * s(1, n) + n * s(1, m) - gapS n m / (m * n)`. -/
theorem dedekindSum_add_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    dedekindSum (m : ℤ) (n : ℤ) + dedekindSum (n : ℤ) (m : ℤ)
      = (m : ℚ) * dedekindSum 1 (n : ℤ) + (n : ℚ) * dedekindSum 1 (m : ℤ)
        - gapS n m / ((m : ℚ) * (n : ℚ)) := by
  have h1 := dedekindSum_half m n hm hn hcop
  have h2 := dedekindSum_half n m hn hm hcop.symm
  have h3 := sawtooth_sum_eq m n hm hn hcop
  linarith

/-- The Dedekind reciprocity law for coprime natural numbers `m, n ≥ 1`. -/
theorem dedekindSum_reciprocity_nat (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    dedekindSum (m : ℤ) (n : ℤ) + dedekindSum (n : ℤ) (m : ℤ)
      = -1 / 4 + ((m : ℚ) ^ 2 + (n : ℚ) ^ 2 + 1) / (12 * (m : ℚ) * (n : ℚ)) := by
  rw [dedekindSum_add_eq m n hm hn hcop]
  rw [gapS_eq_sylv n m hcop.symm hn hm, dedekindSum_one_left n, dedekindSum_one_left m]
  unfold sylv
  have hmq : (m : ℚ) ≠ 0 := by
    have : (0 : ℕ) < m := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  field_simp
  ring

/-- **The Dedekind reciprocity law**: for coprime positive integers `m` and `n`,

    s(m, n) + s(n, m) = -1 / 4 + (m ^ 2 + n ^ 2 + 1) / (12 * m * n). -/
theorem dedekindSum_reciprocity (m n : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hcop : IsCoprime m n) :
    dedekindSum m n + dedekindSum n m
      = -1 / 4 + ((m : ℚ) ^ 2 + (n : ℚ) ^ 2 + 1) / (12 * (m : ℚ) * (n : ℚ)) := by
  have hm' : ((m.natAbs : ℕ) : ℤ) = m := by
    rw [Int.natAbs_of_nonneg hm.le]
  have hn' : ((n.natAbs : ℕ) : ℤ) = n := by
    rw [Int.natAbs_of_nonneg hn.le]
  have hcop' : Nat.Coprime m.natAbs n.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hm1 : 1 ≤ m.natAbs := by
    have : (0 : ℤ) < ((m.natAbs : ℕ) : ℤ) := by rw [hm']; exact hm
    exact_mod_cast this
  have hn1 : 1 ≤ n.natAbs := by
    have : (0 : ℤ) < ((n.natAbs : ℕ) : ℤ) := by rw [hn']; exact hn
    exact_mod_cast this
  have h := dedekindSum_reciprocity_nat m.natAbs n.natAbs hm1 hn1 hcop'
  rw [hm', hn'] at h
  have hmq : (((m.natAbs : ℕ)) : ℚ) = (m : ℚ) := by
    have h' := congrArg (fun z : ℤ => (z : ℚ)) hm'
    simpa using h'
  have hnq : (((n.natAbs : ℕ)) : ℚ) = (n : ℚ) := by
    have h' := congrArg (fun z : ℤ => (z : ℚ)) hn'
    simpa using h'
  rw [← hmq, ← hnq]
  exact h

end DedekindSum
