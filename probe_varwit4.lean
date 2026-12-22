import Mathlib
import variance_th2

noncomputable section

open scoped BigOperators

namespace VarianceProbe4

-- 0. availability -----------------------------------------------------------

#check @VarianceTh2.chiQ
#check @VarianceTh2.hReduced
#check @VarianceTh2.BchiPsi_37_3
#check @VarianceTh2.corr3_37
#check @VarianceTh2.corr3_37_eq_h
#check @VarianceTh2.hReduced_neg111
#check @VarianceTh2.BchiPsi_37_3_eq_h
#check @VarianceTh2.v37_b3_variance
#check @VarianceTh2.v37_b3_Q
#check @VarianceTh2.T_3_37
#check @VarianceTh2.variance_th2_b2
#check @VarianceTh2.T_two
#check @VarianceTh2.v17_b2_value
#check @VarianceTh2.digitSumSq_eq_digitSum_of_le_one
#check @VarianceTh2.r3_d_two_le_one
#check @VarianceTh1Q.variance_th1_goal_unconditional
#check @legendreSym.quadratic_reciprocity_one_mod_four
#check @legendreSym.sq_one

-- 1. Dedekind sums via mod-reduction (symbolic) -------------------------------

example : DedekindStart.dedekindSum (37 : ℤ) 3 = 1 / 18 := by
  rw [← DedekindStart.dedekindSum_mod (37 : ℤ) (3 : ℤ)]
  rw [show (37 : ℤ) % 3 = 1 by norm_num]
  rw [DedekindStart.dedekindSum_basic 3]
  norm_num

example : DedekindStart.dedekindSum (37 : ℤ) 4 = 1 / 8 := by
  rw [← DedekindStart.dedekindSum_mod (37 : ℤ) (4 : ℤ)]
  rw [show (37 : ℤ) % 4 = 1 by norm_num]
  rw [DedekindStart.dedekindSum_basic 4]
  norm_num

example : VarianceStart.T 3 37 = 2 / 3 := by
  unfold VarianceStart.T
  rw [show DedekindStart.dedekindSum (37 : ℤ) (3 : ℤ) = 1 / 18 by
    rw [← DedekindStart.dedekindSum_mod (37 : ℤ) (3 : ℤ)]
    rw [show (37 : ℤ) % 3 = 1 by norm_num]
    rw [DedekindStart.dedekindSum_basic 3]
    norm_num]
  norm_num

example : VarianceStart.T 4 37 = 5 / 4 := by
  unfold VarianceStart.T
  rw [show DedekindStart.dedekindSum (37 : ℤ) (4 : ℤ) = 1 / 8 by
    rw [← DedekindStart.dedekindSum_mod (37 : ℤ) (4 : ℤ)]
    rw [show (37 : ℤ) % 4 = 1 by norm_num]
    rw [DedekindStart.dedekindSum_basic 4]
    norm_num]
  norm_num

-- 2. Integer sums (fixed expected values) ------------------------------------

example : GiriMean.giri_S 37 3 18 = 18 := by decide
example : GiriMean.giri_S 37 4 18 = 27 := by decide
example : VarianceStart.digitSumSqInt 37 3 18 = 34 := by decide
example : VarianceStart.digitSumSqInt 37 4 18 = 65 := by decide
example : GiriMean.giri_S 37 2 36 = 18 := by decide
example : VarianceStart.digitSumSqInt 37 2 36 = 18 := by decide

-- 3. Variance routes ----------------------------------------------------------

example : VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) = 8 / 9 := by
  have hl : (((18 : ℕ)) : ℚ) ≠ 0 := by norm_num
  rw [VarianceStart.variance_r3d_eq 37 3 18 hl]
  rw [show VarianceStart.digitSumSqInt 37 3 18 = 34 by decide,
    show GiriMean.giri_S 37 3 18 = 18 by decide]
  norm_num

example : VarianceStart.variance 18 (ConvS3Real.r3_d 37 4) = 49 / 36 := by
  have hl : (((18 : ℕ)) : ℚ) ≠ 0 := by norm_num
  rw [VarianceStart.variance_r3d_eq 37 4 18 hl]
  rw [show VarianceStart.digitSumSqInt 37 4 18 = 65 by decide,
    show GiriMean.giri_S 37 4 18 = 27 by decide]
  norm_num

example : VarianceStart.variance 36 (ConvS3Real.r3_d 37 2) = 1 / 4 := by
  have hl : (((36 : ℕ)) : ℚ) ≠ 0 := by norm_num
  rw [VarianceStart.variance_r3d_eq 37 2 36 hl]
  rw [show VarianceStart.digitSumSqInt 37 2 36 = 18 by decide,
    show GiriMean.giri_S 37 2 36 = 18 by decide]
  norm_num

-- 4. orderOf's ------------------------------------------------------------------

example : orderOf (2 : ZMod 37) = 36 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 36)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

example : orderOf (4 : ZMod 37) = 18 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

example : orderOf (2 : ZMod 41) = 20 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 20)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

-- 5. chiQ reciprocity -----------------------------------------------------------

lemma chiQ_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ℤ) :
    VarianceTh2.chiQ p (a : ZMod p) = ((legendreSym p a : ℤ) : ℂ) := by
  unfold VarianceTh2.chiQ legendreSym
  norm_num

example (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 1) :
    VarianceTh2.chiQ p (3 : ZMod p) * VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3) = 1 := by
  have hcast1 : VarianceTh2.chiQ p (3 : ZMod p)
      = ((legendreSym p (3 : ℤ) : ℤ) : ℂ) := by
    have h := chiQ_eq_legendreSym p (3 : ℤ)
    rwa [show ((3 : ℤ) : ZMod p) = (3 : ZMod p) by norm_num] at h
  have hcast2 : VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3)
      = ((legendreSym 3 (p : ℤ) : ℤ) : ℂ) := by
    have h := chiQ_eq_legendreSym 3 (p : ℤ)
    rwa [Int.cast_natCast] at h
  have h3ndvd : ¬ (3 : ℕ) ∣ p := by
    intro hd
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h
    · omega
    · omega
  have hpne : ((p : ℤ) : ZMod 3) ≠ 0 := by
    rw [Int.cast_natCast]
    intro hz
    exact h3ndvd ((ZMod.natCast_eq_zero_iff p 3).mp hz)
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4
    (by norm_num : (3 : ℕ) ≠ 2)
  have hsq := legendreSym.sq_one (p := 3) (a := (p : ℤ)) hpne
  rw [hcast1, hcast2]
  have hZ : legendreSym p (3 : ℤ) * legendreSym 3 (p : ℤ) = 1 := by
    rw [hrec, ← sq]
    exact hsq
  rw [← Int.cast_mul, hZ]
  norm_num

-- 6. hReduced(-148) timing ----------------------------------------------------

example : VarianceTh2.hReduced (-148) = 2 := by decide

end VarianceProbe4
