import Mathlib
import variance_th2

noncomputable section

open scoped BigOperators

namespace VarianceProbe2

-- 1. Dedekind sums via explicit evaluation ----------------------------------

example : DedekindStart.dedekindSum (37 : ℤ) 3 = 1 / 18 := by
  unfold DedekindStart.dedekindSum
  rw [show (Finset.Icc (1 : ℤ) (((3 : ℤ)).toNat - 1)) = ({1, 2} : Finset ℤ) by decide]
  norm_num [DedekindStart.saw]

example : DedekindStart.dedekindSum (37 : ℤ) 4 = 1 / 8 := by
  unfold DedekindStart.dedekindSum
  rw [show (Finset.Icc (1 : ℤ) (((4 : ℤ)).toNat - 1)) = ({1, 2, 3} : Finset ℤ) by decide]
  norm_num [DedekindStart.saw]

example : VarianceStart.T 3 37 = 2 / 3 := by
  unfold VarianceStart.T
  rw [show DedekindStart.dedekindSum (37 : ℤ) (3 : ℤ) = 1 / 18 by
    unfold DedekindStart.dedekindSum
    rw [show (Finset.Icc (1 : ℤ) (((3 : ℤ)).toNat - 1)) = ({1, 2} : Finset ℤ) by decide]
    norm_num [DedekindStart.saw]]
  norm_num

-- 2. Integer sums via decide -------------------------------------------------

example : GiriMean.giri_S 37 3 18 = 27 := by decide
example : GiriMean.giri_S 37 4 18 = 27 := by decide
example : VarianceStart.digitSumSqInt 37 3 18 = 34 := by decide
example : VarianceStart.digitSumSqInt 37 4 18 = 65 := by decide
example : GiriMean.giri_S 37 2 36 = 18 := by decide
example : VarianceStart.digitSumSqInt 37 2 36 = 18 := by decide

-- 3. Variance route (integer sums -> rational) ------------------------------

example : VarianceStart.variance 18 (ConvS3Real.r3_d 37 3) = 8 / 9 := by
  have hl : (((18 : ℕ)) : ℚ) ≠ 0 := by norm_num
  rw [VarianceStart.variance_r3d_eq 37 3 18 hl]
  rw [show VarianceStart.digitSumSqInt 37 3 18 = 34 by decide,
    show GiriMean.giri_S 37 3 18 = 27 by decide]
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

-- 4. Reciprocity: chiQ p 3 * chiQ 3 p = 1 ------------------------------------

example (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 1) :
    VarianceTh2.chiQ p (3 : ZMod p) * VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3) = 1 := by
  have hcast1 : VarianceTh2.chiQ p (3 : ZMod p)
      = ((legendreSym p (3 : ℤ) : ℤ) : ℂ) := by
    unfold VarianceTh2.chiQ legendreSym
    norm_num
  have hcast2 : VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3)
      = ((legendreSym 3 (p : ℤ) : ℤ) : ℂ) := by
    unfold VarianceTh2.chiQ legendreSym
    norm_num
  have h3ndvd : ¬ (3 : ℕ) ∣ p := by
    intro hd
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h
    · omega
    · omega
  have hpne : (((p : ℤ)) : ZMod 3) ≠ 0 := by
    intro hz
    have hz' : ((p : ℕ) : ZMod 3) = 0 := by
      simpa using hz
    exact h3ndvd ((ZMod.natCast_eq_zero_iff p 3).mp hz')
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hp4
    (by norm_num : (3 : ℕ) ≠ 2)
  have hsq := legendreSym.sq_one (p := 3) (a := (p : ℤ)) hpne
  rw [hcast1, hcast2]
  have : (legendreSym p (3 : ℤ) : ℤ) * legendreSym 3 (p : ℤ) = 1 := by
    rw [hrec, ← sq]
    exact hsq
  rw [← Int.cast_mul, this]
  norm_num

-- 5. hReduced(-148) (timing probe) ------------------------------------------

example : VarianceTh2.hReduced (-148) = 2 := by decide

end VarianceProbe2
