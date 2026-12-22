import Mathlib
import variance_th2

noncomputable section

open scoped BigOperators

namespace VarianceProbe5

-- Dedekind sums: Nat.cast forms ----------------------------------------------

example : DedekindStart.dedekindSum ((37 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1 / 18 := by
  rw [← DedekindStart.dedekindSum_mod ((37 : ℕ) : ℤ) ((3 : ℕ) : ℤ)]
  rw [show ((37 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 by norm_num]
  rw [DedekindStart.dedekindSum_basic 3]
  norm_num

example : VarianceStart.T 3 37 = 2 / 3 := by
  unfold VarianceStart.T
  rw [show DedekindStart.dedekindSum ((37 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1 / 18 by
    rw [← DedekindStart.dedekindSum_mod ((37 : ℕ) : ℤ) ((3 : ℕ) : ℤ)]
    rw [show ((37 : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 by norm_num]
    rw [DedekindStart.dedekindSum_basic 3]
    norm_num]
  norm_num

example : VarianceStart.T 4 37 = 5 / 4 := by
  unfold VarianceStart.T
  rw [show DedekindStart.dedekindSum ((37 : ℕ) : ℤ) ((4 : ℕ) : ℤ) = 1 / 8 by
    rw [← DedekindStart.dedekindSum_mod ((37 : ℕ) : ℤ) ((4 : ℕ) : ℤ)]
    rw [show ((37 : ℕ) : ℤ) % ((4 : ℕ) : ℤ) = 1 by norm_num]
    rw [DedekindStart.dedekindSum_basic 4]
    norm_num]
  norm_num

-- chiQ reciprocity, calc style -------------------------------------------------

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
  have h1 : legendreSym p (3 : ℤ) = legendreSym 3 (p : ℤ) := by
    simpa using hrec.symm
  have hZ : legendreSym p (3 : ℤ) * legendreSym 3 (p : ℤ) = 1 := by
    rw [h1, ← sq]
    exact hsq
  calc VarianceTh2.chiQ p (3 : ZMod p) * VarianceTh2.chiQ 3 ((p : ℕ) : ZMod 3)
      = ((legendreSym p (3 : ℤ) : ℤ) : ℂ) * ((legendreSym 3 (p : ℤ) : ℤ) : ℂ) := by
        rw [hcast1, hcast2]
    _ = ((legendreSym p (3 : ℤ) * legendreSym 3 (p : ℤ) : ℤ) : ℂ) := by
        push_cast; ring
    _ = 1 := by rw [hZ]; norm_num

end VarianceProbe5
