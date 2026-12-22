import Mathlib
import zsigmondy_bang9

open MvPolynomial
open ZsigmondyBang7 ZsigmondyBang8 ZsigmondyBang9

#check @Nat.pow_dvd_iff_le_padicValNat
#check @Int.natAbs_dvd_natAbs
#check @Int.natAbs_ne_zero
#check @padicValNat.one

lemma padicValNat_mono_test (p : ℕ) {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b := by
  rcases eq_or_ne p 1 with rfl | hp
  · simp
  · exact (Nat.pow_dvd_iff_le_padicValNat hp hb).mp (pow_padicValNat_dvd.trans h)

lemma padicValInt_mono_test (p : ℕ) {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) :
    padicValInt p a ≤ padicValInt p b := by
  rw [padicValInt, padicValInt]
  exact padicValNat_mono_test p (Int.natAbs_dvd_natAbs.mpr h) (Int.natAbs_ne_zero.mpr hb)
