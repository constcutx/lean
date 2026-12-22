import berndt_pilot4
import k5p_final

noncomputable section

open scoped BigOperators

#check @Nat.coprime_mul_iff_right
#check @ZMod.cast_natCast
#check @Units.coe_map
#check @IsUnit.unit_spec
#check @MulChar.ofUnitHom_coe
#check @Finset.sum_congr
#check @Nat.Prime.two_le
#check @ZMod.castHom
#check @AnalyticL.chi_p
#check @Nat.mod_two_eq_zero_or_one

example (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    OctalSpike.chiP p (a * b) = OctalSpike.chiP p a * OctalSpike.chiP p b := map_mul _ _ _

example (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (OctalSpike.chiP p) (-1 : ZMod p) = (-1 : ℂ) := AnalyticL.chi_p_neg_one p hp3

example (k : ℕ) : k % 2 = 1 ↔ ¬ (2 ∣ k) := by omega

example (k : ℕ) : Nat.Coprime k 10 ↔ ¬ (2 ∣ k) ∧ ¬ (5 ∣ k) := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.coprime_mul_iff_right]
  rw [Nat.coprime_two_right, Nat.odd_iff]
  constructor
  · rintro ⟨h, h5⟩
    exact ⟨by omega, by rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)] at h5⟩
  · rintro ⟨h2, h5⟩
    exact ⟨by omega, by rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]⟩

example (k : ℕ) : IsUnit ((k : ℕ) : ZMod 8) ↔ ¬ (2 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime]
  show Nat.Coprime k 8 ↔ ¬ (2 ∣ k)
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.coprime_pow_right_iff (by norm_num : 0 < 3),
    Nat.coprime_two_right, Nat.odd_iff]
  omega

end
