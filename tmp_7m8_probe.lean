import eb8_crt

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

namespace Eb7m8Probe

open GiriFreq

#check @Nat.mul_div_cancel'
#check @Nat.add_mul_div_left
#check @Nat.add_mul_div_right
#check @Nat.mul_add_div
#check @Nat.div_lt_iff_lt_mul
#check @Nat.le_div_iff_mul_le
#check @Nat.add_sub_cancel

-- 2. периодичность χ_5 (через проектный кирпич chi_add_mul_p)
example (t a : ℕ) : GiriFreq.chi 5 (10 * t + a) = GiriFreq.chi 5 a := by
  have h := Eb8Attack.chi_add_mul_p 5 a (2 * t)
  rw [show 10 * t + a = a + 5 * (2 * t) by ring]
  exact h

-- 3. Gamma_eq_gamma_gen
lemma Gamma_eq_gamma_gen (p : ℕ) [Fact p.Prime] (b k a m : ℕ) (hb : 0 < b)
    (hm : b * m = k * p + a) (ha1 : 1 ≤ a) (hab : a ≤ b) :
    Eb8Crt.Gamma p m = GiriFreq.gamma p b k := by
  have hlt : k * p / b < m := by
    rw [Nat.div_lt_iff_lt_mul hb]
    have h : k * p < b * m := by omega
    simpa [mul_comm] using h
  have hle : m ≤ k * p / b + 1 := by
    have h2 : m * b ≤ k * p + b := by
      rw [mul_comm m b, hm]
      omega
    have h3 : m ≤ (k * p + b) / b := (Nat.le_div_iff_mul_le hb).mpr h2
    have h4 : (k * p + b) / b = k * p / b + 1 := by
      have hd := Nat.add_mul_div_left (k * p) 1 hb
      simpa using hd
    omega
  have hm1 : m = k * p / b + 1 := by omega
  unfold Eb8Crt.Gamma GiriFreq.gamma
  rw [hm1, Eb8Crt.range_eq_insert_Icc (k * p / b + 1) (Nat.le_add_left 1 (k * p / b))]
  rw [Finset.sum_insert (by simp)]
  rw [Eb8Crt.chi_zero p, zero_add]
  simp only [Nat.add_sub_cancel]

-- 4. psi10z
def psi10z (i : ℕ) : ℤ := if 2 ∣ i ∨ 5 ∣ i then 0 else GiriFreq.chi 5 i

example : psi10z 1 = 1 := by decide
example : psi10z 3 = -1 := by decide
example : psi10z 7 = -1 := by decide
example : psi10z 9 = 1 := by decide
example : psi10z 0 = 0 := by decide
example : psi10z 5 = 0 := by decide

example (B : ℕ → ℤ) :
    (∑ a ∈ Finset.range 10, psi10z a * B a) = B 1 - B 3 - B 7 + B 9 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : psi10z 0 = 0 := by decide
  have h1 : psi10z 1 = 1 := by decide
  have h2 : psi10z 2 = 0 := by decide
  have h3 : psi10z 3 = -1 := by decide
  have h4 : psi10z 4 = 0 := by decide
  have h5 : psi10z 5 = 0 := by decide
  have h6 : psi10z 6 = 0 := by decide
  have h7 : psi10z 7 = -1 := by decide
  have h8 : psi10z 8 = 0 := by decide
  have h9 : psi10z 9 = 1 := by decide
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

-- 5. разложение по классам
example (p : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.range (10 * p), psi10z i * (GiriFreq.chi p i * (i : ℤ)))
      = ∑ a ∈ Finset.range 10, psi10z a *
          (∑ t ∈ Finset.range p, GiriFreq.chi p (10 * t + a) * (((10 * t + a : ℕ)) : ℤ)) := by
  rw [Nat.mul_comm 10 p,
    Eb8Crt.sum_range_mul_nat (fun i => psi10z i * (GiriFreq.chi p i * (i : ℤ))) p 10]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.mul_comm t 10]
  have ha10 : a < 10 := Finset.mem_range.mp ha
  have hper : psi10z (10 * t + a) = psi10z a := by
    unfold psi10z
    by_cases hc2 : 2 ∣ 10 * t + a ∨ 5 ∣ 10 * t + a
    · have hca : 2 ∣ a ∨ 5 ∣ a := by omega
      rw [if_pos hc2, if_pos hca]
    · have hca : ¬ (2 ∣ a ∨ 5 ∣ a) := by omega
      rw [if_neg hc2, if_neg hca]
      have h := Eb8Attack.chi_add_mul_p 5 a (2 * t)
      rw [show 10 * t + a = a + 5 * (2 * t) by ring]
      exact h
  rw [hper]

end Eb7m8Probe
