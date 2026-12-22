import rn_gap_step3

noncomputable section

namespace Rnagell

-- пробник 2: уникальность корня mod 2^13
lemma probe_unique (r : ℤ)
    (h : (2 : ℤ) ^ 13 ∣ r ^ 2 - r + 2) (hodd : Odd (r + 90)) :
    (2 : ℤ) ^ 13 ∣ r - 91 := by
  have hfac : (r - 91) * (r + 90) = r ^ 2 - r + 2 - 2 ^ 13 := by ring
  have hdvd : (2 : ℤ) ^ 13 ∣ (r - 91) * (r + 90) := by
    rw [hfac]
    exact dvd_sub h (by norm_num)
  have hcop2 : IsCoprime (2 : ℤ) (r + 90) := Int.isCoprime_two_left.mpr hodd
  have hcop : IsCoprime ((2 : ℤ) ^ 13) (r + 90) := hcop2.pow_left (m := 13)
  exact hcop.dvd_of_dvd_mul_right hdvd

-- пробник 2: шаг подъёма 91 → 8283
lemma probe_step (r : ℤ)
    (h13 : (2 : ℤ) ^ 13 ∣ r - 91)
    (h14 : (2 : ℤ) ^ 14 ∣ r ^ 2 - r + 2) :
    (2 : ℤ) ^ 14 ∣ r - 8283 := by
  obtain ⟨c, hc⟩ := h13
  obtain ⟨d, hd⟩ := h14
  have hr : r = 91 + 2 ^ 13 * c := by omega
  have hf2 : r ^ 2 - r + 2 = 2 ^ 13 * (1 + c * (r + 90)) := by
    rw [hr]; ring
  have h2 : 1 + c * (r + 90) = 2 * d := by
    have hmul : (2 : ℤ) ^ 13 * (1 + c * (r + 90)) = (2 : ℤ) ^ 13 * (2 * d) := by
      calc (2 : ℤ) ^ 13 * (1 + c * (r + 90)) = r ^ 2 - r + 2 := hf2.symm
        _ = (2 : ℤ) ^ 14 * d := hd
        _ = (2 : ℤ) ^ 13 * (2 * d) := by ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ^ 13 ≠ 0) hmul
  have hcr : Odd (c * (r + 90)) := by
    use d - 1
    omega
  have hco : Odd c := (Int.odd_mul.mp hcr).1
  rcases hco with ⟨s, hs⟩
  use s
  rw [hr, hs]
  ring

end Rnagell
