import rn_gap_step3

noncomputable section

namespace Rnagell

/-- ОБОБЩЁННЫЙ ШАГ ГЕНЗЕЛЯ для f(x) = x² − x + 2.
Если x — точный корень уровня n: f(x) = 2^n·c, r ≡ x (mod 2^n) и
2^{n+1} ∣ f(r), то r ≡ x + 2^n·c (mod 2^{n+1}).
Частный случай x = 91, n = 13, c = 1: 91 → 8283 (rn_gap_hensel_step_8283);
шаги 8283 → 24667, 24667 → 811099, … — инстансы этой же леммы. -/
lemma rn_gap_hensel_lift (n : ℕ) (x r c : ℤ)
    (hn : 1 ≤ n)
    (hf : x ^ 2 - x + 2 = 2 ^ n * c)
    (hr : (2 : ℤ) ^ n ∣ r - x)
    (hdiv : (2 : ℤ) ^ (n + 1) ∣ r ^ 2 - r + 2) :
    (2 : ℤ) ^ (n + 1) ∣ r - (x + 2 ^ n * c) := by
  have h2n : (2 : ℤ) ∣ 2 ^ n := by
    simpa using (pow_dvd_pow (2 : ℤ) hn : (2 : ℤ) ^ 1 ∣ 2 ^ n)
  have h2dvd : (2 : ℤ) ∣ r - x := h2n.trans hr
  obtain ⟨t, ht⟩ := hr
  have hrx : r = x + 2 ^ n * t := by linarith
  have hfac : r ^ 2 - r + 2 = 2 ^ n * (c + t * (r + x - 1)) := by
    have hfac1 : r ^ 2 - r + 2 = (x ^ 2 - x + 2) + (r - x) * (r + x - 1) := by ring
    rw [hfac1, hf, ht]
    ring
  have hE : (2 : ℤ) ^ n * 2 ∣ 2 ^ n * (c + t * (r + x - 1)) := by
    rw [← hfac, ← pow_succ]
    exact hdiv
  have h2 : (2 : ℤ) ∣ c + t * (r + x - 1) :=
    (mul_dvd_mul_iff_left (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0))).mp hE
  have hodd : Odd (r + x - 1) := by
    obtain ⟨u, hu⟩ := h2dvd
    exact ⟨x + u - 1, by linarith⟩
  obtain ⟨s, hs⟩ := hodd
  obtain ⟨w, hw⟩ := h2
  have hct : c + t = 2 * (w - t * s) := by
    rw [hs] at hw
    linarith
  have htc : (2 : ℤ) ∣ t - c := ⟨w - t * s - c, by linarith⟩
  obtain ⟨k, hk⟩ := htc
  refine ⟨k, ?_⟩
  calc r - (x + 2 ^ n * c) = 2 ^ n * (t - c) := by rw [hrx]; ring
    _ = 2 ^ n * (2 * k) := by rw [hk]
    _ = 2 ^ (n + 1) * k := by rw [pow_succ]; ring

-- дополнительная проверка: инстанс общего шага даёт 91 → 8283
lemma rn_gap_lift_8283 (r : ℤ)
    (h13 : (2 : ℤ) ^ 13 ∣ r - 91)
    (h14 : (2 : ℤ) ^ 14 ∣ r ^ 2 - r + 2) :
    (2 : ℤ) ^ 14 ∣ r - 8283 := by
  have h := rn_gap_hensel_lift 13 91 r 1 (by norm_num) (by norm_num) h13 h14
  norm_num at h
  exact h

-- обобщённая единственность корня mod 2^{n+1} в классе r ≡ x (mod 2^n)
lemma rn_gap_root_unique_mod_succ (n : ℕ) (x r r' c : ℤ)
    (hn : 1 ≤ n)
    (hf : x ^ 2 - x + 2 = 2 ^ n * c)
    (hr : (2 : ℤ) ^ n ∣ r - x)
    (hr' : (2 : ℤ) ^ n ∣ r' - x)
    (hd : (2 : ℤ) ^ (n + 1) ∣ r ^ 2 - r + 2)
    (hd' : (2 : ℤ) ^ (n + 1) ∣ r' ^ 2 - r' + 2) :
    (2 : ℤ) ^ (n + 1) ∣ r - r' := by
  have h1 := rn_gap_hensel_lift n x r c hn hf hr hd
  have h2 := rn_gap_hensel_lift n x r' c hn hf hr' hd'
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a - b, by linarith⟩

end Rnagell

end
