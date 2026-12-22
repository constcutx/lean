import rnagell_lean

/-!
# rn_gap_step2.lean — T3-RNW: точные сертификаты тонкого слоя k ≡ 13 (mod 2¹¹)

Кирпичи, дополняющие `rn_gap_step.lean` (атака на остаток k ≡ 5 (mod 8) теоремы
Рамануджана–Нагеля). См. `ath/research/t3_rn_w_attack.md`.

## 1. Точные тождества 13-й степени (алгебраический двигатель δ-разложения)

* `rn_gap_omega_pow_13`      : ω¹³ = −ω − 90 (точное тождество в K7);
* `rn_gap_sigma_omega_pow_13`: σ(ω)¹³ = ω − 91;
* `rn_gap_sigma_omega_sub_91`: δ := σ(ω) − 91 = ω¹³ — «константа канцелляции»
  2-адического анализа (a − 91, a = σ(ω) в ℚ₂, a ≡ 11 mod 16) есть в точности ω¹³.
  Это объясняет сертификат `rn_gap_root_91` (91² − 91 + 2 = 2¹³): 91 — вычет
  ω¹³-конгруэнции mod 2¹³.
* `rn_gap_norm_omega_pow_13` : N(ω¹³) = (ω·σ(ω))¹³ = 2¹³ — норменная причина
  появления 13 в «застревании» val = 14 (v₂(a − 91) = 13).

## 2. «Нет слабины» (v₂-форма): 2^{k+2} ∣ s_k²+7 ⟺ t_k² = 1

Численно подтверждалось в RN-DEEP (§1.1 rn_gap_attack.md) и в
`rn_deep_verify.py` (часть D); здесь — формальное доказательство из
норма-тождества `lucas_s_t_sq_sum`. Следствие связывает делимость с решением
суб-теоремы Люка `rn_lucas_solve_iff_t_one`.
-/

noncomputable section

namespace Rnagell

-- =====================================================================
-- 1. Точные тождества 13-й степени: δ = ω¹³, 91 и норма 2¹³
-- =====================================================================

/-- ω¹³ = −ω − 90 (в K7; следствие ω² = ω − 2).
Через `two_mul_omega_pow`: 2ω¹³ = s₁₃ + t₁₃(2ω−1) = −181 − (2ω−1) = −2ω − 180. -/
lemma rn_gap_omega_pow_13 : (omega : K) ^ 13 = -omega - 90 := by
  have h := two_mul_omega_pow 13
  rw [lucas_s_thirteen, lucas_t_thirteen] at h
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  rw [h]
  push_cast
  ring

/-- σ(ω)¹³ = ω − 91 (сопряжённое тождество; σ(ω) = 1 − ω).
Через `two_mul_sigma_omega_pow`: 2σ(ω)¹³ = s₁₃ − t₁₃(2ω−1) = −181 + (2ω−1) = 2ω − 182. -/
lemma rn_gap_sigma_omega_pow_13 : (sigma omega : K) ^ 13 = omega - 91 := by
  have h := two_mul_sigma_omega_pow 13
  rw [lucas_s_thirteen, lucas_t_thirteen] at h
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  rw [h]
  push_cast
  ring

/-- δ := σ(ω) − 91 = ω¹³ — «константа канцелляции» δ = a − 91 из 2-адического
анализа гэпа (a = σ(ω) в ℚ₂, a ≡ 11 mod 16) есть в точности ω¹³.
Вместе с `rn_gap_root_91` (91² − 91 + 2 = 2¹³) это даёт алгебраическое
объяснение сертификата Гензеля из `rn_gap_step.lean`. -/
lemma rn_gap_sigma_omega_sub_91 : (sigma omega : K) - 91 = (omega : K) ^ 13 := by
  rw [sigma_omega_rn, rn_gap_omega_pow_13]
  ring

/-- N(ω¹³) = ω¹³·σ(ω)¹³ = (ω·σ(ω))¹³ = 2¹³. -/
lemma rn_gap_norm_omega_pow_13 :
    (omega : K) ^ 13 * sigma ((omega : K) ^ 13) = (2 : K) ^ 13 := by
  rw [map_pow, ← mul_pow, omega_mul_sigma]

-- =====================================================================
-- 2. «Нет слабины»: v₂(s_k²+7) ≥ k+2 ⟺ t_k² = 1
-- =====================================================================

/-- НЕТ СЛАБИНЫ. Для k ≥ 1: 2^{k+2} ∣ s_k² + 7 ⟺ t_k² = 1.
Из норма-тождества s_k² + 7t_k² = 2^{k+2} (`lucas_s_t_sq_sum`):
если s_k² + 7 = 2^{k+2}·c, то 7(t_k² − 1) = 2^{k+2}(1 − c); c ≥ 1, и c ≥ 2
дало бы −7 ≥ 7(t_k²−1) = 2^{k+2}(1−c) ≤ −8 — противоречие; значит c = 1 и t_k² = 1.
Обратно t_k² = 1 подставляется в норм-тождество. -/
lemma rn_gap_no_slack (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (k + 2) ∣ (lucas_s k) ^ 2 + 7 ↔ (lucas_t k) ^ 2 = 1 := by
  constructor
  · intro hdiv
    rcases hdiv with ⟨c, hc⟩
    have hnorm := lucas_s_t_sq_sum k
    have hpow_pos : (0 : ℤ) < 2 ^ (k + 2) := pow_pos (by norm_num) _
    have hcpos : 0 < c := by nlinarith [sq_nonneg (lucas_s k)]
    have h7 : 7 * ((lucas_t k) ^ 2 - 1) = 2 ^ (k + 2) * (1 - c) := by
      nlinarith
    have hlow : 7 * ((lucas_t k) ^ 2 - 1) ≥ -7 := by
      nlinarith [sq_nonneg (lucas_t k)]
    have hc1 : c = 1 := by
      by_contra hne
      have hc2 : 2 ≤ c := by omega
      have h1c : 1 - c ≤ -1 := by omega
      have hprod : 2 ^ (k + 2) * (1 - c) ≤ -8 := by
        have hpow8 : (8 : ℤ) ≤ 2 ^ (k + 2) := by
          calc (8 : ℤ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hle := mul_le_mul_of_nonneg_left h1c (le_of_lt hpow_pos)
        nlinarith
      nlinarith
    rw [hc1, mul_one] at hc
    nlinarith
  · intro ht
    have hnorm := lucas_s_t_sq_sum k
    rw [ht, mul_one] at hnorm
    exact ⟨1, by rw [mul_one]; exact hnorm⟩

/-- Следствие «нет слабины» + мост `rn_lucas_solve_iff_t_one`:
2^{k+2} ∣ s_k² + 7 ⟺ s_{2k} = 2^{k+1} − 7 (k ≥ 1).
Т.е. делимости «хватает»: никакой лишней свободы в оценке v₂ нет. -/
lemma rn_gap_div_iff_solution (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (k + 2) ∣ (lucas_s k) ^ 2 + 7 ↔ lucas_s (2 * k) = 2 ^ (k + 1) - 7 := by
  rw [rn_gap_no_slack k hk, pow_two, ← rn_lucas_solve_iff_t_one k]

end Rnagell

end
