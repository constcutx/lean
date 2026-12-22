import rn_gap_step2

/-!
# rn_gap_step3.lean — RN-GAP-3: факторизационная форма константы 13,
# продление цепочки Гензеля, тонкослойные сертификаты и обобщённый шаг Гензеля

Третий файл серии кирпичей к 2-адической «анатомии» гэпа Рамануджана–Нагеля:
`rnagell_lean.lean` → `rn_gap_step.lean` (RN-DEEP) → `rn_gap_step2.lean` (LTE-сертификаты
тонкого слоя) → этот файл.

## 1. Почему 13: факторизация разности f(x) − f(91) = (x−91)(x+90)

Квадратичный полином f(x) = x² − x + 2 (корень — σ(ω), ср. `rn_gap_step.lean`)
для x = 91 даёт f(91) = 2¹³ (`rn_gap_root_91`). Тождество разности
`rn_gap_quad_diff` показывает, что в корне x = σ(ω) произведение (σ(ω)−91)(σ(ω)+90)
равно −2¹³ — точная алгебраическая причина появления 2¹³ в v₂(δ) = 13
(в ℤ₂ второй сомножитель σ(ω)+90 нечётен: σ(ω) ≡ 11 (mod 16) ⇒ σ(ω)+90 ≡ 5 (mod 16)),
причём без опоры на численный подъём Гензеля. Сопряжённые формы:
`rn_gap_factors_omega`, `rn_gap_factors_sigma`, `rn_gap_norm_delta`;
норма N(91−ω) = 2¹³ — независимая норменная форма (`rn_gap_norm_91_sub_omega`).

## 2. Цепочка Гензеля для X²−X+2 (продление сертификата RN-GAP-2)

`rn_gap_root_91` (mod 2¹³) → `rn_gap_root_8283` (mod 2¹⁴) [оба в `rn_gap_step.lean`]
→ `rn_gap_root_24667` (mod 2¹⁸) → `rn_gap_root_811099` (mod 2²²) →
`rn_gap_root_5005403` (mod 2²⁵) → `rn_gap_root_38559835` (mod 2²⁶) →
`rn_gap_root_239886427` (mod 2³⁰) → `rn_gap_root_7756079195` (mod 2³⁶).
Шаги с «прыжком» (v₂ растёт больше чем на 1) — это ускорение Гензеля,
не аномалия: переподъём происходит, когда f(x_n) делится на большую степень 2.

## 3. Тонкослойные сертификаты k = 13 + 8j (арифметика «застревания»)

Для класса k ≡ 5 (mod 8), k = 13 + 8j, v₂(s_k²+7) = 6 + v₂(j) (в нечётном случае);
резонанс при таком k потребовал бы 2^{k+2} | s_k²+7 (== s_k²+7 = 2^{k+2},
«нет слабины» `rn_gap_no_slack`). Ниже — точные значения первых случаев:
j = 1, …, 8 (k = 21, 29, 37, 45, 53, 61, 69, 77): v₂ = 6, 7, 6, 8, 6, 7, 6, 9 —
на много порядков меньше k+2.

## 4. Обобщённый шаг Гензеля (`rn_gap_hensel_lift`)

Специальный шаг 91 → 8283 (`rn_gap_hensel_step_8283`) обобщён: если x — «точный»
корень уровня n (f(x) = 2ⁿ·c), r ≡ x (mod 2ⁿ) и 2^{n+1} | f(r), то
r ≡ x + 2ⁿ·c (mod 2^{n+1}). Это итерируемый механизм всей цепочки §2:
конкретные шаги — инстансы общего шага (`rn_gap_lift_8283` — проверка
согласованности со специальным шагом), а `rn_gap_root_unique_mod_succ` —
его форма единственности (два корня уровня n+1 в одном классе mod 2ⁿ
совпадают mod 2^{n+1}).
-/

noncomputable section

namespace Rnagell

-- =====================================================================
-- 1. Факторизации f(x) = x² − x + 2 относительно 91
-- =====================================================================

/-- Тождество разности: (x−91)(x+90) = f(x) − f(91) = (x²−x+2) − 2¹³. -/
lemma rn_gap_quad_diff (x : K) :
    (x - 91) * (x + 90) = x ^ 2 - x + 2 - (2 : K) ^ 13 := by
  have h : (2 : K) ^ 13 = 8192 := by norm_num
  rw [h]
  ring

/-- Факторизация в корне ω: (ω−91)(ω+90) = −2¹³. -/
lemma rn_gap_factors_omega :
    ((omega : K) - 91) * (omega + 90) = -(2 : K) ^ 13 := by
  have h : (2 : K) ^ 13 = 8192 := by norm_num
  rw [h]
  rw [show ((omega : K) - 91) * (omega + 90) = (omega : K) ^ 2 - omega - 8190 by ring]
  rw [omega_sq_rn]
  ring

/-- Факторизация в сопряжённом корне σ(ω): (σ(ω)−91)(σ(ω)+90) = −2¹³.
В ℤ₂ (σ(ω) ↦ a): δ·(a+90) = −2¹³, где a+90 ≡ 5 (mod 16) нечётно, — точная
(не Hensel-численная) причина v₂(δ) = 13. -/
lemma rn_gap_factors_sigma :
    ((sigma omega : K) - 91) * (sigma omega + 90) = -(2 : K) ^ 13 := by
  have h : (2 : K) ^ 13 = 8192 := by norm_num
  rw [h]
  rw [rn_gap_sigma_omega_sub_91]
  have hsig : (sigma omega : K) + 90 = 91 - omega := by rw [sigma_omega_rn]; ring
  rw [hsig]
  rw [show (omega : K) ^ 13 * (91 - omega) = (omega : K) ^ 2 - omega - 8190 by
    rw [rn_gap_omega_pow_13]; ring]
  rw [omega_sq_rn]
  ring

/-- Норма δ = σ(ω)−91: δ·σ(δ) = 2¹³ (форма, не использующая δ = ω¹³;
согласована с `rn_gap_norm_omega_pow_13`). -/
lemma rn_gap_norm_delta :
    ((sigma omega : K) - 91) * ((omega : K) - 91) = (2 : K) ^ 13 := by
  have h : (2 : K) ^ 13 = 8192 := by norm_num
  rw [h]
  have h1 : (sigma omega : K) - 91 = -((91 : K) - sigma omega) := by ring
  have h2 : ((omega : K) - 91) = -((91 : K) - omega) := by ring
  rw [h1, h2, neg_mul_neg]
  have hs : (91 : K) - sigma omega = 90 + omega := by rw [sigma_omega_rn]; ring
  rw [hs]
  rw [show (90 + omega) * ((91 : K) - omega) = 8190 + omega - (omega : K) ^ 2 by ring]
  rw [omega_sq_rn]
  ring

/-- Норма 91−ω: (91−ω)(91−σ(ω)) = 2¹³ (сопряжённая форма той же нормы). -/
lemma rn_gap_norm_91_sub_omega :
    ((91 : K) - omega) * (91 - sigma omega) = (2 : K) ^ 13 := by
  have h : (2 : K) ^ 13 = 8192 := by norm_num
  rw [h]
  have hs : (91 : K) - sigma omega = 90 + omega := by rw [sigma_omega_rn]; ring
  rw [hs]
  rw [show ((91 : K) - omega) * (90 + omega) = 8190 + omega - (omega : K) ^ 2 by ring]
  rw [omega_sq_rn]
  ring

-- =====================================================================
-- 2. Продление цепочки Гензеля для X²−X+2
-- =====================================================================

/-- 24667 — корень X²−X+2 mod 2¹⁸:
24667² − 24667 + 2 = 2321·2¹⁸ (2321 нечётно). -/
lemma rn_gap_root_24667 : (24667 : ℤ) ^ 2 - 24667 + 2 = 2321 * 2 ^ 18 := by norm_num

/-- 811099 — корень X²−X+2 mod 2²²: 811099² − 811099 + 2 = 156851·2²². -/
lemma rn_gap_root_811099 : (811099 : ℤ) ^ 2 - 811099 + 2 = 156851 * 2 ^ 22 := by norm_num

/-- 5005403 — корень X²−X+2 mod 2²⁵: 5005403² − 5005403 + 2 = 746669·2²⁵. -/
lemma rn_gap_root_5005403 : (5005403 : ℤ) ^ 2 - 5005403 + 2 = 746669 * 2 ^ 25 := by norm_num

/-- 38559835 — корень X²−X+2 mod 2²⁶: 38559835² − 38559835 + 2 = 22155953·2²⁶. -/
lemma rn_gap_root_38559835 : (38559835 : ℤ) ^ 2 - 38559835 + 2 = 22155953 * 2 ^ 26 := by
  norm_num

/-- 239886427 — корень X²−X+2 mod 2³⁰: 239886427² − 239886427 + 2 = 53593421·2³⁰. -/
lemma rn_gap_root_239886427 :
    (239886427 : ℤ) ^ 2 - 239886427 + 2 = 53593421 * 2 ^ 30 := by norm_num

/-- 7756079195 — корень X²−X+2 mod 2³⁶:
7756079195² − 7756079195 + 2 = 875396137·2³⁶. -/
lemma rn_gap_root_7756079195 :
    (7756079195 : ℤ) ^ 2 - 7756079195 + 2 = 875396137 * 2 ^ 36 := by norm_num

-- =====================================================================
-- 3. Тонкий слой k = 13 + 8j: точные v₂(s_k²+7)
-- =====================================================================

/-- k = 21 (j = 1): s_21² + 7 = 2⁶ · 122063 (122063 нечётно);
до резонанса (2²³ | s_21²+7) не хватает 17 бит. -/
lemma rn_gap_thin_21 : (lucas_s 21) ^ 2 + 7 = 2 ^ 6 * 122063 := by norm_num [lucas_s]

/-- k = 29 (j = 2): s_29² + 7 = 2⁷ · 12693871 (нечётно). -/
lemma rn_gap_thin_29 : (lucas_s 29) ^ 2 + 7 = 2 ^ 7 * 12693871 := by norm_num [lucas_s]

/-- k = 37 (j = 3): s_37² + 7 = 2⁶ · 4456547117 (нечётно). -/
lemma rn_gap_thin_37 : (lucas_s 37) ^ 2 + 7 = 2 ^ 6 * 4456547117 := by norm_num [lucas_s]

/-- k = 45 (j = 4): s_45² + 7 = 2⁸ · 151940385647 (нечётно). -/
lemma rn_gap_thin_45 : (lucas_s 45) ^ 2 + 7 = 2 ^ 8 * 151940385647 := by norm_num [lucas_s]

/-- k = 53 (j = 5): s_53² + 7 = 2⁶ · 50089893319307 (нечётно). -/
lemma rn_gap_thin_53 : (lucas_s 53) ^ 2 + 7 = 2 ^ 6 * 50089893319307 := by norm_num [lucas_s]

/-- k = 61 (j = 6): s_61² + 7 = 2⁷ · 196512589050061 (нечётно). -/
lemma rn_gap_thin_61 : (lucas_s 61) ^ 2 + 7 = 2 ^ 7 * 196512589050061 := by norm_num [lucas_s]

/-- k = 69 (j = 7): s_69² + 7 = 2⁶ · 1433405480782318313 (нечётно). -/
lemma rn_gap_thin_69 : (lucas_s 69) ^ 2 + 7 = 2 ^ 6 * 1433405480782318313 := by
  norm_num [lucas_s]

/-- k = 77 (j = 8): s_77² + 7 = 2⁹ · 222498329930374135759 (нечётно). -/
lemma rn_gap_thin_77 : (lucas_s 77) ^ 2 + 7 = 2 ^ 9 * 222498329930374135759 := by
  norm_num [lucas_s]

-- =====================================================================
-- 4. Шаг Гензеля в ℤ: единственность корня mod 2¹³ и подъём 91 → 8283
-- =====================================================================

/-- ЕДИНСТВЕННОСТЬ КОРНЯ mod 2¹³ в классе r + 90 нечётно:
если 2¹³ ∣ r² − r + 2 и r + 90 нечётно, то 2¹³ ∣ r − 91.
(Два корня f mod 2¹³ — это 91 и −90; условие r + 90 нечётно выделяет 91.)
Это целочисленная (машинная) форма утверждения a ≡ 91 (mod 2¹³) для
2-адического корня: в ℚ₂ нечётность a + 90 следует из a ≡ 11 (mod 16). -/
lemma rn_gap_root_unique_mod13 (r : ℤ)
    (h : (2 : ℤ) ^ 13 ∣ r ^ 2 - r + 2) (hodd : Odd (r + 90)) :
    (2 : ℤ) ^ 13 ∣ r - 91 := by
  have hfac : (r - 91) * (r + 90) = r ^ 2 - r + 2 - 2 ^ 13 := by ring
  have hdvd : (2 : ℤ) ^ 13 ∣ (r - 91) * (r + 90) := by
    rw [hfac]
    exact dvd_sub h (by norm_num)
  have hcop2 : IsCoprime (2 : ℤ) (r + 90) := Int.isCoprime_two_left.mpr hodd
  have hcop : IsCoprime ((2 : ℤ) ^ 13) (r + 90) := hcop2.pow_left (m := 13)
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- ШАГ ПОДЪЁМА ГЕНЗЕЛЯ 91 → 8283: если 2¹³ ∣ r − 91 и 2¹⁴ ∣ r² − r + 2,
то 2¹⁴ ∣ r − 8283 (т.е. r ≡ 8283 (mod 2¹⁴)). Итерированная форма сертификата
91 → 8283 (`rn_gap_root_91`, `rn_gap_root_8283` из `rn_gap_step.lean`). -/
lemma rn_gap_hensel_step_8283 (r : ℤ)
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

/-- ЕДИНСТВЕННОСТЬ КОРНЯ mod 2¹⁴ в классе r + 90 нечётно: r ≡ 8283 (mod 2¹⁴)
(композиция `rn_gap_root_unique_mod13` и `rn_gap_hensel_step_8283`). -/
lemma rn_gap_root_unique_mod14 (r : ℤ)
    (h : (2 : ℤ) ^ 14 ∣ r ^ 2 - r + 2) (hodd : Odd (r + 90)) :
    (2 : ℤ) ^ 14 ∣ r - 8283 := by
  have h13 : (2 : ℤ) ^ 13 ∣ r ^ 2 - r + 2 :=
    dvd_trans (⟨2, by norm_num⟩ : (2 : ℤ) ^ 13 ∣ (2 : ℤ) ^ 14) h
  exact rn_gap_hensel_step_8283 r (rn_gap_root_unique_mod13 r h13 hodd) h

-- =====================================================================
-- 5. Обобщённый шаг Гензеля и его форма единственности
-- =====================================================================

/-- ОБОБЩЁННЫЙ ШАГ ГЕНЗЕЛЯ для f(x) = x² − x + 2.
Если x — точный корень уровня n: f(x) = 2ⁿ·c, r ≡ x (mod 2ⁿ) и
2^{n+1} ∣ f(r), то r ≡ x + 2ⁿ·c (mod 2^{n+1}).
Частный случай x = 91, n = 13, c = 1: 91 → 8283 (`rn_gap_hensel_step_8283`);
шаги цепочки §2 (8283 → 24667, 24667 → 811099, …) — инстансы этой же леммы.
Доказательство: r = x + 2ⁿt, f(r) = f(x) + (r−x)(r+x−1), после сокращения 2ⁿ
получаем 2 | c + t(r+x−1); при этом r+x−1 нечётно (r ≡ x mod 2), поэтому
2 | c + t, т.е. t ≡ c (mod 2), и r − (x + 2ⁿc) = 2ⁿ(t−c) делится на 2^{n+1}. -/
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

/-- СОГЛАСОВАННОСТЬ: общий шаг при x = 91, n = 13, c = 1 даёт в точности
специальный `rn_gap_hensel_step_8283` (91 + 2¹³ = 8283). -/
lemma rn_gap_lift_8283 (r : ℤ)
    (h13 : (2 : ℤ) ^ 13 ∣ r - 91)
    (h14 : (2 : ℤ) ^ 14 ∣ r ^ 2 - r + 2) :
    (2 : ℤ) ^ 14 ∣ r - 8283 := by
  have h := rn_gap_hensel_lift 13 91 r 1 (by norm_num) (by norm_num) h13 h14
  norm_num at h
  exact h

/-- ОБОБЩЁННАЯ ЕДИНСТВЕННОСТЬ КОРНЯ mod 2^{n+1} в классе r ≡ x (mod 2ⁿ):
если x — точный корень уровня n (f(x) = 2ⁿ·c) и r, r' — корни f уровня n+1
в этом классе, то r ≡ r' (mod 2^{n+1}). Это итерируемая форма единственности
(ср. `rn_gap_root_unique_mod14` — случай n = 13). -/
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
