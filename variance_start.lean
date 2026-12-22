/-
  ath/lean/variance_start.lean — VARIANCE-START: дисперсия цифр периода 1/p
  (K. Girstmair, arXiv:2601.08416, «On the variance of the digits of 1/p»).

  Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732.  Namespace: VarianceStart.

  МАТЕМАТИКА СТАТЬИ [A] = 2601.08416.
  Пусть p — простое, b ≥ 2, p ∤ b, q = ord_p(b) — длина периода дроби 1/p в базе b.
  Обозначения (формулы (1)–(2) статьи):

      S = Σ_{j=1}^{q} c_j,   m = S/q,
      σ² = (1/q) · Σ_{j=1}^{q} (c_j − m)²            («дисперсия цифр периода»).

  Для полного периода q = p−1 (b — первообразный корень mod p) в [A] (формула (3)):

      σ² = T(b,p) := 2b·s(p,b)/(p−1) + (b−1)(bp − 3b + p + 3)/(12(p−1)),

  где s(p,b) = Σ_{k=1}^{b−1} ((k/b))((pk/b)) — классическая сумма Дедекинда
  (аппарат `DedekindStart.dedekindSum`: s(m,n) = Σ_{k=1}^{n−1} ((k/n))((mk/n))).

  ТЕОРЕМА 1 [A] (p ≡ 3 mod 4, p > 3, ord_p(b) = (p−1)/2):

      σ² = T(b,p) − (b−1)²·h(−p)²/(p−1)²,

  где h(−p) — число классов Q(√−p).  ТЕОРЕМА 2 [A] (p ≡ 1 mod 4, ord = (p−1)/2)
  добавляет к T(b,p) поправку (2b/(p−1))·Σ_{d|b} χ(d)/φ(d)·Σ_{ψ∈X_d⁻} ψ̄(p)B_{χψ}B_ψ̄.

  ЧТО СДЕЛАНО ЗДЕСЬ (0 sorry, всё доказуемое — «часть без Дедекинда/характеров»):
   1 (§1) определения: digitSum (S), digitSumSq (Q = Σc_j²), digitMean (m), variance (σ²),
      varScaled (l·Q − S² — числитель l²σ²), T(b,p) (формула (3) буквально, через
      DedekindStart.dedekindSum), вспомогательные суммы остатков residSumSq/mixedSum, и
      DEF-ЦЕЛИ variance_full_goal / variance_th1_goal / variance_th2_goal (теоремы (3),
      Th1, Th2 статьи как Prop-формулировки — без попытки доказать глубокую часть);
   2 (§2) чистые тождества сумм: разложение Σ(c−m)² (sum_centered_sq), Σ(c−m)² = Q − S²/l,
      главное масштабированное тождество  l²·σ² = l·Q − S²  (variance_mul_sq,
      variance_eq_scaled), случай S = 0 (variance_of_digitSum_zero), формула через
      среднее (variance_eq_of_mean), неотрицательность (variance_nonneg, varScaled_nonneg),
      нулевая длина и постоянные цифры (variance_zero_length, variance_of_const);
   3 (§3) стык с аппаратом GiriMean: S цифр = giri_S (digitSum_r3d), Q цифр = giri-сумма
      квадратов, variance_r3d_eq = (l·Qℤ − giri_S²)/l²; полный период: S = (b−1)(p−1)/2
      (digitSum_full_period, digitMean_full_period, variance_full_period — прямое следствие
      GiriMean.giri_full_period_two_mul); чётный случай p ≡ 1 mod 4 через комплемент
      половинок (variance_even_of_complement — из WitnessSumHalf.wsh_sum_complement);
      интерфейс q = 2: variance_half_q2_of_hminus (из GiriMean.giri_half_q2_of_hminus);
   4 (§4) связь Q = Σd_j² c квадратами ОСТАТКОВ длинного деления:
      «квадратичный телескоп»  (b²−1)·Σr_j² = 2bp·Σ r_j d_j − p²·Σ d_j²
      (r3_sq_telescope, r3_sq_solve) и его ℚ-форма digitSumSq_r3d_eq: Q выражается через
      Σr_j² и смешанную сумму Σ r_j d_j — «Дедекиндова» часть живёт именно в этих суммах;
   5 (§5) численные инстансы (все сверены python3/Fraction и в Lean):
        p = 7,  b = 2  (Th1, q=2):  σ² = 2/9  = T(2,7) − 1/36,      h(−7) = 1;
        p = 7,  b = 3  ((3), q=6):  σ² = 2/3  = T(3,7);
        p = 13, b = 10 (чётный, q=6): σ² = 115/12 (комплемент половинок, E = 0);
        p = 43, b = 10 (Th1):       σ² = 388/49 = T(10,43) − 9²/42², h(−43) = 1;
        p = 151,b = 10 (Th1):       σ² = 5046/625 = T(10,151) − 9²/150²·49, h(−151) = 7
                                    (пример статьи [A]; s(151,10) = 3/5, T = 33/4).
  Численные сверки: дисперсии цифр периодов, T(b,p) через точные суммы Дедекинда и
  тождество (b²−1)Σr² = 2bp·Σrd − p²Σd² — совпали для всех проверенных (p,b)
  (см. также ath/research/girstmair_variance_check.md: 0 нарушений на p < 5·10⁴).

  СТЫКОВКА С ДЕДЕКИНДОВЫМИ СУММАМИ (для следующих волн, см. §6 в конце файла):
  T(b,p) уже определён через DedekindStart.dedekindSum; deepenim связка «σ² = T − классовая
  поправка» требует (i) вычисления Σd² и S через арифметику характеров (Th1/Th2 [A]),
  (ii) формулы Дирихле B_χ = −h(−p) (ср. GiriLinked.wh_hminus_eq_classNumber).
-/

import Mathlib
import dedekind_start
import giri_mean
import witness_sumhalf

noncomputable section

open scoped BigOperators

namespace VarianceStart

set_option maxHeartbeats 2000000

/-! ## §1. Определения (формулы (1)–(3) статьи [A]) -/

/-- `digitSum l c = S = Σ_{j<l} c_j` — сумма цифр периода (в ℚ; формула (2) статьи
[Girstmair, 2601.08416]). -/
def digitSum (l : ℕ) (c : ℕ → ℕ) : ℚ :=
  ∑ j ∈ Finset.range l, (c j : ℚ)

/-- `digitSumSq l c = Q = Σ_{j<l} c_j²` — сумма квадратов цифр периода (в ℚ);
`l²σ² = l·Q − S²` — см. `variance_mul_sq`. -/
def digitSumSq (l : ℕ) (c : ℕ → ℕ) : ℚ :=
  ∑ j ∈ Finset.range l, ((c j : ℚ)) ^ 2

/-- `digitMean l c = m = S/l` — среднее значение цифр (формула (2) статьи). -/
def digitMean (l : ℕ) (c : ℕ → ℕ) : ℚ :=
  digitSum l c / (l : ℚ)

/-- `variance l c = σ² = (1/l)·Σ_{j<l}(c_j − m)²`, `m = S/l` — дисперсия цифр периода
(формула (1) статьи), точная рациональная арифметика. -/
def variance (l : ℕ) (c : ℕ → ℕ) : ℚ :=
  (1 / (l : ℚ)) * ∑ j ∈ Finset.range l, ((c j : ℚ) - digitMean l c) ^ 2

/-- Масштабированный числитель дисперсии: `varScaled l c = l·Q − S²`.
Тождество `variance_mul_sq` ниже: `variance l c * l² = varScaled l c`
(работаем в ℚ с целочисленными по существу величинами — без делений внутри). -/
def varScaled (l : ℕ) (c : ℕ → ℕ) : ℚ :=
  (l : ℚ) * digitSumSq l c - (digitSum l c) ^ 2

/-- `T(b,p)` — правая часть формулы (3) статьи [A] (обозначение статьи):
`T(b,p) = 2b·s(p,b)/(p−1) + (b−1)(bp − 3b + p + 3)/(12(p−1))`,
где `s(p,b) = DedekindStart.dedekindSum p b` — классическая сумма Дедекинда. -/
def T (b p : ℕ) : ℚ :=
  2 * (b : ℚ) * DedekindStart.dedekindSum (p : ℤ) (b : ℤ) / ((p : ℚ) - 1)
    + ((b : ℚ) - 1) * ((b : ℚ) * (p : ℚ) - 3 * (b : ℚ) + (p : ℚ) + 3)
        / (12 * ((p : ℚ) - 1))

/-- `th1RHS p b = T(b,p) − (b−1)²h(−p)²/(p−1)²` — правая часть Теоремы 1 статьи [A]
(для p ≡ 3 mod 4, ord_p(b) = (p−1)/2); `h(−p) = WitnessHminus.wh_hminus p`
(наша сумма Дирихле: `h₋(p) = −(1/p)Σ k·(k/p)`). -/
def th1RHS (p b : ℕ) [Fact p.Prime] : ℚ :=
  T b p - ((b : ℚ) - 1) ^ 2 / ((p : ℚ) - 1) ^ 2 * (WitnessHminus.wh_hminus p : ℚ) ^ 2

/-- Сумма квадратов остатков длинного деления: `residSumSq p b l = Σ_{i<l} r_i²`,
`r_i = b^i mod p` (аппарат `ConvS3Real.r3_r`). -/
def residSumSq (p b l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ) ^ 2

/-- Смешанная сумма `mixedSum p b l = Σ_{i<l} r_i·d_i`, где
`d_i = ⌊b·r_i/p⌋` — цифры периода (аппарат `ConvS3Real.r3_d`). -/
def mixedSum (p b l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l,
    (ConvS3Real.r3_r p b i : ℤ) * (ConvS3Real.r3_d p b i : ℤ)

/-- Сумма квадратов цифр периода в ℤ: `digitSumSqInt p b l = Σ_{i<l} d_i²`. -/
def digitSumSqInt (p b l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, (ConvS3Real.r3_d p b i : ℤ) ^ 2

/-! ### DEF-ЦЕЛИ (формулировки теорем статьи как Prop; доказательство — следующие волны) -/

/-- **DEF-ЦЕЛЬ (формула (3) статьи [A]).** Полный период (`ord_p(b) = p−1`):
`σ² = T(b,p)`. Формулируется здесь точно как в статье; доказательство требует
характерной арифметики (в статье — через суммы Дедекинда и Бернулли). -/
def variance_full_goal : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime], Nat.Coprime b p →
    orderOf (b : ZMod p) = p - 1 →
    variance (p - 1) (ConvS3Real.r3_d p b) = T b p

/-- **DEF-ЦЕЛЬ (Теорема 1 статьи [A]).** `p ≡ 3 (mod 4)`, `p > 3`,
`ord_p(b) = (p−1)/2`:  `σ² = T(b,p) − (b−1)²h(−p)²/(p−1)²`,
`h(−p) = WitnessHminus.wh_hminus p`. -/
def variance_th1_goal : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime], 3 < p → p % 4 = 3 → Nat.Coprime b p →
    orderOf (b : ZMod p) = (p - 1) / 2 →
    variance ((p - 1) / 2) (ConvS3Real.r3_d p b) = th1RHS p b

/-- **DEF-ЦЕЛЬ (Теорема 2 статьи [A]).** `p ≡ 1 (mod 4)`, `ord_p(b) = (p−1)/2`:
`σ² = T(b,p) + (2b/(p−1))·corr b p`, где `corr b p` — зарезервированное место для
характерной поправки `Σ_{d|b} χ(d)/φ(d) Σ_{ψ∈X_d⁻} ψ̄(p)B_{χψ}B_ψ̄` (комплексные
обобщённые числа Бернулли в этом файле не формализуются; параметр — честный интерфейс). -/
def variance_th2_goal (corr : ℕ → ℕ → ℚ) : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime], 3 < p → p % 4 = 1 → Nat.Coprime b p →
    orderOf (b : ZMod p) = (p - 1) / 2 →
    variance ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = T b p + 2 * (b : ℚ) / ((p : ℚ) - 1) * corr b p

/-! ## §2. Чистые тождества сумм (без Дедекинда и характеров) -/

/-- Согласованность: `digitSum` зависит только от значений цифр на `range l`. -/
lemma digitSum_congr (l : ℕ) {c c' : ℕ → ℕ} (h : ∀ j, j < l → c j = c' j) :
    digitSum l c = digitSum l c' := by
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h j (Finset.mem_range.mp hj)]

/-- Согласованность `digitSumSq`. -/
lemma digitSumSq_congr (l : ℕ) {c c' : ℕ → ℕ} (h : ∀ j, j < l → c j = c' j) :
    digitSumSq l c = digitSumSq l c' := by
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h j (Finset.mem_range.mp hj)]

/-- Согласованность `variance`. -/
theorem variance_congr (l : ℕ) {c c' : ℕ → ℕ} (h : ∀ j, j < l → c j = c' j) :
    variance l c = variance l c' := by
  unfold variance
  have hm : digitMean l c = digitMean l c' := by
    unfold digitMean
    rw [digitSum_congr l h]
  rw [hm]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h j (Finset.mem_range.mp hj)]

/-- Разложение сдвинутой суммы квадратов:
`Σ_{j<l} (c_j − m)² = Q − 2mS + l·m²` для любых цифр и любого `m : ℚ`. -/
lemma sum_centered_sq (l : ℕ) (c : ℕ → ℕ) (m : ℚ) :
    ∑ j ∈ Finset.range l, ((c j : ℚ) - m) ^ 2
      = digitSumSq l c - 2 * m * digitSum l c + (l : ℚ) * m ^ 2 := by
  unfold digitSumSq digitSum
  calc ∑ j ∈ Finset.range l, ((c j : ℚ) - m) ^ 2
      = ∑ j ∈ Finset.range l, (((c j : ℚ)) ^ 2 - 2 * m * (c j : ℚ) + m ^ 2) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = ∑ j ∈ Finset.range l, (((c j : ℚ)) ^ 2 - 2 * m * (c j : ℚ))
          + ∑ j ∈ Finset.range l, m ^ 2 := by
        rw [Finset.sum_add_distrib]
    _ = (∑ j ∈ Finset.range l, ((c j : ℚ)) ^ 2
          - ∑ j ∈ Finset.range l, 2 * m * (c j : ℚ))
          + ∑ j ∈ Finset.range l, m ^ 2 := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ j ∈ Finset.range l, ((c j : ℚ)) ^ 2
          - 2 * m * (∑ j ∈ Finset.range l, (c j : ℚ)) + (l : ℚ) * m ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Центрирование истинным средним:** `Σ_{j<l} (c_j − S/l)² = Q − S²/l`
(при `l ≠ 0`). -/
lemma sum_centered_sq_mean (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) :
    ∑ j ∈ Finset.range l, ((c j : ℚ) - digitMean l c) ^ 2
      = digitSumSq l c - (digitSum l c) ^ 2 / (l : ℚ) := by
  rw [sum_centered_sq]
  unfold digitMean
  field_simp
  ring

/-- **Главное масштабированное тождество дисперсии:** `l²·σ² = l·Q − S²`
(без делений на `l` внутри — все деленные величины сосредоточены в определении σ²). -/
theorem variance_mul_sq (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) :
    variance l c * (l : ℚ) ^ 2 = varScaled l c := by
  unfold variance varScaled
  rw [sum_centered_sq_mean l hl c]
  field_simp

/-- `varScaled l c = l · Σ_{j<l} (c_j − m)²` — «числитель» дисперсии как сумма
квадратов отклонений, умноженная на длину (при `l ≠ 0`). -/
lemma varScaled_eq_mul_centered (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) :
    varScaled l c
      = (l : ℚ) * ∑ j ∈ Finset.range l, ((c j : ℚ) - digitMean l c) ^ 2 := by
  rw [← variance_mul_sq l hl c]
  unfold variance
  field_simp

/-- Эквивалентная форма: `σ² = (l·Q − S²)/l²`. -/
theorem variance_eq_scaled (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) :
    variance l c = varScaled l c / (l : ℚ) ^ 2 := by
  rw [← variance_mul_sq l hl c]
  field_simp

/-- **Формула через среднее:** если `S = m·l`, то `σ² = Q/l − m²`
(в частности, при известном среднем дисперсия выражается через Σc²). -/
theorem variance_eq_of_mean (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) (m : ℚ)
    (hS : digitSum l c = m * (l : ℚ)) :
    variance l c = digitSumSq l c / (l : ℚ) - m ^ 2 := by
  unfold variance
  rw [sum_centered_sq_mean l hl c, hS]
  field_simp

/-- **Семейство S = 0:** если сумма цифр нулевая, дисперсия равна `Q/l`
(центр `m = 0`). -/
theorem variance_of_digitSum_zero (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ)
    (hS : digitSum l c = 0) :
    variance l c = digitSumSq l c / (l : ℚ) := by
  have h := variance_eq_of_mean l hl c 0 (by rw [hS]; ring)
  simpa using h

/-- Форма с явным центром: `σ² = (1/l)·Σ(c_j − m)²`, если среднее равно `m`. -/
theorem variance_eq_centered (l : ℕ) (c : ℕ → ℕ) (m : ℚ)
    (hm : digitMean l c = m) :
    variance l c = (1 / (l : ℚ)) * ∑ j ∈ Finset.range l, ((c j : ℚ) - m) ^ 2 := by
  unfold variance
  rw [hm]

/-- Дисперсия неотрицательна. -/
theorem variance_nonneg (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) :
    0 ≤ variance l c := by
  have hpos : (0 : ℚ) < (l : ℚ) := lt_of_le_of_ne (Nat.cast_nonneg l) (Ne.symm hl)
  unfold variance
  exact mul_nonneg (le_of_lt (one_div_pos.mpr hpos))
    (Finset.sum_nonneg (fun j _ => sq_nonneg _))

/-- Числитель `l·Q − S²` неотрицателен (неравенство Коши–Шварца в масштабе). -/
theorem varScaled_nonneg (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) :
    0 ≤ varScaled l c := by
  rw [← variance_mul_sq l hl c]
  exact mul_nonneg (variance_nonneg l hl c) (sq_nonneg _)

/-- Тривиальный случай `l = 0` (пустой период): дисперсия равна нулю. -/
theorem variance_zero_length (c : ℕ → ℕ) : variance 0 c = 0 := by
  simp [variance, digitMean, digitSum]

/-- Постоянные цифры (`c_j = d`): дисперсия равна нулю (включая «бинарный» случай
`l = 1`, где центр совпадает с единственной цифрой). -/
theorem variance_of_const (l : ℕ) (hl : (l : ℚ) ≠ 0) (c : ℕ → ℕ) (d : ℕ)
    (h : ∀ j, j < l → c j = d) :
    variance l c = 0 := by
  have hS : digitSum l c = (l : ℚ) * d := by
    unfold digitSum
    calc ∑ j ∈ Finset.range l, (c j : ℚ)
        = ∑ j ∈ Finset.range l, (d : ℚ) :=
          Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])
      _ = (l : ℚ) * (d : ℚ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm : digitMean l c = (d : ℚ) := by
    unfold digitMean
    rw [hS]
    field_simp
  have hsum : ∑ j ∈ Finset.range l, ((c j : ℚ) - digitMean l c) ^ 2 = 0 := by
    rw [hm]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [h j (Finset.mem_range.mp hj)]
    ring
  unfold variance
  rw [hsum, mul_zero]

/-! ## §3. Стык с аппаратом GiriMean (цифры/остатки длинного деления) -/

/-- Сумма цифр длинного деления есть `giri_S` (сумма `r3_d`), скастованная в ℚ. -/
lemma digitSum_r3d (p b l : ℕ) :
    digitSum l (ConvS3Real.r3_d p b) = (GiriMean.giri_S p b l : ℚ) := by
  unfold digitSum GiriMean.giri_S
  push_cast
  ring

/-- Сумма квадратов цифр длинного деления есть каст `digitSumSqInt`. -/
lemma digitSumSq_r3d (p b l : ℕ) :
    digitSumSq l (ConvS3Real.r3_d p b) = (digitSumSqInt p b l : ℚ) := by
  unfold digitSumSq digitSumSqInt
  push_cast
  ring

/-- **Дисперсия цифр через аппарат GiriMean:**
`σ² = (l·Qℤ − giri_S(b)²)/l²` — делений нет, всё в целочисленных суммах
(кроме финального нормирования на `l²`). -/
theorem variance_r3d_eq (p b l : ℕ) (hl : (l : ℚ) ≠ 0) :
    variance l (ConvS3Real.r3_d p b)
      = ((l : ℚ) * (digitSumSqInt p b l : ℚ) - (GiriMean.giri_S p b l : ℚ) ^ 2)
          / (l : ℚ) ^ 2 := by
  rw [variance_eq_scaled l hl]
  unfold varScaled
  rw [digitSumSq_r3d, digitSum_r3d]

/-- Helper: `↑(p−1) = ↑p − 1` в ℚ для простого `p`. -/
lemma cast_pred_Q (p : ℕ) [Fact p.Prime] :
    (((p - 1 : ℕ)) : ℚ) = (p : ℚ) - 1 := by
  rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]

/-- Helper: `↑(p−1) ≠ 0` в ℚ для простого `p`. -/
lemma cast_pred_Q_ne_zero (p : ℕ) [Fact p.Prime] :
    (((p - 1 : ℕ)) : ℚ) ≠ 0 := by
  rw [cast_pred_Q p]
  have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  linarith

/-- **Сумма цифр полного периода** (`q = p−1`, `b` — первообразный корень):
`S = (b−1)(p−1)/2` — следствие `GiriMean.giri_full_period_two_mul`
(`p·S = (b−1)·R` и биекция остатков). -/
theorem digitSum_full_period (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    digitSum (p - 1) (ConvS3Real.r3_d p b) = ((b : ℚ) - 1) / 2 * ((p : ℚ) - 1) := by
  rw [digitSum_r3d]
  have h2 := GiriMean.giri_full_period_two_mul p b hcop hord
  have h2Q : (2 : ℚ) * (GiriMean.giri_S p b (p - 1) : ℚ)
      = ((b : ℚ) - 1) * ((p : ℚ) - 1) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) h2
    push_cast at this
    exact this
  linarith [h2Q]

/-- Среднее цифр полного периода равно `(b−1)/2` (это «m = (b−1)/2» из [A]). -/
theorem digitMean_full_period (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    digitMean (p - 1) (ConvS3Real.r3_d p b) = ((b : ℚ) - 1) / 2 := by
  unfold digitMean
  rw [digitSum_full_period p b hcop hord]
  have hl := cast_pred_Q_ne_zero p
  rw [cast_pred_Q p] at hl ⊢
  field_simp

/-- **Дисперсия полного периода в центрированной форме:**
`σ² = (1/(p−1))·Σ_{j<p−1} (d_j − (b−1)/2)²` — среднее действительно `(b−1)/2`. -/
theorem variance_full_period (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    variance (p - 1) (ConvS3Real.r3_d p b)
      = (1 / ((p : ℚ) - 1)) * ∑ j ∈ Finset.range (p - 1),
          ((ConvS3Real.r3_d p b j : ℚ) - ((b : ℚ) - 1) / 2) ^ 2 := by
  unfold variance
  rw [digitMean_full_period p b hcop hord, cast_pred_Q p]

/-- **Дисперсия полного периода через Q:** `σ² = Q/(p−1) − ((b−1)/2)²`. -/
theorem variance_full_period_sq (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    variance (p - 1) (ConvS3Real.r3_d p b)
      = digitSumSq (p - 1) (ConvS3Real.r3_d p b) / ((p : ℚ) - 1)
          - (((b : ℚ) - 1) / 2) ^ 2 := by
  have hl := cast_pred_Q_ne_zero p
  have hS : digitSum (p - 1) (ConvS3Real.r3_d p b)
      = ((b : ℚ) - 1) / 2 * (((p - 1 : ℕ)) : ℚ) := by
    rw [digitSum_full_period p b hcop hord]
    rw [cast_pred_Q p]
  rw [variance_eq_of_mean (p - 1) hl _ (((b : ℚ) - 1) / 2) hS, cast_pred_Q p]

/-- **Чётный случай `p ≡ 1 (mod 4)` (поправка E = 0):** если вторая половина цифр —
поразрядный комплемент первой (`d_{m+i} = b−1−d_i`, ср. `WitnessSumHalf.wsh_sum_complement`
и `GiriMean.giri_mean_even`), то `S = (b−1)·m` и
`σ² = Q/(2m) − ((b−1)/2)²`.  Это ровно случай чётного характера Лежандра в [A]. -/
theorem variance_even_of_complement (b m : ℕ) (d : ℕ → ℕ) (hb1 : 1 ≤ b)
    (hd : ∀ i, i < m → d i ≤ b - 1)
    (hcomp : ∀ i, i < m → d (m + i) = b - 1 - d i)
    (hm : ((2 * m : ℕ) : ℚ) ≠ 0) :
    variance (2 * m) d
      = digitSumSq (2 * m) d / ((2 * m : ℕ) : ℚ) - (((b : ℚ) - 1) / 2) ^ 2 := by
  have hS : digitSum (2 * m) d = (((b : ℚ) - 1) / 2) * (((2 * m : ℕ)) : ℚ) := by
    unfold digitSum
    have h := WitnessSumHalf.wsh_sum_complement b m d hb1 hd hcomp
    have hc := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hc
    rw [hc]
    push_cast
    ring
  exact variance_eq_of_mean (2 * m) hm d (((b : ℚ) - 1) / 2) hS

/-- **Интерфейс Теоремы 1 (случай q = 2, `p ≡ 3 mod 4`).** Если сумма остатков
подгруппы ⟨b⟩ даёт `2R = p(l − h₋)` (это и есть `[B_χ]₀ = B_χ = −h(−p)`,
`GiriMean.giri_half_q2_of_hminus`), то
`S = (b−1)(l − h₋)/2` и `σ² = Q/l − ((b−1)(l − h₋)/(2l))²`. -/
theorem variance_half_q2_of_hminus (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l)
    (hcorr : 2 * GiriMean.giri_R p b l
      = (p : ℤ) * ((l : ℤ) - WitnessHminus.wh_hminus p))
    (hl : (l : ℚ) ≠ 0) :
    variance l (ConvS3Real.r3_d p b)
      = digitSumSq l (ConvS3Real.r3_d p b) / (l : ℚ)
        - (((b : ℚ) - 1) * ((l : ℚ) - (WitnessHminus.wh_hminus p : ℚ)) / (2 * (l : ℚ))) ^ 2 := by
  have hS : digitSum l (ConvS3Real.r3_d p b)
      = (((b : ℚ) - 1) * ((l : ℚ) - (WitnessHminus.wh_hminus p : ℚ)) / (2 * (l : ℚ)))
          * (l : ℚ) := by
    rw [digitSum_r3d]
    have h2 := GiriMean.giri_half_q2_of_hminus p b l hord hcorr
    have h2Q : (2 : ℚ) * (GiriMean.giri_S p b l : ℚ)
        = ((b : ℚ) - 1) * ((l : ℚ) - (WitnessHminus.wh_hminus p : ℚ)) := by
      have := congrArg (fun z : ℤ => (z : ℚ)) h2
      push_cast at this
      exact this
    have hhalf : (GiriMean.giri_S p b l : ℚ)
        = ((b : ℚ) - 1) * ((l : ℚ) - (WitnessHminus.wh_hminus p : ℚ)) / 2 := by
      field_simp
      linarith [h2Q]
    rw [hhalf]
    field_simp
  rw [variance_eq_of_mean l hl _ _ hS]

/-! ## §4. Квадраты цифр ↔ квадраты остатков («квадратичный телескоп») -/

/-- Длинное деление в ℤ: `b·r_i = p·d_i + r_{i+1}` (для всех i, без ограничения). -/
lemma r3_long_int (p b i : ℕ) :
    (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ)
      = (p : ℤ) * (ConvS3Real.r3_d p b i : ℤ) + (ConvS3Real.r3_r p b (i + 1) : ℤ) := by
  have hlong_nat : b * ConvS3Real.r3_r p b i
      = ConvS3Real.r3_d p b i * p + ConvS3Real.r3_r p b (i + 1) := by
    have hnat := Nat.div_add_mod (b * (b ^ i % p)) p
    have hrem : b * (b ^ i % p) % p = b ^ (i + 1) % p :=
      ConvS3Real.r3_mul_mod_next p b i
    have hnat' : (b * (b ^ i % p)) / p * p + b ^ (i + 1) % p = b * (b ^ i % p) := by
      rw [hrem] at hnat
      simpa [Nat.mul_comm] using hnat
    unfold ConvS3Real.r3_r ConvS3Real.r3_d
    exact hnat'.symm
  have hcast : (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ)
      = (ConvS3Real.r3_d p b i : ℤ) * (p : ℤ) + (ConvS3Real.r3_r p b (i + 1) : ℤ) := by
    exact_mod_cast hlong_nat
  rw [mul_comm (ConvS3Real.r3_d p b i : ℤ) (p : ℤ)] at hcast
  exact hcast

/-- **Квадратичный телескоп** (аналог `GiriMean.giri_telescope` для квадратов):
для `l = ord_p(b)`
    `(b²−1)·Σ r_i² = 2bp·Σ r_i·d_i − p²·Σ d_i²`.
Вывод: `(b r_i)² − r_{i+1}² = (b r_i − r_{i+1})(b r_i + r_{i+1}) = p d_i(2b r_i − p d_i)`
и периодичность `r_l = r_0`.  Это точная связь Σd² с Σr² и смешанной суммой. -/
theorem r3_sq_telescope (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l) :
    ((b : ℤ) ^ 2 - 1) * residSumSq p b l
      = 2 * (b : ℤ) * (p : ℤ) * mixedSum p b l
        - (p : ℤ) ^ 2 * digitSumSqInt p b l := by
  have hstep : ∀ i : ℕ,
      (b : ℤ) ^ 2 * (ConvS3Real.r3_r p b i : ℤ) ^ 2
        - (ConvS3Real.r3_r p b (i + 1) : ℤ) ^ 2
      = 2 * (b : ℤ) * (p : ℤ)
          * ((ConvS3Real.r3_r p b i : ℤ) * (ConvS3Real.r3_d p b i : ℤ))
        - (p : ℤ) ^ 2 * (ConvS3Real.r3_d p b i : ℤ) ^ 2 := by
    intro i
    have h := r3_long_int p b i
    have hr : (ConvS3Real.r3_r p b (i + 1) : ℤ)
        = (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ)
          - (p : ℤ) * (ConvS3Real.r3_d p b i : ℤ) := by
      linarith [h]
    rw [hr]
    ring
  have hper : (ConvS3Real.r3_r p b l : ℤ) = (ConvS3Real.r3_r p b 0 : ℤ) := by
    rw [GiriMean.giri_r3_period p b l hord]
  have hperm : (∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b (i + 1) : ℤ) ^ 2)
      = ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ) ^ 2 := by
    have hA := Finset.sum_range_succ' (fun i => (ConvS3Real.r3_r p b i : ℤ) ^ 2) l
    have hB := Finset.sum_range_succ (fun i => (ConvS3Real.r3_r p b i : ℤ) ^ 2) l
    nlinarith [hA, hB, hper]
  have hmain : (b : ℤ) ^ 2 * residSumSq p b l
        - ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b (i + 1) : ℤ) ^ 2
      = 2 * (b : ℤ) * (p : ℤ) * mixedSum p b l
        - (p : ℤ) ^ 2 * digitSumSqInt p b l := by
    unfold residSumSq mixedSum digitSumSqInt
    calc (b : ℤ) ^ 2 * (∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ) ^ 2)
          - ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b (i + 1) : ℤ) ^ 2
        = ∑ i ∈ Finset.range l,
            ((b : ℤ) ^ 2 * (ConvS3Real.r3_r p b i : ℤ) ^ 2
              - (ConvS3Real.r3_r p b (i + 1) : ℤ) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ i ∈ Finset.range l,
            (2 * (b : ℤ) * (p : ℤ)
              * ((ConvS3Real.r3_r p b i : ℤ) * (ConvS3Real.r3_d p b i : ℤ))
              - (p : ℤ) ^ 2 * (ConvS3Real.r3_d p b i : ℤ) ^ 2) :=
          Finset.sum_congr rfl (fun i _ => hstep i)
      _ = 2 * (b : ℤ) * (p : ℤ)
            * (∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ) * (ConvS3Real.r3_d p b i : ℤ))
          - (p : ℤ) ^ 2 * (∑ i ∈ Finset.range l, (ConvS3Real.r3_d p b i : ℤ) ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hperm] at hmain
  unfold residSumSq mixedSum digitSumSqInt at hmain ⊢
  linarith [hmain]

/-- Решённая форма телескопа: `p²·Σd² = 2bp·Σ r_i d_i − (b²−1)·Σr²`. -/
theorem r3_sq_solve (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l) :
    (p : ℤ) ^ 2 * digitSumSqInt p b l
      = 2 * (b : ℤ) * (p : ℤ) * mixedSum p b l
        - ((b : ℤ) ^ 2 - 1) * residSumSq p b l := by
  linarith [r3_sq_telescope p b l hord]

/-- **Σd² через суммы остатков (в ℚ):**
`Q = (2bp·Σ r_i d_i − (b²−1)·Σ r_i²)/p²` — все «арифметические» входы сосредоточены
в суммах по подгруппе ⟨b⟩ (ср. `GiriMean.giri_R`); Дедекиндова/характерная часть —
это то, как эти суммы выражаются дальше. -/
theorem digitSumSq_r3d_eq (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l) (hp : p ≠ 0) :
    digitSumSq l (ConvS3Real.r3_d p b)
      = (2 * (b : ℚ) * (p : ℚ) * (mixedSum p b l : ℚ)
          - ((b : ℚ) ^ 2 - 1) * (residSumSq p b l : ℚ)) / (p : ℚ) ^ 2 := by
  rw [digitSumSq_r3d]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (r3_sq_solve p b l hord)
  push_cast at h
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff (pow_ne_zero 2 hpQ)]
  linarith [h]

/-! ## §5. Численные инстансы (сверено python3/Fraction; см. §4 отчёта) -/

/-- `s(151,10) = 3/5` — значение из примера статьи [A]. -/
theorem dedekind_151_10 :
    DedekindStart.dedekindSum ((151 : ℕ) : ℤ) ((10 : ℕ) : ℤ) = 3 / 5 := by
  native_decide

/-- `s(43,10) = 0`. -/
theorem dedekind_43_10 :
    DedekindStart.dedekindSum ((43 : ℕ) : ℤ) ((10 : ℕ) : ℤ) = 0 := by
  native_decide

/-- `s(7,3) = 1/18`. -/
theorem dedekind_7_3 :
    DedekindStart.dedekindSum ((7 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1 / 18 := by
  native_decide

/-- `s(7,2) = 0` (`((1/2)) = 0`). -/
theorem dedekind_7_2 :
    DedekindStart.dedekindSum ((7 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 0 := by
  native_decide

/-- `T(10,151) = 33/4` (пример статьи: σ² = 33/4 − 9²·49/150² = 5046/625 = 8.0736). -/
theorem T_10_151 : T 10 151 = 33 / 4 := by
  unfold T
  rw [dedekind_151_10]
  norm_num

/-- `T(10,43) = 223/28`. -/
theorem T_10_43 : T 10 43 = 223 / 28 := by
  unfold T
  rw [dedekind_43_10]
  norm_num

/-- `T(3,7) = 2/3` (полный период, b = 3). -/
theorem T_3_7 : T 3 7 = 2 / 3 := by
  unfold T
  rw [dedekind_7_3]
  norm_num

/-- `T(2,7) = 1/4` (q = 2, p = 7 ≡ 3 mod 4). -/
theorem T_2_7 : T 2 7 = 1 / 4 := by
  unfold T
  rw [dedekind_7_2]
  norm_num

-- ============================================================
-- p = 151, b = 10: период 1/151 из 75 цифр (пример статьи [A])
-- ============================================================

/-- Цифры периода 1/151 = 0.(006622516556291390728476821192052980132450331125827814569536423841059602649)
(75 цифр, проверено python-ом). -/
def v151_d : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 6
  | 3 => 6
  | 4 => 2
  | 5 => 2
  | 6 => 5
  | 7 => 1
  | 8 => 6
  | 9 => 5
  | 10 => 5
  | 11 => 6
  | 12 => 2
  | 13 => 9
  | 14 => 1
  | 15 => 3
  | 16 => 9
  | 17 => 0
  | 18 => 7
  | 19 => 2
  | 20 => 8
  | 21 => 4
  | 22 => 7
  | 23 => 6
  | 24 => 8
  | 25 => 2
  | 26 => 1
  | 27 => 1
  | 28 => 9
  | 29 => 2
  | 30 => 0
  | 31 => 5
  | 32 => 2
  | 33 => 9
  | 34 => 8
  | 35 => 0
  | 36 => 1
  | 37 => 3
  | 38 => 2
  | 39 => 4
  | 40 => 5
  | 41 => 0
  | 42 => 3
  | 43 => 3
  | 44 => 1
  | 45 => 1
  | 46 => 2
  | 47 => 5
  | 48 => 8
  | 49 => 2
  | 50 => 7
  | 51 => 8
  | 52 => 1
  | 53 => 4
  | 54 => 5
  | 55 => 6
  | 56 => 9
  | 57 => 5
  | 58 => 3
  | 59 => 6
  | 60 => 4
  | 61 => 2
  | 62 => 3
  | 63 => 8
  | 64 => 4
  | 65 => 1
  | 66 => 0
  | 67 => 5
  | 68 => 9
  | 69 => 6
  | 70 => 0
  | 71 => 2
  | 72 => 6
  | 73 => 4
  | 74 => 9
  | _ => 0

/-- `S = Σ c_j = 306` для p = 151, b = 10 (период 75 цифр). -/
theorem v151_S : digitSum 75 v151_d = 306 := by native_decide

/-- `Q = Σ c_j² = 1854`. -/
theorem v151_Q : digitSumSq 75 v151_d = 1854 := by native_decide

/-- Среднее: `m = 306/75 = 102/25` (совпадает с `(b−1)(l−h₋)/(2l)` для l = 75, h₋ = 7:
`9·68/150 = 102/25`). -/
theorem v151_mean : digitMean 75 v151_d = 102 / 25 := by
  rw [digitMean, v151_S]
  norm_num

/-- Масштабированное тождество: `σ²·75² = 75·1854 − 306² = 45414`. -/
theorem v151_mul : variance 75 v151_d * (((75 : ℕ)) : ℚ) ^ 2 = 45414 := by
  rw [variance_mul_sq 75 (by norm_num) v151_d]
  unfold varScaled
  rw [v151_Q, v151_S]
  norm_num

/-- **σ² = 5046/625 = 8.0736 для p = 151, b = 10** — численный пример статьи [A]. -/
theorem v151_variance : variance 75 v151_d = 5046 / 625 := by
  rw [variance_eq_scaled 75 (by norm_num) v151_d]
  unfold varScaled
  rw [v151_Q, v151_S]
  norm_num

/-- Тот же экземпляр через среднее: `σ² = Q/75 − (102/25)²` (`variance_eq_of_mean`). -/
theorem v151_variance_via_mean :
    variance 75 v151_d = digitSumSq 75 v151_d / (75 : ℚ) - (102 / 25) ^ 2 := by
  refine variance_eq_of_mean 75 (by norm_num) v151_d (102 / 25) ?_
  rw [v151_S]
  norm_num

/-- Цифры `v151_d` совпадают с длинным делением `ConvS3Real.r3_d 151 10`. -/
theorem v151_d_eq_r3d : ∀ i, i < 75 → ConvS3Real.r3_d 151 10 i = v151_d i := by
  intro i hi
  interval_cases i <;> decide

/-- Дисперсия на настоящих цифрах длинного деления: `σ² = 5046/625`. -/
theorem v151_variance_r3d : variance 75 (ConvS3Real.r3_d 151 10) = 5046 / 625 := by
  rw [variance_congr 75 v151_d_eq_r3d]
  exact v151_variance

-- ============================================================
-- h(−151) = 7: сумма Дирихле S(151) = Σ k·(k/151) = −1057
-- ============================================================

instance instPrime151 : Fact (Nat.Prime 151) := ⟨by norm_num⟩

/-- Σ_{a<151} a·(a/151) = −1057 (проверка через h(−151) = 7: Σ = −p·h). -/
theorem dirichlet_151 : WitnessHminus.wh_dirichletSum 151 = -1057 := by
  norm_num [WitnessHminus.wh_dirichletSum, Finset.sum_range_succ]

/-- `h₋(151) = h(−151) = 7`. -/
theorem hminus_151 : WitnessHminus.wh_hminus 151 = 7 := by
  unfold WitnessHminus.wh_hminus
  rw [dirichlet_151]
  norm_num

/-- **Численная проверка Теоремы 1 [A] для p = 151, b = 10:**
`σ² = 5046/625 = T(10,151) − 9²·h(−151)²/150²` (h(−151) = 7, T = 33/4). -/
theorem v151_th1_check :
    variance 75 v151_d
      = T 10 151 - ((10 : ℚ) - 1) ^ 2 / ((151 : ℚ) - 1) ^ 2
          * (WitnessHminus.wh_hminus 151 : ℚ) ^ 2 := by
  rw [hminus_151, v151_variance, T_10_151]
  norm_num

/-- Правая часть def-цели `variance_th1_goal` для p = 151, b = 10 равна
буквально значению из статьи: `th1RHS 151 10 = 5046/625`. -/
theorem th1RHS_151 : th1RHS 151 10 = 5046 / 625 := by
  unfold th1RHS
  rw [hminus_151, T_10_151]
  norm_num

-- ============================================================
-- p = 43, b = 10 (q = 2, p ≡ 3 mod 4, h(−43) = 1): σ² = 388/49
-- ============================================================

/-- `S = 90` для периода 1/43 (21 цифра; ср. `WitnessSumHalf.wsh_S43`). -/
theorem v43_S : digitSum 21 WitnessSumHalf.wsh_d43 = 90 := by native_decide

/-- `Q = Σ c_j² = 552`. -/
theorem v43_Q : digitSumSq 21 WitnessSumHalf.wsh_d43 = 552 := by native_decide

/-- Среднее `m = 90/21 = 30/7`. -/
theorem v43_mean : digitMean 21 WitnessSumHalf.wsh_d43 = 30 / 7 := by
  rw [digitMean, v43_S]
  norm_num

/-- **σ² = 388/49 для p = 43, b = 10** (цифры — `wsh_d43`). -/
theorem v43_variance : variance 21 WitnessSumHalf.wsh_d43 = 388 / 49 := by
  rw [variance_eq_scaled 21 (by norm_num) WitnessSumHalf.wsh_d43]
  unfold varScaled
  rw [v43_Q, v43_S]
  norm_num

/-- Форма через среднее: `σ² = 552/21 − (30/7)²`. -/
theorem v43_variance_via_mean :
    variance 21 WitnessSumHalf.wsh_d43
      = digitSumSq 21 WitnessSumHalf.wsh_d43 / (21 : ℚ) - (30 / 7) ^ 2 := by
  refine variance_eq_of_mean 21 (by norm_num) WitnessSumHalf.wsh_d43 (30 / 7) ?_
  rw [v43_S]
  norm_num

/-- **Численная проверка Теоремы 1 для p = 43, b = 10:**
`σ² = 388/49 = T(10,43) − 9²/42²` (h(−43) = 1). -/
theorem v43_th1_check :
    variance 21 WitnessSumHalf.wsh_d43
      = T 10 43 - ((10 : ℚ) - 1) ^ 2 / ((43 : ℚ) - 1) ^ 2
          * (WitnessHminus.wh_hminus 43 : ℚ) ^ 2 := by
  rw [WitnessSumHalf.wsh_hminus43, v43_variance, T_10_43]
  norm_num

/-- Правая часть def-цели `variance_th1_goal` для p = 43, b = 10: `388/49`. -/
theorem th1RHS_43 : th1RHS 43 10 = 388 / 49 := by
  unfold th1RHS
  rw [WitnessSumHalf.wsh_hminus43, T_10_43]
  norm_num

-- ============================================================
-- Мелкие экземпляры: p = 7 (b = 2 и b = 3), p = 13 (b = 10)
-- ============================================================

/-- p = 7, b = 2 (q = 2 = 3, h(−7) = 1): период 1/7 = 0.(001)₂, σ² = 2/9. -/
theorem variance_7_2 : variance 3 (ConvS3Real.r3_d 7 2) = 2 / 9 := by native_decide

/-- p = 7, b = 2: численная проверка Теоремы 1:
`σ² = 2/9 = T(2,7) − 1/36`. -/
theorem v7_2_th1_check :
    variance 3 (ConvS3Real.r3_d 7 2)
      = T 2 7 - ((2 : ℚ) - 1) ^ 2 / ((7 : ℚ) - 1) ^ 2
          * (WitnessHminus.wh_hminus 7 : ℚ) ^ 2 := by
  rw [WitnessHminus.wh_hminus7, variance_7_2, T_2_7]
  norm_num

/-- Правая часть def-цели `variance_th1_goal` для p = 7, b = 2 (минимальный случай):
`th1RHS 7 2 = 2/9`. -/
theorem th1RHS_7 : th1RHS 7 2 = 2 / 9 := by
  unfold th1RHS
  rw [WitnessHminus.wh_hminus7, T_2_7]
  norm_num

/-- p = 7, b = 3 (полный период, формула (3)): 1/7 = 0.(010212)₃, σ² = 2/3 = T(3,7). -/
theorem variance_7_3 : variance 6 (ConvS3Real.r3_d 7 3) = 2 / 3 := by native_decide

/-- p = 7, b = 3: σ² = T(3,7) — численная проверка формулы (3). -/
theorem v7_3_formula3 : variance 6 (ConvS3Real.r3_d 7 3) = T 3 7 := by
  rw [variance_7_3, T_3_7]

/-- p = 7, b = 3: среднее полного периода `(3−1)/2 = 1` (следствие
`digitMean_full_period`; `orderOf (3 : ZMod 7) = 6` — из `GiriMean`). -/
theorem digitMean_7_3 :
    digitMean 6 (ConvS3Real.r3_d 7 3) = ((3 : ℚ) - 1) / 2 :=
  digitMean_full_period 7 3 (by decide) GiriMean.giri_orderOf_3_7

/-- p = 7, b = 3: форма полного периода через Q. -/
theorem variance_7_3_full :
    variance 6 (ConvS3Real.r3_d 7 3)
      = digitSumSq 6 (ConvS3Real.r3_d 7 3) / ((7 : ℚ) - 1) - (((3 : ℚ) - 1) / 2) ^ 2 :=
  variance_full_period_sq 7 3 (by decide) GiriMean.giri_orderOf_3_7

/-- p = 13, b = 10 (p ≡ 1 mod 4, случай чётного χ, E = 0): период 1/13 = 0.(076923),
σ² = Q/6 − (9/2)²` — через формальную лемму комплемента половинок
(`WitnessSumHalf.wsh_d13_le9`, `WitnessSumHalf.wsh_d13_complement`). -/
theorem variance_13_10 :
    variance 6 WitnessHalf.whf_d13
      = digitSumSq 6 WitnessHalf.whf_d13 / 6 - (((10 : ℚ) - 1) / 2) ^ 2 :=
  variance_even_of_complement 10 3 WitnessHalf.whf_d13 (by norm_num)
    WitnessSumHalf.wsh_d13_le9 WitnessSumHalf.wsh_d13_complement (by norm_num)

/-- p = 13, b = 10: `σ² = 115/12` (сверено python-ом; S = 27, Q = 179). -/
theorem variance_13_10_value : variance 6 WitnessHalf.whf_d13 = 115 / 12 := by
  rw [variance_13_10]
  have hQ : digitSumSq 6 WitnessHalf.whf_d13 = 179 := by native_decide
  rw [hQ]
  norm_num

/-- p = 43, b = 10: дисперсия настоящих цифр длинного деления `r3_d` равна
значению на `wsh_d43` (согласованность двух массивов цифр, σ² = 388/49). -/
theorem v43_d_eq_r3d : ∀ i, i < 21 → ConvS3Real.r3_d 43 10 i = WitnessSumHalf.wsh_d43 i := by
  intro i hi
  interval_cases i <;> decide

/-- p = 43, b = 10: σ² = 388/49 на цифрах `r3_d` (через `variance_congr`). -/
theorem v43_variance_r3d : variance 21 (ConvS3Real.r3_d 43 10) = 388 / 49 := by
  rw [variance_congr 21 v43_d_eq_r3d]
  exact v43_variance

/-! ## §6. План стыковки с дедекиндовыми суммами и характерами (комментарий)

  ЧТО УЖЕ СОБРАНО.
   * `T` определён буквально по (3) через `DedekindStart.dedekindSum` (тот же
     аппарат `saw`, что в dedekind_start.lean; 0 sorry, RC=0).
   * `variance_mul_sq` / `variance_eq_scaled` сводят σ² к целочисленным Q и S.
   * `variance_r3d_eq` выражает σ² цифр через `GiriMean.giri_S` и `digitSumSqInt`.
   * `digitSumSq_r3d_eq` (квадратичный телескоп §4) выражает Q = Σd² через Σr² и
     Σ r_i d_i — то есть вся «неглубокая» арифметика σ² замкнута на суммы по
     подгруппе ⟨b⟩ (ср. `GiriMean.giri_R`, mean-value формула).
   * Полный период (q = 1): `digitMean_full_period` + `variance_full_period[_sq]`
     дают σ² = Q/(p−1) − ((b−1)/2)²; численно проверено (p=7,b=3; p=47: 735/92 = T).
   * q = 2 (Th1): `variance_half_q2_of_hminus` — если `2R = p(l − h₋)` (глубокий вход
     о сумме остатков, формализованный в `GiriMean.giri_half_q2_of_hminus`), то
     σ² = Q/l − ((b−1)(l − h₋)/(2l))²; численно: p=7,b=2; p=43,b=10; p=151,b=10.
   * p ≡ 1 mod 4 (Th2, поправка E = 0 — чётный χ): `variance_even_of_complement`.

  ЧТО ОСТАЁТСЯ ДЛЯ СЛЕДУЮЩИХ ВОЛН (глубокие входы, «Дедекинд + характеры»):
   (i)  Доказать, что для q = 2, p ≡ 3 mod 4 сумма остатков даёт `2R = p(l − h₋)` —
        это равносильно `[B_χ]₀ = B_χ = −h(−p)`; в проекте формула Дирихле
        формализована как связь `WitnessHminus.wh_hminus` с числом классов
        (`GiriLinked.wh_hminus_eq_classNumber`, `GiriLinked.wh_hminus_eq_hMinus`).
        После этого `variance_th1_goal` (и совпадение с `T` через `r3_sq_solve`)
        превращается в цель вида «Σd² и S через Σr², Σ r·d и h₋».
   (ii) Выразить Σ_{i<l} r_i и Σ_{i<l} r_i² (при l = (p−1)/2) через суммы Дедекинда/
        числа классов — здесь нужны суммы характеров (ср. [B] 2606.04512) и
        `DedekindStart`-взаимность `s(m,n) + s(n,m) = −1/4 + (m²+n²+1)/(12mn)`
        (заготовка в конце dedekind_start.lean), чтобы T(b,p) «съелся» с σ².
   (iii) Чётный случай: комплемент половинок даёт E = 0 только для l = (p−1)/2;
        для общего Th2 [A] нужны B_{χψ} — обобщённые числа Бернулли характеров
        (в этом файле место под них зарезервировано параметром `corr` в
        `variance_th2_goal`).
-/

end VarianceStart
