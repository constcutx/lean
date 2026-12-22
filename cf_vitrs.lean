import Mathlib
import rota_music

/-!
# cf_vitrs.lean — ЦЕПНАЯ ДРОБЬ log₂(3/2): ВИТРИНЫ КОНВЕРГЕНТОВ (музыкальная линия, P3)

Целочисленные витрины «q-го приближения» — БЕЗ вещественных логарифмов:
приближение дроби `p/q` к `log₂(3/2)` проверяется сравнением натуральных
степеней двойки и тройки.

Данные (ath/research/vis_ctf_music.py; ath/phy.md §P30 = OEIS A005664;
ath/progress_20260813_1405.md S72):

  log₂(3/2) = 0.5849625007211561814537389439478165… (mpmath dps=400)
  CF       = [0; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, …]
  конвергенты cₖ = pₖ/qₖ (знаменатели A005664: 12, 41, 53, 306, 665, 15601, …):
    c₄ = 7/12 (снизу), c₅ = 24/41 (сверху), c₆ = 31/53 (снизу),
    c₇ = 179/306 (сверху), c₈ = 389/665 (снизу), c₉ = 9126/15601 (сверху),
    c₁₀ = 18641/31867 (снизу), c₁₁ = 46408/79335 (сверху),
    c₁₂ = 65049/111202 (снизу), c₁₃ = 111457/190537 (сверху),
    c₁₄ = 6195184/10590737 (снизу).

Элементарный критерий (без логарифмов), ради которого всё делается:
  p/q < log₂(3/2)  ⟺  2^(p/q) < 3/2  ⟺  2^(p+q) < 3^q,
  p/q > log₂(3/2)  ⟺  3^q < 2^(p+q).
(Формальные мосты к ℝ-логарифмам — `lower_iff_real`, `upper_iff_real`.)

БЕЗ sorry/axiom/native_decide; внешние реестры не трогаются.
-/

set_option maxHeartbeats 4000000

-- Порог безопасности вычисления степеней (по умолчанию 256): витрины доходят
-- до показателей 301994 (c₁₃ = 111457/190537); иначе norm_num отказывается
-- вычислять такие степени (`exponentiation.threshold`).
set_option exponentiation.threshold 305000

namespace CfVitrs

/-! ## §1. Подходящие дроби снизу/сверху: определение через знаки -/

/-- `Lower p q`: дробь `p/q` (`p q : ℕ`) лежит НИЖЕ `log₂(3/2)`.
Целочисленная (знаковая) форма без логарифмов: `2^(p+q) < 3^q`,
равносильная `2^(p/q) < 3/2` (мост: `lower_iff_real`). -/
def Lower (p q : ℕ) : Prop := 2 ^ (p + q) < 3 ^ q

/-- `Upper p q`: дробь `p/q` лежит ВЫШЕ `log₂(3/2)`: `3^q < 2^(p+q)`. -/
def Upper (p q : ℕ) : Prop := 3 ^ q < 2 ^ (p + q)

/-- Таблица конвергентов c₀..c₉ = (`числитель`, `знаменатель`)
(данные: `vis_ctf_music.py`, A005664; проверено mpmath dps=400). -/
def convergentsTable : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (1, 2), (3, 5), (7, 12), (24, 41), (31, 53), (179, 306),
   (389, 665), (9126, 15601)]

/-- Разложение определения: `Lower p q ⟺ 2^p · 2^q < 3^q`. -/
theorem lower_iff_mul (p q : ℕ) : Lower p q ↔ 2 ^ p * 2 ^ q < 3 ^ q := by
  unfold Lower
  rw [pow_add]

/-- Знаковая форма: `Lower p q` ⟺ разность `2^(p+q) − 3^q` отрицательна в ℤ. -/
theorem lower_iff_sign_neg (p q : ℕ) :
    Lower p q ↔ ((2 : ℤ) ^ (p + q) - (3 : ℤ) ^ q) < 0 := by
  have h : ((2 : ℤ) ^ (p + q) - (3 : ℤ) ^ q) < 0 ↔
      ((2 ^ (p + q) : ℕ) : ℤ) < ((3 ^ q : ℕ) : ℤ) := by
    rw [sub_lt_zero, Nat.cast_pow, Nat.cast_pow]
    rfl
  unfold Lower
  exact (Nat.cast_lt (α := ℤ)).symm.trans h.symm

/-- Равенство `2^(p+q) = 3^q` невозможно при `q > 0` (слева чётное, справа
нечётное) — значит, «снизу» и «сверху» исчерпывают все случаи. -/
theorem two_pow_ne_three_pow (p q : ℕ) (hq : 0 < q) : 2 ^ (p + q) ≠ 3 ^ q := by
  intro h
  have hpq : 0 < p + q := by omega
  have h2 : 2 ∣ 2 ^ (p + q) := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ p + q by omega)
  have h3 : 2 ∣ 3 ^ q := h ▸ h2
  have h23 : 2 ∣ 3 := (show Nat.Prime 2 by norm_num).dvd_of_dvd_pow h3
  exact absurd h23 (by decide)

/-- Одновременно «снизу» и «сверху» не бывает. -/
theorem not_lower_and_upper (p q : ℕ) : ¬ (Lower p q ∧ Upper p q) := by
  rintro ⟨h1, h2⟩
  exact absurd h2 (lt_asymm h1)

/-- Трихотомия (для `q > 0`): дробь либо ниже, либо выше `log₂(3/2)`. -/
theorem lower_or_upper (p q : ℕ) (hq : 0 < q) : Lower p q ∨ Upper p q := by
  rcases lt_trichotomy (2 ^ (p + q)) (3 ^ q) with h | h | h
  · exact Or.inl h
  · exact absurd h (two_pow_ne_three_pow p q hq)
  · exact Or.inr h

/-- Отрицание знака: для `q > 0` «снизу» ⟺ НЕ «сверху» (равенство невозможно,
`two_pow_ne_three_pow`). -/
theorem lower_iff_not_upper (p q : ℕ) (hq : 0 < q) : Lower p q ↔ ¬ Upper p q := by
  constructor
  · exact fun hl hu => not_lower_and_upper p q ⟨hl, hu⟩
  · intro hnu
    rcases lower_or_upper p q hq with hl | hu
    · exact hl
    · exact absurd hu hnu

/-- Инвариантность дроби: `p/q = (p·m)/(q·m)` — знак приближения не меняется
(при `m > 0`). -/
theorem lower_mul_iff (p q m : ℕ) (hm : 0 < m) :
    Lower (p * m) (q * m) ↔ Lower p q := by
  unfold Lower
  rw [show p * m + q * m = (p + q) * m by ring, pow_mul, pow_mul,
    pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by omega : m ≠ 0)]

/-- МОСТ К ВЕЩЕСТВЕННОМУ ОПРЕДЕЛЕНИЮ (для `q > 0`):
`Lower p q` ⟺ `p/q < log₂(3/2) = log(3/2)/log 2`. -/
theorem lower_iff_real (p q : ℕ) (hq : 0 < q) :
    Lower p q ↔ (p : ℝ) / q < Real.log (3 / 2) / Real.log 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hdiv : (p : ℝ) / q < (Real.log 3 - Real.log 2) / Real.log 2 ↔
      (p : ℝ) * Real.log 2 < (Real.log 3 - Real.log 2) * (q : ℝ) :=
    div_lt_div_iff₀ hqR hlog2
  unfold Lower
  rw [hlog32, hdiv]
  constructor
  · intro h
    have h2 : (2 : ℝ) ^ (p + q) < (3 : ℝ) ^ q := by exact_mod_cast h
    have h3 : Real.log ((2 : ℝ) ^ (p + q)) < Real.log ((3 : ℝ) ^ q) :=
      (Real.log_lt_log_iff (show (0 : ℝ) < (2 : ℝ) ^ (p + q) by positivity)
        (show (0 : ℝ) < (3 : ℝ) ^ q by positivity)).mpr h2
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    nlinarith
  · intro h
    have h2 : ((p : ℝ) + q) * Real.log 2 < (q : ℝ) * Real.log 3 := by nlinarith
    have h3 : Real.log ((2 : ℝ) ^ (p + q)) < Real.log ((3 : ℝ) ^ q) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    have h4 : (2 : ℝ) ^ (p + q) < (3 : ℝ) ^ q :=
      (Real.log_lt_log_iff (show (0 : ℝ) < (2 : ℝ) ^ (p + q) by positivity)
        (show (0 : ℝ) < (3 : ℝ) ^ q by positivity)).mp h3
    exact_mod_cast h4

/-- МОСТ К ВЕЩЕСТВЕННОМУ ОПРЕДЕЛЕНИЮ (для `q > 0`):
`Upper p q` ⟺ `log₂(3/2) < p/q`. -/
theorem upper_iff_real (p q : ℕ) (hq : 0 < q) :
    Upper p q ↔ Real.log (3 / 2) / Real.log 2 < (p : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hdiv : (Real.log 3 - Real.log 2) / Real.log 2 < (p : ℝ) / q ↔
      (Real.log 3 - Real.log 2) * (q : ℝ) < (p : ℝ) * Real.log 2 :=
    div_lt_div_iff₀ hlog2 hqR
  unfold Upper
  rw [hlog32, hdiv]
  constructor
  · intro h
    have h2 : (3 : ℝ) ^ q < (2 : ℝ) ^ (p + q) := by exact_mod_cast h
    have h3 : Real.log ((3 : ℝ) ^ q) < Real.log ((2 : ℝ) ^ (p + q)) :=
      (Real.log_lt_log_iff (show (0 : ℝ) < (3 : ℝ) ^ q by positivity)
        (show (0 : ℝ) < (2 : ℝ) ^ (p + q) by positivity)).mpr h2
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    nlinarith
  · intro h
    have h2 : (q : ℝ) * Real.log 3 < ((p : ℝ) + q) * Real.log 2 := by nlinarith
    have h3 : Real.log ((3 : ℝ) ^ q) < Real.log ((2 : ℝ) ^ (p + q)) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    have h4 : (3 : ℝ) ^ q < (2 : ℝ) ^ (p + q) :=
      (Real.log_lt_log_iff (show (0 : ℝ) < (3 : ℝ) ^ q by positivity)
        (show (0 : ℝ) < (2 : ℝ) ^ (p + q) by positivity)).mp h3
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    exact h4

/-! ## §2. Витрины: конвергенты c₄..c₉ -/

/-- ВИТРИНА 12 (c₄ = 7/12, СНИЗУ): `3¹² > 2¹⁹` — пифагорейская комма
положительна; переиспользовано из `RotaMusic.comma_pos`. -/
theorem vitrine_12 : Lower 7 12 := RotaMusic.comma_pos

/-- Прямая целочисленная форма витрины 12: `2¹⁹ < 3¹²`. -/
theorem vitrine_12_int : 2 ^ 19 < 3 ^ 12 := RotaMusic.comma_pos

/-- ВИТРИНА 41 (c₅ = 24/41, СВЕРХУ): `3⁴¹ < 2⁶⁵` (65 = 24 + 41). -/
theorem vitrine_41 : Upper 24 41 := by norm_num [Upper]

/-- Прямая целочисленная форма витрины 41: `3⁴¹ < 2⁶⁵`. -/
theorem vitrine_41_int : 3 ^ 41 < 2 ^ 65 := by norm_num

/-- ВИТРИНА 53 (c₆ = 31/53, СНИЗУ): `3⁵³ > 2⁸⁴` (84 = 31 + 53). -/
theorem vitrine_53 : Lower 31 53 := by norm_num [Lower]

/-- Прямая целочисленная форма витрины 53: `2⁸⁴ < 3⁵³`. -/
theorem vitrine_53_int : 2 ^ 84 < 3 ^ 53 := by norm_num

/-- ВИТРИНА 306 (c₇ = 179/306, СВЕРХУ): `3³⁰⁶ < 2⁴⁸⁵` (485 = 179 + 306). -/
theorem vitrine_306 : Upper 179 306 := by norm_num [Upper]

/-- Прямая целочисленная форма витрины 306: `3³⁰⁶ < 2⁴⁸⁵`. -/
theorem vitrine_306_int : 3 ^ 306 < 2 ^ 485 := by norm_num

/-- ВИТРИНА 665 (c₈ = 389/665, СНИЗУ): `3⁶⁶⁵ > 2¹⁰⁵⁴` (1054 = 389 + 665). -/
theorem vitrine_665 : Lower 389 665 := by norm_num [Lower]

/-- Прямая целочисленная форма витрины 665: `2¹⁰⁵⁴ < 3⁶⁶⁵`. -/
theorem vitrine_665_int : 2 ^ 1054 < 3 ^ 665 := by norm_num

/-- ВИТРИНА 15601 (c₉ = 9126/15601, СВЕРХУ): `3¹⁵⁶⁰¹ < 2²⁴⁷²⁷`
(24727 = 9126 + 15601; 9126 = 23·389 + 179, 15601 = 23·665 + 306). -/
theorem vitrine_15601 : Upper 9126 15601 := by norm_num [Upper]

/-- Прямая целочисленная форма витрины 15601: `3¹⁵⁶⁰¹ < 2²⁴⁷²⁷`. -/
theorem vitrine_15601_int : 3 ^ 15601 < 2 ^ 24727 := by norm_num

/-! ### §2.1 Музыкальные формы (квинты против октав) -/

/-- 7 октав < 12 квинт — комма > 1 (уже в `rota_music`). -/
theorem music_12 : (2 : ℚ) ^ 7 < ((3 : ℚ) / 2) ^ 12 :=
  RotaMusic.twelve_fifths_gt_seven_octaves

/-- 41 квинта < 24 октавы (квинта ниже 24/41 октавы) — сводится к `vitrine_41_int`. -/
theorem music_41 : ((3 : ℚ) / 2) ^ 41 < (2 : ℚ) ^ 24 := by
  rw [div_pow, div_lt_iff₀ (by positivity), ← pow_add]
  show (3 : ℚ) ^ 41 < (2 : ℚ) ^ 65
  exact_mod_cast vitrine_41_int

/-- 53 квинты > 31 октавы — сводится к `vitrine_53_int`. -/
theorem music_53 : (2 : ℚ) ^ 31 < ((3 : ℚ) / 2) ^ 53 := by
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add]
  show (2 : ℚ) ^ 84 < (3 : ℚ) ^ 53
  exact_mod_cast vitrine_53_int

/-- 306 квинт < 179 октав — сводится к `vitrine_306_int`. -/
theorem music_306 : ((3 : ℚ) / 2) ^ 306 < (2 : ℚ) ^ 179 := by
  rw [div_pow, div_lt_iff₀ (by positivity), ← pow_add]
  show (3 : ℚ) ^ 306 < (2 : ℚ) ^ 485
  exact_mod_cast vitrine_306_int

/-- 665 квинт > 389 октав — сводится к `vitrine_665_int`. -/
theorem music_665 : (2 : ℚ) ^ 389 < ((3 : ℚ) / 2) ^ 665 := by
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add]
  show (2 : ℚ) ^ 1054 < (3 : ℚ) ^ 665
  exact_mod_cast vitrine_665_int

/-! ### §2.2 Вещественные (логарифмические) формы витрин — через мосты §1 -/

/-- `7/12 < log₂(3/2)` (следствие `vitrine_12` и моста `lower_iff_real`). -/
theorem vitrine_12_real : (7 : ℝ) / 12 < Real.log (3 / 2) / Real.log 2 :=
  (lower_iff_real 7 12 (by norm_num)).mp vitrine_12

/-- `24/41 > log₂(3/2)` (следствие `vitrine_41` и моста `upper_iff_real`). -/
theorem vitrine_41_real : Real.log (3 / 2) / Real.log 2 < (24 : ℝ) / 41 :=
  (upper_iff_real 24 41 (by norm_num)).mp vitrine_41

/-- `31/53 < log₂(3/2)` (следствие `vitrine_53` и моста `lower_iff_real`). -/
theorem vitrine_53_real : (31 : ℝ) / 53 < Real.log (3 / 2) / Real.log 2 :=
  (lower_iff_real 31 53 (by norm_num)).mp vitrine_53

/-- `179/306 > log₂(3/2)` (следствие `vitrine_306` и моста `upper_iff_real`). -/
theorem vitrine_306_real : Real.log (3 / 2) / Real.log 2 < (179 : ℝ) / 306 :=
  (upper_iff_real 179 306 (by norm_num)).mp vitrine_306

/-- `389/665 < log₂(3/2)` (следствие `vitrine_665` и моста `lower_iff_real`). -/
theorem vitrine_665_real : (389 : ℝ) / 665 < Real.log (3 / 2) / Real.log 2 :=
  (lower_iff_real 389 665 (by norm_num)).mp vitrine_665

/-- `9126/15601 > log₂(3/2)` (следствие `vitrine_15601` и моста `upper_iff_real`). -/
theorem vitrine_15601_real : Real.log (3 / 2) / Real.log 2 < (9126 : ℝ) / 15601 :=
  (upper_iff_real 9126 15601 (by norm_num)).mp vitrine_15601

/-- 15601 квинт < 9126 октав — сводится к `vitrine_15601_int`. -/
theorem music_15601 : ((3 : ℚ) / 2) ^ 15601 < (2 : ℚ) ^ 9126 := by
  rw [div_pow, div_lt_iff₀ (by positivity), ← pow_add]
  show (3 : ℚ) ^ 15601 < (2 : ℚ) ^ 24727
  exact_mod_cast vitrine_15601_int

/-! ### §2.3 Следующие конвергенты c₁₀..c₁₃ (порог `exponentiation.threshold` поднят) -/

/-- c₁₀ = 18641/31867 (СНИЗУ): `2⁵⁰⁵⁰⁸ < 3³¹⁸⁶⁷` (50508 = 18641 + 31867). -/
theorem vitrine_31867 : Lower 18641 31867 := by norm_num [Lower]

/-- Прямая форма: `2⁵⁰⁵⁰⁸ < 3³¹⁸⁶⁷`. -/
theorem vitrine_31867_int : 2 ^ 50508 < 3 ^ 31867 := vitrine_31867

/-- c₁₁ = 46408/79335 (СВЕРХУ): `3⁷⁹³³⁵ < 2¹²⁵⁷⁴³` (125743 = 46408 + 79335). -/
theorem vitrine_79335 : Upper 46408 79335 := by norm_num [Upper]

/-- Прямая форма: `3⁷⁹³³⁵ < 2¹²⁵⁷⁴³`. -/
theorem vitrine_79335_int : 3 ^ 79335 < 2 ^ 125743 := vitrine_79335

/-- c₁₂ = 65049/111202 (СНИЗУ): `2¹⁷⁶²⁵¹ < 3¹¹¹²⁰²` (176251 = 65049 + 111202). -/
theorem vitrine_111202 : Lower 65049 111202 := by norm_num [Lower]

/-- Прямая форма: `2¹⁷⁶²⁵¹ < 3¹¹¹²⁰²`. -/
theorem vitrine_111202_int : 2 ^ 176251 < 3 ^ 111202 := vitrine_111202

/-- c₁₃ = 111457/190537 (СВЕРХУ): `3¹⁹⁰⁵³⁷ < 2³⁰¹⁹⁹⁴` (301994 = 111457 + 190537);
190537 — знаменатель конвергента из S72 (n-th reptend, full-reptend семейство). -/
theorem vitrine_190537 : Upper 111457 190537 := by norm_num [Upper]

/-- Прямая форма: `3¹⁹⁰⁵³⁷ < 2³⁰¹⁹⁹⁴`. -/
theorem vitrine_190537_int : 3 ^ 190537 < 2 ^ 301994 := vitrine_190537

/-- `18641/31867 < log₂(3/2)`. -/
theorem vitrine_31867_real : (18641 : ℝ) / 31867 < Real.log (3 / 2) / Real.log 2 :=
  (lower_iff_real 18641 31867 (by norm_num)).mp vitrine_31867

/-- `46408/79335 > log₂(3/2)`. -/
theorem vitrine_79335_real : Real.log (3 / 2) / Real.log 2 < (46408 : ℝ) / 79335 :=
  (upper_iff_real 46408 79335 (by norm_num)).mp vitrine_79335

/-- `65049/111202 < log₂(3/2)`. -/
theorem vitrine_111202_real : (65049 : ℝ) / 111202 < Real.log (3 / 2) / Real.log 2 :=
  (lower_iff_real 65049 111202 (by norm_num)).mp vitrine_111202

/-- `111457/190537 > log₂(3/2)`. -/
theorem vitrine_190537_real : Real.log (3 / 2) / Real.log 2 < (111457 : ℝ) / 190537 :=
  (upper_iff_real 111457 190537 (by norm_num)).mp vitrine_190537

/-- 31867 квинт > 18641 октавы — сводится к `vitrine_31867_int`. -/
theorem music_31867 : (2 : ℚ) ^ 18641 < ((3 : ℚ) / 2) ^ 31867 := by
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add]
  show (2 : ℚ) ^ 50508 < (3 : ℚ) ^ 31867
  exact_mod_cast vitrine_31867_int

/-- 79335 квинт < 46408 октав — сводится к `vitrine_79335_int`. -/
theorem music_79335 : ((3 : ℚ) / 2) ^ 79335 < (2 : ℚ) ^ 46408 := by
  rw [div_pow, div_lt_iff₀ (by positivity), ← pow_add]
  show (3 : ℚ) ^ 79335 < (2 : ℚ) ^ 125743
  exact_mod_cast vitrine_79335_int

/-- 111202 квинты > 65049 октав — сводится к `vitrine_111202_int`. -/
theorem music_111202 : (2 : ℚ) ^ 65049 < ((3 : ℚ) / 2) ^ 111202 := by
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_add]
  show (2 : ℚ) ^ 176251 < (3 : ℚ) ^ 111202
  exact_mod_cast vitrine_111202_int

/-- 190537 квинт < 111457 октав — сводится к `vitrine_190537_int`. -/
theorem music_190537 : ((3 : ℚ) / 2) ^ 190537 < (2 : ℚ) ^ 111457 := by
  rw [div_pow, div_lt_iff₀ (by positivity), ← pow_add]
  show (3 : ℚ) ^ 190537 < (2 : ℚ) ^ 301994
  exact_mod_cast vitrine_190537_int

/-! ## §3. Рекурсия и чередование знаков (числовая таблица) -/

/-- Шаг к c₅ = 24/41 (неполное частное a₅ = 3):
c₅ = 3·c₄ + c₃, т.е. 24 = 3·7 + 3, 41 = 3·12 + 5. -/
theorem rec_41 : (24 : ℕ) = 3 * 7 + 3 ∧ (41 : ℕ) = 3 * 12 + 5 := by norm_num

/-- Шаг к c₆ = 31/53 (a₆ = 1): 31 = 1·24 + 7, 53 = 1·41 + 12. -/
theorem rec_53 : (31 : ℕ) = 1 * 24 + 7 ∧ (53 : ℕ) = 1 * 41 + 12 := by norm_num

/-- Шаг к c₇ = 179/306 (a₇ = 5): 179 = 5·31 + 24, 306 = 5·53 + 41. -/
theorem rec_306 : (179 : ℕ) = 5 * 31 + 24 ∧ (306 : ℕ) = 5 * 53 + 41 := by norm_num

/-- Шаг к c₈ = 389/665 (a₈ = 2): 389 = 2·179 + 31, 665 = 2·306 + 53. -/
theorem rec_665 : (389 : ℕ) = 2 * 179 + 31 ∧ (665 : ℕ) = 2 * 306 + 53 := by norm_num

/-- Шаг к c₉ = 9126/15601 (a₉ = 23): 9126 = 23·389 + 179, 15601 = 23·665 + 306. -/
theorem rec_15601 : (9126 : ℕ) = 23 * 389 + 179 ∧ (15601 : ℕ) = 23 * 665 + 306 := by
  norm_num

/-- Шаг к c₁₀ = 18641/31867 (a₁₀ = 2): 18641 = 2·9126 + 389, 31867 = 2·15601 + 665. -/
theorem rec_31867 : (18641 : ℕ) = 2 * 9126 + 389 ∧ (31867 : ℕ) = 2 * 15601 + 665 := by
  norm_num

/-- Шаг к c₁₁ = 46408/79335 (a₁₁ = 2): 46408 = 2·18641 + 9126, 79335 = 2·31867 + 15601. -/
theorem rec_79335 : (46408 : ℕ) = 2 * 18641 + 9126 ∧ (79335 : ℕ) = 2 * 31867 + 15601 := by
  norm_num

/-- Шаг к c₁₂ = 65049/111202 (a₁₂ = 1): 65049 = 46408 + 18641, 111202 = 79335 + 31867. -/
theorem rec_111202 : (65049 : ℕ) = 46408 + 18641 ∧ (111202 : ℕ) = 79335 + 31867 := by
  norm_num

/-- Шаг к c₁₃ = 111457/190537 (a₁₃ = 1): 111457 = 65049 + 46408, 190537 = 111202 + 79335. -/
theorem rec_190537 : (111457 : ℕ) = 65049 + 46408 ∧ (190537 : ℕ) = 111202 + 79335 := by
  norm_num

/-- УНИМОДУЛЯРНОСТЬ (детерминанты ±1, знак чередуется) — причина того, что
конвергенты идут «снизу/сверху/снизу/…»: pₖqₖ₊₁ − pₖ₊₁qₖ = ±1. -/
theorem conv_det :
    ((7 : ℤ) * 41 - 24 * 12 = -1) ∧
    ((24 : ℤ) * 53 - 31 * 41 = 1) ∧
    ((31 : ℤ) * 306 - 179 * 53 = -1) ∧
    ((179 : ℤ) * 665 - 389 * 306 = 1) ∧
    ((389 : ℤ) * 15601 - 9126 * 665 = -1) ∧
    ((9126 : ℤ) * 31867 - 18641 * 15601 = 1) ∧
    ((18641 : ℤ) * 79335 - 46408 * 31867 = -1) ∧
    ((46408 : ℤ) * 111202 - 65049 * 79335 = 1) ∧
    ((65049 : ℤ) * 190537 - 111457 * 111202 = -1) := by
  norm_num

/-- ЧЕРЕДОВАНИЕ (снимок c₄..c₉): снизу, сверху, снизу, сверху, снизу, сверху. -/
theorem vitrine_chain :
    Lower 7 12 ∧ Upper 24 41 ∧ Lower 31 53 ∧ Upper 179 306 ∧ Lower 389 665 ∧
      Upper 9126 15601 :=
  ⟨vitrine_12, vitrine_41, vitrine_53, vitrine_306, vitrine_665, vitrine_15601⟩

/-! ## §4. Что покрыто, а что велико (отчётность)

Список знаменателей конвергентов (A005664 / S72):
`12, 41, 53, 306, 665, 15601, 31867, …, 190537, 10590737, …`.

ПОКРЫТО целочисленными витринами §2 (norm_num, без логов):
  * 12   (c₄ = 7/12):        `3¹² > 2¹⁹`     — `vitrine_12`;
  * 41   (c₅ = 24/41):       `3⁴¹ < 2⁶⁵`     — `vitrine_41`;
  * 53   (c₆ = 31/53):       `3⁵³ > 2⁸⁴`     — `vitrine_53`;
  * 306  (c₇ = 179/306):     `3³⁰⁶ < 2⁴⁸⁵`   — `vitrine_306`;
  * 665  (c₈ = 389/665):     `3⁶⁶⁵ > 2¹⁰⁵⁴`  — `vitrine_665`;
  * 15601 (c₉ = 9126/15601): `3¹⁵⁶⁰¹ < 2²⁴⁷²⁷` — `vitrine_15601`;
  * 31867 (c₁₀ = 18641/31867):   `2⁵⁰⁵⁰⁸ < 3³¹⁸⁶⁷`     — `vitrine_31867`;
  * 79335 (c₁₁ = 46408/79335):   `3⁷⁹³³⁵ < 2¹²⁵⁷⁴³`    — `vitrine_79335`;
  * 111202 (c₁₂ = 65049/111202): `2¹⁷⁶²⁵¹ < 3¹¹¹²⁰²`   — `vitrine_111202`;
  * 190537 (c₁₃ = 111457/190537): `3¹⁹⁰⁵³⁷ < 2³⁰¹⁹⁹⁴`  — `vitrine_190537`.

ВЕЛИКО (вне разумного norm_num/памяти):
  * c₁₄ = 6195184/10590737: `3¹⁰⁵⁹⁰⁷³⁷` против `2¹⁶⁷⁸⁵⁹²¹` (~5 млн цифр; 10590737 —
    «full-reptend» знаменатель из S72, но число класса 10590737-EDO вне разумного
    времени вычисления).

Техническое замечание. Экспоненты > 256 norm_num отказывается вычислять
(опция `exponentiation.threshold`, по умолчанию 256); в этом файле порог
поднят глобально до 305000 (покрывает все витрины включительно до c₁₃).

Замечание. Теория цепных дробей (свойство наилучшего приближения, связь
конвергентов с подходящими дробями) не формализуется здесь: витрины —
числовые тождества-неравенства, а не общая теория. -/

end CfVitrs
