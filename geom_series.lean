import Mathlib

-- ============================================================
-- geom_series.lean — ГЕОМЕТРИЧЕСКИЕ И «ЭКСПОНЕНЦИАЛЬНЫЕ» РЯДЫ
-- (статья «On full reptend prime and cyclic numbers», §5 и §6;
--  mathlib @5aedf732, Lean 4.34.0-rc2).
--
-- §5 «Geometric series»: если b^L = P·a + r (a = b^L / P, r = b^L % P)
-- и b^L > P, то в ℚ
--     1/P = Σ_{n≥0} a·r^n / (b^L)^{n+1}.
-- (Доказательство: ряд геометрический со знаменателем r/b^L < 1,
--  сумма = (a/b^L)/(1 − r/b^L) = a/(b^L − r) = a/(P·a) = 1/P.)
--
-- §6 «Exponential series»: для b ≥ 2, p ≥ 1, p < b²
--   exp_series_closed:
--     Σ_{n≥0} p^{⌊n/2⌋ + 2·(n mod 2)} / b^{n+1} = (b + p²)/(b² − p);
--   exp_series_closed_alt:
--     Σ_{n≥0} (2·(n mod 2) − 1)·p^{⌊n/2⌋ + 2·(n mod 2)} / b^{n+1}
--       = (p² − b)/(b² − p).
-- Разбиение на чётные n = 2m (экспонента m) и нечётные n = 2m+1
-- (экспонента m+2) сводит обе суммы к двум геометрическим прогрессиям
-- со знаменателем p/b² < 1.  Контроль: b = 10, p = 2 даёт 14/98 = 1/7.
--
-- ЧТО В ФАЙЛЕ (все доказательства завершены, без запрещённых конструкций):
--   • hasSum_geom_series — §5;
--   • exp_series_closed, exp_series_closed_alt — §6;
--   • вспомогательные леммы о нормах и одночленах (private).
-- ============================================================

namespace GeomSeries

-- ============================================================
-- §0. Вспомогательные леммы
-- ============================================================

/-- Норма рационального r/B (натуральные 0 < B, r < B) меньше 1:
‖r/B‖ = (r : ℝ)/(B : ℝ) < 1. -/
private lemma norm_rat_div_lt_one {r B : ℕ} (hB : 0 < B) (hr : r < B) :
    ‖(r : ℚ) / (B : ℚ)‖ < 1 := by
  have hBℝ : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rw [← Rat.norm_cast_real, Real.norm_eq_abs]
  push_cast
  rw [abs_of_nonneg (div_nonneg (by positivity) hBℝ.le), div_lt_one hBℝ]
  exact_mod_cast hr

/-- Одночлен чётного индекса n = 2k:
p^{k} / b^{2k+1} = (1/b)·(p/b²)^k. -/
private lemma term_even (b p k : ℕ) (hb : (b : ℚ) ≠ 0) :
    (p : ℚ) ^ (2 * k / 2 + 2 * ((2 * k) % 2)) / (b : ℚ) ^ (2 * k + 1)
      = (1 / (b : ℚ)) * ((p : ℚ) / (b : ℚ) ^ 2) ^ k := by
  have hdiv : 2 * k / 2 = k := by omega
  have hmod : 2 * k % 2 = 0 := by omega
  rw [hdiv, hmod]
  simp only [mul_zero, add_zero]
  rw [div_pow, ← pow_mul, pow_succ']
  have hpow : (b : ℚ) ^ (2 * k) ≠ 0 := by positivity
  field_simp [hb, hpow]
  try ring

/-- Одночлен нечётного индекса n = 2k+1:
p^{k+2} / b^{2k+2} = (p²/b²)·(p/b²)^k. -/
private lemma term_odd (b p k : ℕ) (hb : (b : ℚ) ≠ 0) :
    (p : ℚ) ^ ((2 * k + 1) / 2 + 2 * ((2 * k + 1) % 2)) / (b : ℚ) ^ (2 * k + 1 + 1)
      = ((p : ℚ) ^ 2 / (b : ℚ) ^ 2) * ((p : ℚ) / (b : ℚ) ^ 2) ^ k := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]
  norm_num
  have hexp : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [hexp, pow_add, pow_add, div_pow, ← pow_mul]
  have hb2 : (b : ℚ) ^ 2 ≠ 0 := by positivity
  have hpow : (b : ℚ) ^ (2 * k) ≠ 0 := by positivity
  field_simp [hb, hb2, hpow]
  try ring

/-- Коэффициент (2·(n mod 2) − 1) при чётном n = 2k равен −1. -/
private lemma alt_coeff_even (k : ℕ) :
    (((2 * ((2 * k) % 2) : ℕ) : ℚ) - 1) = -1 := by
  have hmod : (2 * k) % 2 = 0 := by omega
  rw [hmod]
  norm_num

/-- Коэффициент (2·(n mod 2) − 1) при нечётном n = 2k+1 равен +1. -/
private lemma alt_coeff_odd (k : ℕ) :
    (((2 * ((2 * k + 1) % 2) : ℕ) : ℚ) - 1) = 1 := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  rw [hmod]
  norm_num

-- ============================================================
-- §5. Геометрический ряд для 1/P
-- ============================================================

/-- §5: если P ≥ 1, b ≥ 2, L ≥ 1, b^L = P·a + r (a = b^L / P,
r = b^L % P) и b^L > P, то
    1/P = Σ_{n=0}^∞ a·r^n / (b^L)^{n+1}   (в ℚ). -/
theorem hasSum_geom_series {P b L a r : ℕ} (hP : 1 ≤ P) (hb : 2 ≤ b) (_hL : 1 ≤ L)
    (ha : a = b ^ L / P) (hr : r = b ^ L % P) (hgt : P < b ^ L) :
    HasSum (fun n : ℕ => (a : ℚ) * (r : ℚ) ^ n / ((b ^ L : ℕ) : ℚ) ^ (n + 1))
      (1 / (P : ℚ)) := by
  have hPpos : 0 < P := by omega
  have hBpos : 0 < b ^ L := pow_pos (by omega : 0 < b) L
  -- b^L = P·a + r
  have hBL : b ^ L = P * a + r := by
    have hdm := Nat.div_add_mod (b ^ L) P
    rw [ha, hr]
    exact hdm.symm
  -- r < P < b^L
  have hrP : r < P := by
    rw [hr]
    exact Nat.mod_lt _ hPpos
  -- a ≠ 0 (иначе b^L = r < P < b^L)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_add] at hBL
    omega
  -- обозначим B = b^L (в ℚ)
  set B : ℚ := ((b ^ L : ℕ) : ℚ) with hBdef
  have hBq : 0 < B := by
    rw [hBdef]
    exact_mod_cast hBpos
  have hBexpr : B = (P : ℚ) * (a : ℚ) + (r : ℚ) := by
    rw [hBdef]
    exact_mod_cast hBL
  -- знаменатель геометрической прогрессии ξ = r/B лежит в (-1, 1)
  have hξ : ‖(r : ℚ) / B‖ < 1 := by
    rw [hBdef]
    exact norm_rat_div_lt_one hBpos (by omega : r < b ^ L)
  have hgeom := hasSum_geometric_of_norm_lt_one (ξ := (r : ℚ) / B) hξ
  have hsum := hgeom.mul_left ((a : ℚ) / B)
  -- равенство членов ряда
  have hfun : (fun n : ℕ => ((a : ℚ) / B) * ((r : ℚ) / B) ^ n)
      = (fun n : ℕ => (a : ℚ) * (r : ℚ) ^ n / B ^ (n + 1)) := by
    funext n
    rw [div_pow, pow_succ']
    have hBn : B ^ n ≠ 0 := pow_ne_zero n hBq.ne'
    field_simp [hBq.ne', hBn]
    try ring
  -- предел: (a/B)·(1 − r/B)^{-1} = 1/P
  have hlim : ((a : ℚ) / B) * (1 - (r : ℚ) / B)⁻¹ = 1 / (P : ℚ) := by
    rw [hBexpr]
    have hPq : (P : ℚ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
    have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
    have hBne : (P : ℚ) * (a : ℚ) + (r : ℚ) ≠ 0 := by
      rw [← hBexpr]
      exact hBq.ne'
    field_simp [hPq, haq, hBne]
    try ring
  rw [hfun, hlim] at hsum
  exact hsum

-- ============================================================
-- §6. «Экспоненциальные» ряды
-- ============================================================

/-- §6: для b ≥ 2, p ≥ 1, p < b²
    Σ_{n≥0} p^{⌊n/2⌋ + 2·(n mod 2)} / b^{n+1} = (b + p²)/(b² − p). -/
theorem exp_series_closed {b p : ℕ} (hb : 2 ≤ b) (_hp : 1 ≤ p) (hbp : p < b ^ 2) :
    HasSum (fun n : ℕ =>
        (p : ℚ) ^ (n / 2 + 2 * (n % 2)) / (b : ℚ) ^ (n + 1))
      (((b : ℚ) + (p : ℚ) ^ 2) / ((b : ℚ) ^ 2 - (p : ℚ))) := by
  have hb0 : 0 < b := by omega
  have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb0
  have hbq : (b : ℚ) ≠ 0 := hbpos.ne'
  -- ξ = p/b² ∈ (-1, 1)
  have hξ : ‖(p : ℚ) / (b : ℚ) ^ 2‖ < 1 := by
    have h := norm_rat_div_lt_one (r := p) (B := b ^ 2) (by positivity) hbp
    simpa using h
  have hgeom := hasSum_geometric_of_norm_lt_one
    (ξ := (p : ℚ) / (b : ℚ) ^ 2) hξ
  -- чётные члены
  have heven : HasSum (fun k : ℕ =>
      (p : ℚ) ^ (2 * k / 2 + 2 * ((2 * k) % 2)) / (b : ℚ) ^ (2 * k + 1))
      ((1 / (b : ℚ)) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹) := by
    have hm := hgeom.mul_left (1 / (b : ℚ))
    have hfun : (fun k : ℕ => (1 / (b : ℚ)) * ((p : ℚ) / (b : ℚ) ^ 2) ^ k)
        = (fun k : ℕ =>
          (p : ℚ) ^ (2 * k / 2 + 2 * ((2 * k) % 2)) / (b : ℚ) ^ (2 * k + 1)) := by
      funext k
      exact (term_even b p k hbq).symm
    rw [hfun] at hm
    exact hm
  -- нечётные члены
  have hodd : HasSum (fun k : ℕ =>
      (p : ℚ) ^ ((2 * k + 1) / 2 + 2 * ((2 * k + 1) % 2)) / (b : ℚ) ^ (2 * k + 1 + 1))
      (((p : ℚ) ^ 2 / (b : ℚ) ^ 2) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹) := by
    have hm := hgeom.mul_left ((p : ℚ) ^ 2 / (b : ℚ) ^ 2)
    have hfun : (fun k : ℕ => ((p : ℚ) ^ 2 / (b : ℚ) ^ 2) *
          ((p : ℚ) / (b : ℚ) ^ 2) ^ k)
        = (fun k : ℕ =>
          (p : ℚ) ^ ((2 * k + 1) / 2 + 2 * ((2 * k + 1) % 2)) /
            (b : ℚ) ^ (2 * k + 1 + 1)) := by
      funext k
      exact (term_odd b p k hbq).symm
    rw [hfun] at hm
    exact hm
  have htotal := HasSum.even_add_odd
    (f := fun n : ℕ => (p : ℚ) ^ (n / 2 + 2 * (n % 2)) / (b : ℚ) ^ (n + 1))
    heven hodd
  have hval : (1 / (b : ℚ)) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹
      + ((p : ℚ) ^ 2 / (b : ℚ) ^ 2) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹
      = ((b : ℚ) + (p : ℚ) ^ 2) / ((b : ℚ) ^ 2 - (p : ℚ)) := by
    have hb2 : (b : ℚ) ^ 2 ≠ 0 := by positivity
    have hdiff : (b : ℚ) ^ 2 - (p : ℚ) ≠ 0 := by
      have hpq : (p : ℚ) < (b : ℚ) ^ 2 := by exact_mod_cast hbp
      have hb2pos : (0 : ℚ) < (b : ℚ) ^ 2 := by positivity
      linarith
    field_simp [hbq, hb2, hdiff]
    try ring
  rwa [hval] at htotal

/-- §6 (знакопеременный вариант): для b ≥ 2, p ≥ 1, p < b²
    Σ_{n≥0} (2·(n mod 2) − 1)·p^{⌊n/2⌋ + 2·(n mod 2)} / b^{n+1}
      = (p² − b)/(b² − p). -/
theorem exp_series_closed_alt {b p : ℕ} (hb : 2 ≤ b) (_hp : 1 ≤ p) (hbp : p < b ^ 2) :
    HasSum (fun n : ℕ =>
        (((2 * (n % 2) : ℕ) : ℚ) - 1) * (p : ℚ) ^ (n / 2 + 2 * (n % 2)) /
          (b : ℚ) ^ (n + 1))
      (((p : ℚ) ^ 2 - (b : ℚ)) / ((b : ℚ) ^ 2 - (p : ℚ))) := by
  have hb0 : 0 < b := by omega
  have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb0
  have hbq : (b : ℚ) ≠ 0 := hbpos.ne'
  have hξ : ‖(p : ℚ) / (b : ℚ) ^ 2‖ < 1 := by
    have h := norm_rat_div_lt_one (r := p) (B := b ^ 2) (by positivity) hbp
    simpa using h
  have hgeom := hasSum_geometric_of_norm_lt_one
    (ξ := (p : ℚ) / (b : ℚ) ^ 2) hξ
  -- чётные члены (коэффициент −1)
  have heven : HasSum (fun k : ℕ =>
      (((2 * ((2 * k) % 2) : ℕ) : ℚ) - 1) *
        (p : ℚ) ^ (2 * k / 2 + 2 * ((2 * k) % 2)) / (b : ℚ) ^ (2 * k + 1))
      ((-(1 / (b : ℚ))) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹) := by
    have hm := hgeom.mul_left (-(1 / (b : ℚ)))
    have hfun : (fun k : ℕ => (-(1 / (b : ℚ))) * ((p : ℚ) / (b : ℚ) ^ 2) ^ k)
        = (fun k : ℕ =>
          (((2 * ((2 * k) % 2) : ℕ) : ℚ) - 1) *
            (p : ℚ) ^ (2 * k / 2 + 2 * ((2 * k) % 2)) / (b : ℚ) ^ (2 * k + 1)) := by
      funext k
      rw [alt_coeff_even k]
      have ht := term_even b p k hbq
      calc (-(1 / (b : ℚ))) * ((p : ℚ) / (b : ℚ) ^ 2) ^ k
          = -((1 / (b : ℚ)) * ((p : ℚ) / (b : ℚ) ^ 2) ^ k) := by ring
        _ = -((p : ℚ) ^ (2 * k / 2 + 2 * ((2 * k) % 2)) / (b : ℚ) ^ (2 * k + 1)) := by
              rw [ht]
        _ = (-1) * (p : ℚ) ^ (2 * k / 2 + 2 * ((2 * k) % 2)) /
              (b : ℚ) ^ (2 * k + 1) := by ring
    rw [hfun] at hm
    exact hm
  -- нечётные члены (коэффициент +1)
  have hodd : HasSum (fun k : ℕ =>
      (((2 * ((2 * k + 1) % 2) : ℕ) : ℚ) - 1) *
        (p : ℚ) ^ ((2 * k + 1) / 2 + 2 * ((2 * k + 1) % 2)) /
          (b : ℚ) ^ (2 * k + 1 + 1))
      (((p : ℚ) ^ 2 / (b : ℚ) ^ 2) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹) := by
    have hm := hgeom.mul_left ((p : ℚ) ^ 2 / (b : ℚ) ^ 2)
    have hfun : (fun k : ℕ => ((p : ℚ) ^ 2 / (b : ℚ) ^ 2) *
          ((p : ℚ) / (b : ℚ) ^ 2) ^ k)
        = (fun k : ℕ =>
          (((2 * ((2 * k + 1) % 2) : ℕ) : ℚ) - 1) *
            (p : ℚ) ^ ((2 * k + 1) / 2 + 2 * ((2 * k + 1) % 2)) /
              (b : ℚ) ^ (2 * k + 1 + 1)) := by
      funext k
      rw [alt_coeff_odd k]
      have ht := term_odd b p k hbq
      rw [← ht]
      try ring
    rw [hfun] at hm
    exact hm
  have htotal := HasSum.even_add_odd
    (f := fun n : ℕ =>
      (((2 * (n % 2) : ℕ) : ℚ) - 1) * (p : ℚ) ^ (n / 2 + 2 * (n % 2)) /
        (b : ℚ) ^ (n + 1))
    heven hodd
  have hval : (-(1 / (b : ℚ))) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹
      + ((p : ℚ) ^ 2 / (b : ℚ) ^ 2) * (1 - (p : ℚ) / (b : ℚ) ^ 2)⁻¹
      = ((p : ℚ) ^ 2 - (b : ℚ)) / ((b : ℚ) ^ 2 - (p : ℚ)) := by
    have hb2 : (b : ℚ) ^ 2 ≠ 0 := by positivity
    have hdiff : (b : ℚ) ^ 2 - (p : ℚ) ≠ 0 := by
      have hpq : (p : ℚ) < (b : ℚ) ^ 2 := by exact_mod_cast hbp
      have hb2pos : (0 : ℚ) < (b : ℚ) ^ 2 := by positivity
      linarith
    field_simp [hbq, hb2, hdiff]
    try ring
  rwa [hval] at htotal

end GeomSeries
