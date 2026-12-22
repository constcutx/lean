import Mathlib

/-!
# gauss_period_13.lean — квадратичный гауссов период η₁(13) = (−1+√13)/2

Пункт LEANIFY §46 (агент A3). Точное значение комплексного гауссова периода

    η₁ = Σ_{a ∈ QR(13)} ζ^a,   ζ = exp(2πi/13)  (примитивный корень 13-й степени),

т.е. **η₁ = (−1 + √13)/2 = 1.3027756377319946…** (положительный корень x² + x − 3 = 0).

## Схема (0 sorry / 0 axiom / 0 native_decide)

* §1 Определения: ζ через `Complex.isPrimitiveRoot_exp`; QR(13) = {1,3,4,9,10,12}
  (квадратичные вычеты = класс, порождённый 10: 1,10,9,12,3,4);
  NQR(13) = {2,5,6,7,8,11}; периоды η₁, η₀.
* §2 Базовое о ζ: ζ^13 = 1, ζ ≠ 1, Σ_{k=0}^{12} ζ^k = 0, ζ^k = ζ^(k % 13),
  парная сумма ζ^k + ζ^(13−k) = 2·cos(2πk/13) (комплексная тригонометрия, `Complex.two_cos`).
* §3 η₁ + η₀ = −1 (сумма всех нетривиальных 13-х корней из единицы).
* §4 **Произведение (циклотомические числа)**: η₁² = 6 + 2·η₁ + 3·η₀.
  Двойная сумма Σ_{a,b∈QR} ζ^{a+b} перегруппировывается по остатку c = (a+b) mod 13
  (`Finset.sum_fiberwise_of_maps_to'`); числа решений по 13 остаткам:
  6 при c = 0, 2 при c ∈ QR, 3 при c ∈ NQR (конечная проверка `decide`).
  Отсюда **η₁² + η₁ − 3 = 0**.
* §5 Вещественность и знак: η₁ = 2cos(2π/13) + 2cos(6π/13) + 2cos(8π/13) ∈ ℝ,
  и η₁ > 0 арифметикой косинусов (cos(2π/13) > √3/2, cos(6π/13) > 0 > … :
  2cos(2π/13) + 2cos(6π/13) + 2cos(8π/13) > √3 + 0 − 1 > 0).
* §6 Из x² + x − 3 = 0 и x > 0: (2x+1)² = 13 ⟹ 2x+1 = +√13 (ветвь −√13
  отбрасывается положительностью) ⟹ x = (−1+√13)/2; следствие η₀ = (−1−√13)/2.

Точка опоры: в mathlib нет API гауссовых периодов; здесь η₁ задан честной суммой
по классу вычетов, а циклотомическое тождество §4 получено перегруппировкой
двойной суммы (комбинаторика слоёв) без сумм Гаусса/характеров.
-/

noncomputable section

open scoped Real
open Complex

namespace GaussPeriod13

-- =====================================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- =====================================================================

/-- ζ = exp(2πi/13) — примитивный корень 13-й степени из единицы. -/
noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 13)

/-- Примитивность ζ (готовый mathlib-факт `Complex.isPrimitiveRoot_exp`). -/
lemma zeta_isPrimitiveRoot : IsPrimitiveRoot zeta 13 :=
  Complex.isPrimitiveRoot_exp 13 (by norm_num)

/-- Класс квадратичных вычетов QR(13) = {1, 3, 4, 9, 10, 12} — ненулевые квадраты
mod 13 (см. `qr_eq_squares`, `qr_eq_powers_ten`). -/
def qr : Finset ℕ := {1, 3, 4, 9, 10, 12}

/-- Класс квадратичных невычетов NQR(13) = {2, 5, 6, 7, 8, 11}. -/
def nqr : Finset ℕ := {2, 5, 6, 7, 8, 11}

/-- Гауссов период η₁ = Σ_{a ∈ QR(13)} ζ^a. -/
noncomputable def eta1 : ℂ := ∑ a ∈ qr, zeta ^ a

/-- Второй период η₀ = Σ_{a ∈ NQR(13)} ζ^a (нужен для тождества η₁+η₀ = −1). -/
noncomputable def eta0 : ℂ := ∑ a ∈ nqr, zeta ^ a

/-- Число пар (a,b) ∈ QR × QR с (a+b) mod 13 = c. -/
def fiberCard (c : ℕ) : ℕ :=
  ((qr.product qr).filter (fun p : ℕ × ℕ => (p.1 + p.2) % 13 = c)).card

-- --- витрины: QR(13) = квадраты = класс ⟨10⟩ -------------------------------

/-- QR(13) — множество квадратов 1..6 по модулю 13. -/
lemma qr_eq_squares : (Finset.Icc 1 6).image (fun k => k ^ 2 % 13) = qr := by
  decide

/-- QR(13) — циклический класс ⟨10⟩ = {10^k mod 13 : k < 6} = {1,10,9,12,3,4}. -/
lemma qr_eq_powers_ten : (Finset.range 6).image (fun k => 10 ^ k % 13) = qr := by
  decide

/-- NQR(13) — дополнение QR в {1,…,12}. -/
lemma nqr_eq_compl : (Finset.Icc 1 12).filter (fun k => k ∉ qr) = nqr := by
  decide

-- =====================================================================
-- §2. БАЗОВЫЕ ФАКТЫ О ζ
-- =====================================================================

lemma zeta_pow_thirteen : zeta ^ 13 = 1 :=
  zeta_isPrimitiveRoot.pow_eq_one

lemma zeta_ne_one : zeta ≠ 1 :=
  zeta_isPrimitiveRoot.ne_one (by norm_num)

/-- Σ_{k=0}^{12} ζ^k = 0 — сумма всех 13-х корней из единицы. -/
lemma zeta_geom_sum : (∑ k ∈ Finset.range 13, zeta ^ k) = 0 :=
  zeta_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)

/-- Явная экспоненциальная форма: ζ^k = exp(k·(2πi/13)). -/
lemma zeta_pow_eq_exp (k : ℕ) :
    zeta ^ k = Complex.exp (k * (2 * Real.pi * Complex.I / 13)) := by
  rw [zeta]
  exact (Complex.exp_nat_mul _ k).symm

/-- Приведение степени по модулю 13: ζ^k = ζ^(k % 13) (так как ζ^13 = 1). -/
lemma zeta_pow_eq_mod (k : ℕ) : zeta ^ k = zeta ^ (k % 13) := by
  conv_lhs => rw [← Nat.div_add_mod k 13]
  rw [pow_add, pow_mul, zeta_pow_thirteen, one_pow, one_mul]

/-- exp(2πi) = 1 (периодичность экспоненты в частном случае). -/
lemma exp_two_pi_I : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I = ↑Real.pi * Complex.I + ↑Real.pi * Complex.I by
    ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  norm_num

/-- **Парная сумма**: ζ^k + ζ^(13−k) = 2·cos(2πk/13) для 1 ≤ k ≤ 12.
Доказательство: ζ^k = exp((2πk/13)·I) (`zeta_pow_eq_exp`), ζ^(13−k) = exp(−(2πk/13)·I)
(сдвиг показателя на 2πi не меняет exp — `exp_two_pi_I`), затем `Complex.two_cos`. -/
lemma zeta_pair (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 12) :
    zeta ^ k + zeta ^ (13 - k) = 2 * (Real.cos (2 * Real.pi * k / 13) : ℂ) := by
  have h1 : zeta ^ k = Complex.exp (((2 * Real.pi * k / 13 : ℝ) : ℂ) * Complex.I) := by
    rw [zeta_pow_eq_exp]
    congr 1
    push_cast
    ring
  have h3 : zeta ^ (13 - k) = Complex.exp (-(((2 * Real.pi * k / 13 : ℝ) : ℂ) * Complex.I)) := by
    rw [zeta_pow_eq_exp]
    have hcast : ((13 - k : ℕ) : ℂ) = 13 - (k : ℂ) := by
      rw [Nat.cast_sub (m := k) (n := 13) (by omega : k ≤ 13)]
      norm_num
    rw [hcast]
    have hsplit : (13 - (k : ℂ)) * (2 * Real.pi * Complex.I / 13) =
        -(((2 * Real.pi * k / 13 : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, exp_two_pi_I, mul_one]
  rw [h1, h3]
  rw [show -(((2 * Real.pi * k / 13 : ℝ) : ℂ) * Complex.I) =
      -(((2 * Real.pi * k / 13 : ℝ) : ℂ)) * Complex.I by ring]
  rw [← Complex.two_cos, Complex.ofReal_cos]

-- =====================================================================
-- §3. СУММА ПО КЛАССАМ: η₁ + η₀ = −1
-- =====================================================================

/-- Σ_{k=1}^{12} ζ^k = −1 (сумма нетривиальных 13-х корней). -/
lemma sum_Icc_one_twelve : (∑ k ∈ Finset.Icc 1 12, zeta ^ k) = -1 := by
  have hgeom : (∑ k ∈ Finset.range 13, zeta ^ k) = 0 := zeta_geom_sum
  rw [show Finset.range 13 = insert 0 (Finset.Icc 1 12) from by decide,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 12), pow_zero] at hgeom
  linear_combination hgeom

/-- **η₁ + η₀ = −1**: разбиение {1,…,12} = QR ⊔ NQR и `sum_Icc_one_twelve`. -/
lemma eta1_add_eta0 : eta1 + eta0 = -1 := by
  have hsum := sum_Icc_one_twelve
  have h : (∑ k ∈ Finset.Icc 1 12, zeta ^ k) = eta1 + eta0 := by
    rw [show Finset.Icc 1 12 = qr ∪ nqr from by decide,
        Finset.sum_union (by decide : Disjoint qr nqr)]
    rfl
  rw [h] at hsum
  exact hsum

-- =====================================================================
-- §4. ПРОИЗВЕДЕНИЕ: ЦИКЛОТОМИЧЕСКИЕ ЧИСЛА η₁² = 6 + 2η₁ + 3η₀
-- =====================================================================

/-- Оценки вложенности: элементы QR/NQR лежат в 1..12. -/
lemma qr_lt_thirteen : ∀ c ∈ qr, c < 13 := by
  intro c hc
  simp [qr] at hc
  omega

lemma nqr_lt_thirteen : ∀ c ∈ nqr, c < 13 := by
  intro c hc
  simp [nqr] at hc
  omega

/-- **Числа решений** #{(a,b) ∈ QR² : a+b ≡ c (mod 13)}: 6 при c = 0, 2 на QR, 3 на NQR. -/
lemma fiberCard_eq (c : ℕ) (hc : c < 13) :
    fiberCard c = if c = 0 then 6 else if c ∈ qr then 2 else 3 := by
  interval_cases c <;> decide

/-- **Циклотомическое тождество для p = 13**: η₁² = 6 + 2·η₁ + 3·η₀.

Доказательство: (Σ_{a∈QR} ζ^a)² = Σ_{a,b∈QR} ζ^{a+b} (`Finset.sum_mul_sum`,
`Finset.sum_product`), затем ζ^{a+b} = ζ^{(a+b) mod 13} (`zeta_pow_eq_mod`) и
перегруппировка двойной суммы по значению (a+b) mod 13
(`Finset.sum_fiberwise_of_maps_to'`): слой c даёт (fiberCard c) вкладов,
fiberCard описан в `fiberCard_eq`. Итог: 6·ζ⁰ + 2·η₁ + 3·η₀. -/
lemma eta1_sq_eq : eta1 ^ 2 = 6 + 2 * eta1 + 3 * eta0 := by
  have hmap : ∀ p ∈ qr.product qr, (p.1 + p.2) % 13 ∈ Finset.range 13 :=
    fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  have hfib := Finset.sum_fiberwise_of_maps_to'
    (s := qr.product qr) (t := Finset.range 13)
    (g := fun p : ℕ × ℕ => (p.1 + p.2) % 13) (f := fun c => zeta ^ c) hmap
  calc
    eta1 ^ 2 = ∑ p ∈ qr.product qr, zeta ^ (p.1 + p.2) := by
      unfold eta1
      rw [pow_two, Finset.sum_mul_sum]
      have hprod : (∑ i ∈ qr, ∑ j ∈ qr, zeta ^ i * zeta ^ j) =
          ∑ p ∈ qr.product qr, (fun q : ℕ × ℕ => zeta ^ q.1 * zeta ^ q.2) p :=
        (Finset.sum_product qr qr (fun q : ℕ × ℕ => zeta ^ q.1 * zeta ^ q.2)).symm
      rw [hprod]
      apply Finset.sum_congr rfl
      intro p _
      exact (pow_add zeta p.1 p.2).symm
    _ = ∑ p ∈ qr.product qr, zeta ^ ((p.1 + p.2) % 13) := by
      apply Finset.sum_congr rfl
      intro p _
      exact zeta_pow_eq_mod (p.1 + p.2)
    _ = ∑ c ∈ Finset.range 13,
          ∑ p ∈ (qr.product qr).filter (fun p : ℕ × ℕ => (p.1 + p.2) % 13 = c),
            zeta ^ c := hfib.symm
    _ = ∑ c ∈ Finset.range 13, (fiberCard c : ℂ) * zeta ^ c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = 6 + 2 * eta1 + 3 * eta0 := by
      rw [show Finset.range 13 = insert 0 (qr ∪ nqr) from by decide,
          Finset.sum_insert (by decide : (0 : ℕ) ∉ qr ∪ nqr),
          Finset.sum_union (by decide : Disjoint qr nqr)]
      have h0 : (fiberCard 0 : ℂ) * zeta ^ 0 = 6 := by
        rw [fiberCard_eq 0 (by norm_num), ite_eq_left rfl]
        norm_num
      have hqr : ∀ c ∈ qr, (fiberCard c : ℂ) * zeta ^ c = 2 * zeta ^ c := by
        intro c hc
        have hc0 : c ≠ 0 := by
          rintro rfl
          exact absurd hc (by decide)
        rw [fiberCard_eq c (qr_lt_thirteen c hc), ite_eq_right hc0, ite_eq_left hc]
        norm_num
      have hnqr : ∀ c ∈ nqr, (fiberCard c : ℂ) * zeta ^ c = 3 * zeta ^ c := by
        intro c hc
        have hc0 : c ≠ 0 := by
          rintro rfl
          exact absurd hc (by decide)
        have hcq : c ∉ qr := (Finset.disjoint_right.mp (by decide : Disjoint qr nqr)) hc
        rw [fiberCard_eq c (nqr_lt_thirteen c hc), ite_eq_right hc0, ite_eq_right hcq]
        norm_num
      rw [h0, Finset.sum_congr rfl hqr, Finset.sum_congr rfl hnqr,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [eta1, eta0]
      ring

/-- **Квадратное уравнение для η₁**: η₁² + η₁ − 3 = 0 (из η₁² = 6 + 2η₁ + 3η₀
и η₀ = −1 − η₁). -/
lemma eta1_quadratic : eta1 ^ 2 + eta1 - 3 = 0 := by
  have h0 : eta0 = -1 - eta1 := by linear_combination eta1_add_eta0
  rw [eta1_sq_eq, h0]
  ring

-- =====================================================================
-- §5. ВЕЩЕСТВЕННОСТЬ И ЗНАК η₁
-- =====================================================================

/-- Явное разложение η₁ по парам {k, 13−k}: η₁ = ζ¹+ζ³+ζ⁴+ζ⁹+ζ¹⁰+ζ¹². -/
lemma eta1_explicit :
    eta1 = zeta ^ 1 + zeta ^ 3 + zeta ^ 4 + zeta ^ 9 + zeta ^ 10 + zeta ^ 12 := by
  rw [eta1, show qr = insert 1 (insert 3 (insert 4 (insert 9 (insert 10 (insert 12 ∅)))))
    from rfl]
  simp
  ring

/-- Тригонометрическая форма: η₁ = 2cos(2π/13) + 2cos(6π/13) + 2cos(8π/13)
(пары {1,12}, {3,10}, {4,9} по `zeta_pair`). -/
lemma eta1_trig :
    eta1 = 2 * (Real.cos (2 * Real.pi / 13) : ℂ) +
      2 * (Real.cos (6 * Real.pi / 13) : ℂ) + 2 * (Real.cos (8 * Real.pi / 13) : ℂ) := by
  rw [eta1_explicit]
  have h1 := zeta_pair 1 (by norm_num) (by norm_num)
  have h3 := zeta_pair 3 (by norm_num) (by norm_num)
  have h4 := zeta_pair 4 (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * Real.pi * (↑(1 : ℕ) : ℝ) / 13 = 2 * Real.pi / 13 by push_cast; ring] at h1
  rw [show (2 : ℝ) * Real.pi * (↑(3 : ℕ) : ℝ) / 13 = 6 * Real.pi / 13 by push_cast; ring] at h3
  rw [show (2 : ℝ) * Real.pi * (↑(4 : ℕ) : ℝ) / 13 = 8 * Real.pi / 13 by push_cast; ring] at h4
  have h1' : zeta ^ 1 + zeta ^ 12 = 2 * (Real.cos (2 * Real.pi / 13) : ℂ) := by
    simpa using h1
  have h3' : zeta ^ 3 + zeta ^ 10 = 2 * (Real.cos (6 * Real.pi / 13) : ℂ) := by
    simpa using h3
  have h4' : zeta ^ 4 + zeta ^ 9 = 2 * (Real.cos (8 * Real.pi / 13) : ℂ) := by
    simpa using h4
  linear_combination h1' + h3' + h4'

/-- η₁ — вещественное число (= 2cos(2π/13) + 2cos(6π/13) + 2cos(8π/13)). -/
lemma eta1_eq_ofReal :
    eta1 = ((2 * Real.cos (2 * Real.pi / 13) + 2 * Real.cos (6 * Real.pi / 13) +
      2 * Real.cos (8 * Real.pi / 13) : ℝ) : ℂ) := by
  rw [eta1_trig]
  push_cast
  ring

lemma eta1_im_zero : eta1.im = 0 := by
  rw [eta1_eq_ofReal, Complex.ofReal_im]

/-- **η₁ > 0** (вещественность + границы косинусов):
cos(2π/13) > cos(π/6) = √3/2 (так как 2π/13 < π/6),
cos(6π/13) > 0 (так как 6π/13 < π/2),
cos(8π/13) = −cos(5π/13) > −1/2 (так как 5π/13 > π/3),
итого 2cos(2π/13) + 2cos(6π/13) + 2cos(8π/13) > √3 + 0 − 1 > 0. -/
lemma eta1_re_pos : 0 < eta1.re := by
  have hcos1 : Real.sqrt 3 / 2 < Real.cos (2 * Real.pi / 13) := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcos2 : 0 < Real.cos (6 * Real.pi / 13) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos3 : Real.cos (5 * Real.pi / 13) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcos8 : Real.cos (8 * Real.pi / 13) = -Real.cos (5 * Real.pi / 13) := by
    rw [show (8 : ℝ) * Real.pi / 13 = Real.pi - 5 * Real.pi / 13 by ring]
    rw [Real.cos_pi_sub]
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)
    rwa [Real.sqrt_one] at h
  rw [eta1_eq_ofReal, Complex.ofReal_re]
  linarith [hcos1, hcos2, hcos3, hcos8, hsqrt3]

-- =====================================================================
-- §6. ГЛАВНАЯ ТЕОРЕМА
-- =====================================================================

/-- **Гауссов период η₁(13) = (−1+√13)/2.**

Из η₁² + η₁ − 3 = 0: (2η₁+1)² = 13, значит 2η₁+1 = ±√13; ветвь −√13
отбрасывается неравенством η₁ > 0 (тогда 2η₁+1 > 1 > 0 > −√13). -/
theorem eta1_eq : eta1 = ((-1 + Real.sqrt 13) / 2 : ℂ) := by
  have hreal : eta1 = ((eta1.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [eta1_im_zero]
  have hquad : eta1.re ^ 2 + eta1.re - 3 = 0 := by
    have h := eta1_quadratic
    rw [hreal] at h
    have h' : (((eta1.re) ^ 2 + eta1.re - 3 : ℝ) : ℂ) = 0 := by
      push_cast
      simpa using h
    have hre := congrArg Complex.re h'
    simpa only [Complex.ofReal_re, Complex.zero_re] using hre
  have hfinal : eta1.re = (-1 + Real.sqrt 13) / 2 := by
    have hsq : (2 * eta1.re + 1) ^ 2 = 13 := by nlinarith [hquad]
    have hsqrt : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hsqrt.symm) with h | h
    · linarith
    · exfalso
      have h1 : 0 < 2 * eta1.re + 1 := by linarith [eta1_re_pos]
      have h2 : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  rw [hreal, hfinal]
  push_cast
  ring

/-- Следствие: второй период η₀ = (−1−√13)/2. -/
theorem eta0_eq : eta0 = ((-1 - Real.sqrt 13) / 2 : ℂ) := by
  have h0 : eta0 = -1 - eta1 := by linear_combination eta1_add_eta0
  rw [h0, eta1_eq]
  ring

end GaussPeriod13

end
