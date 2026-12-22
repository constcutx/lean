import Mathlib
import lc_def
import lc_bound
import lc_quantum
import midy_general

/-!
# lc_witnesses.lean — LC-витрины: δ = (p+1)/2 − LC ≥ 2 для конкретных p

План LEANIFY §36 (агент A4, LC-VITR). Вход: `lc_def.lean` (D1), `lc_bound.lean` (D2,
граница Миди LC ≤ (p+1)/2), `lc_quantum.lean` (D3, квантование δ ≠ 1), `midy_general.lean`
(цифры `mg_d` длинного деления).

Численные основания (`ath/research/hlc_delta_structure.md`, `ath/docs/d4_probe.md`,
`ath/lean/hlc_check_report.md`: 1222/1222 исключений δ ≥ 2, δ = 1 не встречается;
первый эшелон исключений (p, LC, δ): 163 → 80, 2; 349 → 171, 4; 547 → 272, 2;
853 → 425, 2; 2131 → 1064, 2; 2797 → 1393, 4).

## Что формализовано

1. **Общее следствие «δ ≥ 0»** (`defect_nonneg_of_half_mod`, `defect_nonneg_of_orderOf`):
   граница Миди `lc_bound_any_even_T` / `lc_bound_prime_half_mod` в форме дефекта
   `δ = m + 1 − LC` (натуральное усечение — неотрицательно).

2. **Витрины «δ ≥ 2»** для шести конкретных p (в отчётах у каждого ровно δ ∈ {2, 4}):
   163, 349, 547, 853, 2131, 2797. Для них доказано `LC(1/p) ≤ (p−3)/2 = m − 1`,
   т.е. `δ ≥ 2`, а также `δ ≠ 1` (переиспользован `lc_quantum.quantization`).

3. **Механика витрин (`Φ₃`-маршрут).** Над F₂ у полного периода 1/p (T = 2m,
   половинки комплементарны по Миди) выполнено N = G0·N1, x^{2m}+1 = (x+1)²·G0²,
   и если x²+x+1 = Φ₃ делит N1, то G0·Φ₃ | N ⟹ deg gcd ≥ m+1 ⟹ LC ≤ m−1.
   В свою очередь Φ₃ | N1 проверяется для каждого p ЧЕРЕЗ ЕГО ЦИФРЫ: сводим
   N1 = x^m + (x+1)·A (A — первые m бит) к R = Σ dᵢ·red₃(i) = x (red₃(i) — остаток
   x^i по модулю Φ₃, период 3: 1, x, x+1), что равносильно двум условиям на три
   суммы цифр по классам i mod 3. Все числовые проверки сделаны НЕПОСРЕДСТВЕННО
   в Lean (`decide` по определению `mg_d`, без native_decide).

Файл самодостаточен (только перечисленные импорты); реестры не трогаются.
-/

open scoped Polynomial BigOperators
open Polynomial

-- тяжёлые (по глубине) вычисления `decide` для сумм ~10³ слагаемых
set_option maxRecDepth 100000

namespace LcWitnesses

/-- Коэффициентное кольцо F₂ (как в LC/LCBound/LCQuantum). -/
abbrev F2 : Type := ZMod 2

noncomputable section

/-- Φ₃ = x² + x + 1 — единственный неприводимый степени 2 над F₂. -/
def Phi3 : Polynomial F2 := X ^ 2 + X + 1

/-- Цифры периода 1/p в базе 2 (длинное деление): dᵢ = ⌊2·rᵢ/p⌋, rᵢ = 2^i mod p. -/
def bits (p : ℕ) : ℕ → F2 := fun i => (MidyGeneral.mg_d p 2 1 i : F2)

-- =====================================================================
-- 1. Φ₃-механика: остаток x^i по модулю Φ₃ (период 3: 1, x, x+1)
-- =====================================================================

/-- red₃(i) — канонический остаток x^i по модулю Φ₃ (x³ ≡ 1 [Φ₃]). -/
def red3 (i : ℕ) : Polynomial F2 :=
  if i % 3 = 0 then 1 else if i % 3 = 1 then X else X + 1

lemma red3_three_mul (t : ℕ) : red3 (3 * t) = 1 := by
  simp [red3, Nat.mul_mod_right]

lemma red3_three_mul_add_one (t : ℕ) : red3 (3 * t + 1) = X := by
  simp [red3, Nat.add_mod, Nat.mul_mod_right]

lemma red3_three_mul_add_two (t : ℕ) : red3 (3 * t + 2) = X + 1 := by
  simp [red3, Nat.add_mod, Nat.mul_mod_right]

/-- Разбиение: всякое i представимо как 3k, 3k+1 или 3k+2. -/
lemma exists_three_cases (i : ℕ) : ∃ k, i = 3 * k ∨ i = 3 * k + 1 ∨ i = 3 * k + 2 := by
  refine ⟨i / 3, ?_⟩
  have h := Nat.div_add_mod i 3
  have hlt : i % 3 < 3 := Nat.mod_lt i (by norm_num)
  omega

/-- Сумма по range (3M) разбивается на тройки слагаемых. -/
lemma sum_range_three_mul (M : ℕ) (f : ℕ → Polynomial F2) :
    (∑ i ∈ Finset.range (3 * M), f i)
      = ∑ t ∈ Finset.range M, (f (3 * t) + f (3 * t + 1) + f (3 * t + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 3 by ring]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, ih]
      ring

/-- g0(3) = 1 + x + x² = Φ₃. -/
lemma Phi3_eq_g0 : (LCBound.g0 3 : Polynomial F2) = Phi3 := by
  simp [LCBound.g0, Phi3, Finset.sum_range_succ]
  ring

/-- x³ + 1 = (x+1)·Φ₃ (характеристика 2). -/
lemma X_pow_three_add_one : (X : Polynomial F2) ^ 3 + 1 = (X + 1) * Phi3 := by
  rw [← Phi3_eq_g0]
  exact (LCBound.geom_plus 3).symm

/-- Разложение x^{3k}+1 = (x+1)·Φ₃·(1 + x³ + … + x^{3(k−1)}). -/
lemma phi3_factor_three_mul_add_one (k : ℕ) :
    X ^ (3 * k) + 1 =
      (X + 1) * (Phi3 * (∑ j ∈ Finset.range k, (X ^ 3 : Polynomial F2) ^ j)) := by
  have hgeom : (∑ j ∈ Finset.range k, (X ^ 3 : Polynomial F2) ^ j) * (X ^ 3 + 1)
      = X ^ (3 * k) + 1 := by
    have h := geom_sum_mul (x := (X : Polynomial F2) ^ 3) k
    rw [LCBound.sub_one_eq_add_one, LCBound.sub_one_eq_add_one] at h
    rw [← pow_mul] at h
    exact h
  rw [← hgeom, X_pow_three_add_one]
  ac_rfl

/-- Φ₃ | x^{3k} + 1. -/
lemma phi3_dvd_X_pow_three_mul_add_one (k : ℕ) : Phi3 ∣ X ^ (3 * k) + 1 :=
  ⟨(X + 1) * (∑ j ∈ Finset.range k, (X ^ 3 : Polynomial F2) ^ j),
    by rw [phi3_factor_three_mul_add_one k]; ac_rfl⟩

/-- Φ₃ | x^m + 1 при 3 | m. -/
lemma phi3_dvd_X_pow_add_one {m : ℕ} (hm : 3 ∣ m) : Phi3 ∣ X ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hm
  exact phi3_dvd_X_pow_three_mul_add_one k

/-- Ключевая лемма редукции: Φ₃ | x^i + red₃(i) для всех i. -/
lemma phi3_dvd_X_pow_add_red3 (i : ℕ) : Phi3 ∣ X ^ i + red3 i := by
  obtain ⟨k, hk | hk | hk⟩ := exists_three_cases i
  · subst hk
    rw [red3_three_mul]
    exact phi3_dvd_X_pow_three_mul_add_one k
  · subst hk
    rw [red3_three_mul_add_one]
    obtain ⟨s, hs⟩ := phi3_dvd_X_pow_three_mul_add_one k
    have hpow : (X : Polynomial F2) ^ (3 * k + 1) = X * X ^ (3 * k) := by
      rw [show 3 * k + 1 = 3 * k + 1 from rfl, pow_add, pow_one]
      ring
    refine ⟨X * s, ?_⟩
    calc (X : Polynomial F2) ^ (3 * k + 1) + X = X * (X ^ (3 * k) + 1) := by
          rw [hpow, mul_add, mul_one]
      _ = X * (Phi3 * s) := by rw [hs]
      _ = Phi3 * (X * s) := by ac_rfl
  · subst hk
    rw [red3_three_mul_add_two]
    obtain ⟨s, hs⟩ := phi3_dvd_X_pow_three_mul_add_one k
    have hpow : (X : Polynomial F2) ^ (3 * k + 2) = X ^ 2 * X ^ (3 * k) := by
      rw [show 3 * k + 2 = 3 * k + 2 from rfl, pow_add, pow_two]
      ring
    have hx : (X : Polynomial F2) ^ (3 * k) = Phi3 * s + 1 := by
      rw [← hs, add_assoc, LCQuantum.poly_add_self, add_zero]
    refine ⟨X ^ 2 * s + 1, ?_⟩
    calc (X : Polynomial F2) ^ (3 * k + 2) + (X + 1)
        = X ^ 2 * X ^ (3 * k) + (X + 1) := by rw [hpow]
      _ = X ^ 2 * (Phi3 * s + 1) + (X + 1) := by rw [hx]
      _ = Phi3 * (X ^ 2 * s + 1) := by
            rw [Phi3]
            ring

/-- Φ₃ | A + R, где A = Σ dᵢxⁱ, R = Σ dᵢ·red₃(i). -/
lemma phi3_dvd_A_add_R (m : ℕ) (d : ℕ → F2) :
    Phi3 ∣ (∑ i ∈ Finset.range m, C (d i) * X ^ i)
      + (∑ i ∈ Finset.range m, C (d i) * red3 i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_add]
  exact Dvd.dvd.mul_left (phi3_dvd_X_pow_add_red3 i) (C (d i))

/-- Формула остатка: при c₀ + c₂ = 0, c₁ + c₂ = 1 (c₀,c₁,c₂ — суммы цифр по
классам i mod 3) выполнено R = Σ dᵢ·red₃(i) = x. -/
lemma red_sum_eq_X {M : ℕ} {d : ℕ → F2} {c0 c1 c2 : F2}
    (h0 : (∑ t ∈ Finset.range M, d (3 * t)) = c0)
    (h1 : (∑ t ∈ Finset.range M, d (3 * t + 1)) = c1)
    (h2 : (∑ t ∈ Finset.range M, d (3 * t + 2)) = c2)
    (hc0 : c0 + c2 = 0) (hc1 : c1 + c2 = 1) :
    (∑ i ∈ Finset.range (3 * M), C (d i) * red3 i) = X := by
  rw [sum_range_three_mul]
  simp only [red3_three_mul, red3_three_mul_add_one, red3_three_mul_add_two]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [← map_sum (Polynomial.C) (fun t => d (3 * t)) (Finset.range M),
      ← map_sum (Polynomial.C) (fun t => d (3 * t + 1)) (Finset.range M),
      ← map_sum (Polynomial.C) (fun t => d (3 * t + 2)) (Finset.range M)]
  rw [h0, h1, h2]
  calc C c0 * 1 + C c1 * X + C c2 * (X + 1)
      = C c0 + C c1 * X + (C c2 * X + C c2) := by rw [mul_one, mul_add, mul_one]
    _ = (C c0 + C c2) + (C c1 * X + C c2 * X) := by abel
    _ = (C c0 + C c2) + (C c1 + C c2) * X := by rw [← add_mul]
    _ = C (c0 + c2) + C (c1 + c2) * X := by rw [← map_add, ← map_add]
    _ = C 0 + C 1 * X := by rw [hc0, hc1]
    _ = X := by simp

/-- Главная витринная лемма: если суммы цифр 1/p по классам i mod 3 равны
(0,1,0) или (1,0,1), то Φ₃ | N1 = x^m + (x+1)·A (m = 3M). -/
theorem phi3_dvd_N1_of_sums {M : ℕ} (d : ℕ → F2) {c0 c1 c2 : F2}
    (h0 : (∑ t ∈ Finset.range M, d (3 * t)) = c0)
    (h1 : (∑ t ∈ Finset.range M, d (3 * t + 1)) = c1)
    (h2 : (∑ t ∈ Finset.range M, d (3 * t + 2)) = c2)
    (hc0 : c0 + c2 = 0) (hc1 : c1 + c2 = 1) :
    Phi3 ∣ X ^ (3 * M) + (X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) := by
  have hR : (∑ i ∈ Finset.range (3 * M), C (d i) * red3 i) = X :=
    red_sum_eq_X h0 h1 h2 hc0 hc1
  have hAR : Phi3 ∣ (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i)
      + (∑ i ∈ Finset.range (3 * M), C (d i) * red3 i) := phi3_dvd_A_add_R (3 * M) d
  rw [hR] at hAR
  have hd : Phi3 ∣ (X ^ (3 * M) + 1)
      + (X + 1) * ((∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) + X) := by
    refine dvd_add (phi3_dvd_X_pow_add_one ⟨M, rfl⟩) ?_
    exact Dvd.dvd.mul_left hAR (X + 1)
  have hsum : (X ^ (3 * M) + (X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i))
      + ((X ^ (3 * M) + 1)
        + (X + 1) * ((∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) + X)) = X ^ 2 + X + 1 := by
    rw [mul_add]
    have hgrp : (X ^ (3 * M) + (X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i))
        + ((X ^ (3 * M) + 1)
          + ((X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) + (X + 1) * X)) =
        (X ^ (3 * M) + X ^ (3 * M))
        + ((X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i)
          + (X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i))
        + (1 + (X + 1) * X) := by
      abel
    rw [hgrp]
    rw [LCQuantum.poly_add_self, LCQuantum.poly_add_self, zero_add, zero_add]
    ring
  have h1 : Phi3 ∣ (X ^ (3 * M) + (X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i))
      + ((X ^ (3 * M) + 1)
        + (X + 1) * ((∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) + X)) :=
    ⟨1, by rw [hsum, mul_one]; rfl⟩
  have h2 : X ^ (3 * M) + (X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) =
      ((X ^ (3 * M) + (X + 1) * (∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i))
        + ((X ^ (3 * M) + 1)
          + (X + 1) * ((∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) + X)))
      + ((X ^ (3 * M) + 1)
        + (X + 1) * ((∑ i ∈ Finset.range (3 * M), C (d i) * X ^ i) + X)) := by
    rw [add_assoc, LCQuantum.poly_add_self, add_zero]
  rw [h2]
  exact dvd_add h1 hd

-- =====================================================================
-- 2. Φ₃ | G0 и граница LC ≤ m − 1 (δ ≥ 2) для комплементарных периодов
-- =====================================================================

/-- Φ₃ | G0(m) при 3 | m (G0(m) = (x^m+1)/(x+1), x^m+1 = (x+1)·Φ₃·S). -/
lemma phi3_dvd_G0 {m : ℕ} (hm : 3 ∣ m) : Phi3 ∣ LCQuantum.G0 m := by
  obtain ⟨k, rfl⟩ := hm
  have hgeom : (X + 1 : Polynomial F2) * LCQuantum.G0 (3 * k) = X ^ (3 * k) + 1 :=
    LCQuantum.geom_sum_mul (3 * k)
  have hne : (X + 1 : Polynomial F2) ≠ 0 := by
    simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := 1) (by norm_num))
  refine ⟨∑ j ∈ Finset.range k, (X ^ 3 : Polynomial F2) ^ j, ?_⟩
  apply mul_left_cancel₀ hne
  rw [hgeom, phi3_factor_three_mul_add_one k]

/-- Φ₃ ≠ 0. -/
lemma Phi3_ne_zero : Phi3 ≠ 0 := by
  rw [← Phi3_eq_g0]
  exact LCBound.g0_ne_zero (m := 3) (by norm_num)

/-- deg Φ₃ = 2. -/
lemma Phi3_natDegree : Phi3.natDegree = 2 := by
  rw [← Phi3_eq_g0, LCBound.g0_natDegree (m := 3) (by norm_num)]

/-- **Витринная теорема (общая форма).** Для простого p, периода 1/p с m = 3M и
комплементарными половинками, если Φ₃ | N1 (что для наших p проверяется через
суммы цифр по классам mod 3), то LC ≤ m − 1, т.е. δ = m+1−LC ≥ 2. -/
theorem linearComplexity_le_of_phi3 {p m : ℕ} [Fact p.Prime] (hm3 : 3 ∣ m) (hm1 : 1 ≤ m)
    (hcomp : ∀ i, i < m → bits p (i + m) = 1 - bits p i)
    (hdvd : Phi3 ∣ X ^ m + (X + 1) * LC.digitPoly m (bits p)) :
    LC.linearComplexity (m + m) (bits p) ≤ m - 1 := by
  have hN := LCQuantum.digitPoly_eq_G0_mul_N1 (bits p) hcomp
  have hdvdN : LCQuantum.G0 m * Phi3 ∣ LC.digitPoly (m + m) (bits p) := by
    rw [hN]
    exact mul_dvd_mul_left (LCQuantum.G0 m) hdvd
  obtain ⟨s, hs⟩ := phi3_dvd_G0 hm3
  have hB : LC.periodPoly (m + m) = (X + 1) ^ 2 * (LCQuantum.G0 m) ^ 2 := by
    unfold LC.periodPoly
    exact LCQuantum.periodPoly_sq_geom m
  have hdvdB : LCQuantum.G0 m * Phi3 ∣ LC.periodPoly (m + m) := by
    rw [hB, hs, pow_two, pow_two]
    exact ⟨(X + 1) * (X + 1) * s, by ac_rfl⟩
  have hdvdg : LCQuantum.G0 m * Phi3 ∣
      EuclideanDomain.gcd (LC.digitPoly (m + m) (bits p)) (LC.periodPoly (m + m)) :=
    EuclideanDomain.dvd_gcd hdvdN hdvdB
  have hBne : LC.periodPoly (m + m) ≠ 0 := LC.periodPoly_ne_zero (by omega)
  have hgne : EuclideanDomain.gcd (LC.digitPoly (m + m) (bits p)) (LC.periodPoly (m + m)) ≠ 0 := by
    intro hz
    have hd := EuclideanDomain.gcd_dvd_right (LC.digitPoly (m + m) (bits p)) (LC.periodPoly (m + m))
    rcases hd with ⟨c, hc⟩
    apply hBne
    calc LC.periodPoly (m + m)
        = EuclideanDomain.gcd (LC.digitPoly (m + m) (bits p)) (LC.periodPoly (m + m)) * c := hc
      _ = 0 := by rw [hz, zero_mul]
  have hdeg_le : (LCQuantum.G0 m * Phi3).natDegree ≤
      (EuclideanDomain.gcd (LC.digitPoly (m + m) (bits p)) (LC.periodPoly (m + m))).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvdg hgne
  have hG0ne : LCQuantum.G0 m ≠ 0 := LCQuantum.G0_ne_zero (by omega)
  have hdeg : (LCQuantum.G0 m * Phi3).natDegree = m + 1 := by
    rw [Polynomial.natDegree_mul hG0ne Phi3_ne_zero, LCQuantum.G0_natDegree (by omega),
      Phi3_natDegree]
    omega
  unfold LC.linearComplexity
  omega

-- =====================================================================
-- 3. Общее следствие «δ ≥ 0» (граница Миди в форме дефекта)
-- =====================================================================
/-- δ ≥ 0 (общая форма, версия 2^m ≡ −1): граница Миди LC ≤ m+1 в форме дефекта
δ = m + 1 − LC. -/
theorem defect_nonneg_of_half_mod {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hbm : 2 ^ m % p = p - 1) :
    LC.linearComplexity (m + m) (bits p) ≤ m + 1 ∧
      0 ≤ LCQuantum.defect m (bits p) := by
  have h : LC.linearComplexity (2 * m) (fun i => (MidyGeneral.mg_d p 2 1 i : F2)) ≤ m + 1 :=
    LCBound.lc_bound_prime_half_mod hm hbm
  have h' : LC.linearComplexity (m + m) (bits p) ≤ m + 1 := by
    rw [← two_mul m]
    exact h
  exact ⟨h', Nat.zero_le _⟩

/-- δ ≥ 0 (общая форма, версия чётного порядка ord₂(p) = 2m). -/
theorem defect_nonneg_of_orderOf {p m : ℕ} [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = 2 * m) (hm : 1 ≤ m) :
    LC.linearComplexity (m + m) (bits p) ≤ m + 1 ∧
      0 ≤ LCQuantum.defect m (bits p) := by
  have h : LC.linearComplexity (2 * m) (fun i => (MidyGeneral.mg_d p 2 1 i : F2)) ≤ m + 1 :=
    LCBound.lc_bound_any_even_T hord hm
  have h' : LC.linearComplexity (m + m) (bits p) ≤ m + 1 := by
    rw [← two_mul m]
    exact h
  exact ⟨h', Nat.zero_le _⟩

-- =====================================================================
-- 4. Витрины: шесть простых p с доказанным δ ≥ 2 (LC ≤ m − 1)
--    (в отчётах у всех δ = 2 или δ = 4 — чётные значения; здесь доказывается
--     нижняя граница δ ≥ 2 и квантование δ ≠ 1)
-- =====================================================================

instance : Fact (Nat.Prime 163) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 349) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 547) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 853) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 2131) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 2797) := ⟨by norm_num⟩

/-- Комплементарность половинок периода 1/p (из 2^m ≡ −1 mod p), в форме
`d (i+m) = 1 − d i`, требуемой `lc_quantum`/`lc_bound`. -/
lemma complement_of_half_mod {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hbm : 2 ^ m % p = p - 1) :
    ∀ i, i < m → bits p (i + m) = 1 - bits p i := by
  have hcomp0 := LCBound.mg_digit_complementary (p := p) (m := m) hbm hm
  intro i hi
  show (MidyGeneral.mg_d p 2 1 (i + m) : F2) = 1 - (MidyGeneral.mg_d p 2 1 i : F2)
  rw [Nat.add_comm i m, hcomp0 i hi, LCQuantum.f2_one_sub]

/-- p = 163: T = 162 = 2·81, LC(1/163) ≤ 80 = m−1 (в отчётах δ = 2). -/
theorem witness_163_le : LC.linearComplexity 162 (bits 163) ≤ 80 := by
  have hbm : 2 ^ 81 % 163 = 163 - 1 := by decide
  have hcomp := complement_of_half_mod (p := 163) (m := 81) (by norm_num) hbm
  have hdvd : Phi3 ∣ X ^ 81 + (X + 1) * LC.digitPoly 81 (bits 163) := by
    have h := phi3_dvd_N1_of_sums (M := 27) (bits 163) (c0 := 0) (c1 := 1) (c2 := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [LC.digitPoly] using h
  have h := linearComplexity_le_of_phi3 (p := 163) (m := 81) ⟨27, rfl⟩ (by norm_num) hcomp hdvd
  simpa using h

/-- p = 349: T = 348, LC(1/349) ≤ 173 = m−1 (в отчётах δ = 4). -/
theorem witness_349_le : LC.linearComplexity 348 (bits 349) ≤ 173 := by
  have hbm : 2 ^ 174 % 349 = 349 - 1 := by decide
  have hcomp := complement_of_half_mod (p := 349) (m := 174) (by norm_num) hbm
  have hdvd : Phi3 ∣ X ^ 174 + (X + 1) * LC.digitPoly 174 (bits 349) := by
    have h := phi3_dvd_N1_of_sums (M := 58) (bits 349) (c0 := 1) (c1 := 0) (c2 := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [LC.digitPoly] using h
  have h := linearComplexity_le_of_phi3 (p := 349) (m := 174) ⟨58, rfl⟩ (by norm_num) hcomp hdvd
  simpa using h

/-- p = 547: T = 546, LC(1/547) ≤ 272 = m−1 (в отчётах δ = 2). -/
theorem witness_547_le : LC.linearComplexity 546 (bits 547) ≤ 272 := by
  have hbm : 2 ^ 273 % 547 = 547 - 1 := by decide
  have hcomp := complement_of_half_mod (p := 547) (m := 273) (by norm_num) hbm
  have hdvd : Phi3 ∣ X ^ 273 + (X + 1) * LC.digitPoly 273 (bits 547) := by
    have h := phi3_dvd_N1_of_sums (M := 91) (bits 547) (c0 := 1) (c1 := 0) (c2 := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [LC.digitPoly] using h
  have h := linearComplexity_le_of_phi3 (p := 547) (m := 273) ⟨91, rfl⟩ (by norm_num) hcomp hdvd
  simpa using h

/-- p = 853: T = 852, LC(1/853) ≤ 425 = m−1 (в отчётах δ = 2; минимальный δ = 2
при p ≡ 5 mod 8). -/
theorem witness_853_le : LC.linearComplexity 852 (bits 853) ≤ 425 := by
  have hbm : 2 ^ 426 % 853 = 853 - 1 := by decide
  have hcomp := complement_of_half_mod (p := 853) (m := 426) (by norm_num) hbm
  have hdvd : Phi3 ∣ X ^ 426 + (X + 1) * LC.digitPoly 426 (bits 853) := by
    have h := phi3_dvd_N1_of_sums (M := 142) (bits 853) (c0 := 1) (c1 := 0) (c2 := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [LC.digitPoly] using h
  have h := linearComplexity_le_of_phi3 (p := 853) (m := 426) ⟨142, rfl⟩ (by norm_num) hcomp hdvd
  simpa using h

/-- p = 2131: T = 2130, LC(1/2131) ≤ 1064 = m−1 (в отчётах δ = 2). -/
theorem witness_2131_le : LC.linearComplexity 2130 (bits 2131) ≤ 1064 := by
  have hbm : 2 ^ 1065 % 2131 = 2131 - 1 := by decide
  have hcomp := complement_of_half_mod (p := 2131) (m := 1065) (by norm_num) hbm
  have hdvd : Phi3 ∣ X ^ 1065 + (X + 1) * LC.digitPoly 1065 (bits 2131) := by
    have h := phi3_dvd_N1_of_sums (M := 355) (bits 2131) (c0 := 0) (c1 := 1) (c2 := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [LC.digitPoly] using h
  have h := linearComplexity_le_of_phi3 (p := 2131) (m := 1065) ⟨355, rfl⟩ (by norm_num) hcomp hdvd
  simpa using h

/-- p = 2797: T = 2796, LC(1/2797) ≤ 1397 = m−1 (в отчётах δ = 4). -/
theorem witness_2797_le : LC.linearComplexity 2796 (bits 2797) ≤ 1397 := by
  have hbm : 2 ^ 1398 % 2797 = 2797 - 1 := by decide
  have hcomp := complement_of_half_mod (p := 2797) (m := 1398) (by norm_num) hbm
  have hdvd : Phi3 ∣ X ^ 1398 + (X + 1) * LC.digitPoly 1398 (bits 2797) := by
    have h := phi3_dvd_N1_of_sums (M := 466) (bits 2797) (c0 := 0) (c1 := 1) (c2 := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [LC.digitPoly] using h
  have h := linearComplexity_le_of_phi3 (p := 2797) (m := 1398) ⟨466, rfl⟩ (by norm_num) hcomp hdvd
  simpa using h

-- =====================================================================
-- 5. Сводные витрины: δ ≥ 2 (нижняя граница дефекта) и δ ≠ 1
-- =====================================================================

/-- Общий мостик: LC ≤ m−1 ⟹ δ = m+1−LC ≥ 2. -/
lemma defect_ge_two_of {m : ℕ} (hm : 1 ≤ m) (d : ℕ → F2)
    (h : LC.linearComplexity (m + m) d ≤ m - 1) :
    2 ≤ LCQuantum.defect m d := by
  unfold LCQuantum.defect
  omega

/-- Сводная витрина: для всех шести p выполнено LC ≤ m−1, т.е. δ ≥ 2. -/
theorem witness_table :
    (LC.linearComplexity 162 (bits 163) ≤ 80) ∧
    (LC.linearComplexity 348 (bits 349) ≤ 173) ∧
    (LC.linearComplexity 546 (bits 547) ≤ 272) ∧
    (LC.linearComplexity 852 (bits 853) ≤ 425) ∧
    (LC.linearComplexity 2130 (bits 2131) ≤ 1064) ∧
    (LC.linearComplexity 2796 (bits 2797) ≤ 1397) :=
  ⟨witness_163_le, witness_349_le, witness_547_le,
    witness_853_le, witness_2131_le, witness_2797_le⟩

/-- Витрины в форме дефекта: δ(p) ≥ 2 для всех шести p. -/
theorem witness_delta_ge_two :
    (2 ≤ LCQuantum.defect 81 (bits 163)) ∧
    (2 ≤ LCQuantum.defect 174 (bits 349)) ∧
    (2 ≤ LCQuantum.defect 273 (bits 547)) ∧
    (2 ≤ LCQuantum.defect 426 (bits 853)) ∧
    (2 ≤ LCQuantum.defect 1065 (bits 2131)) ∧
    (2 ≤ LCQuantum.defect 1398 (bits 2797)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact defect_ge_two_of (m := 81) (by norm_num) (bits 163) (by simpa using witness_163_le)
  · exact defect_ge_two_of (m := 174) (by norm_num) (bits 349) (by simpa using witness_349_le)
  · exact defect_ge_two_of (m := 273) (by norm_num) (bits 547) (by simpa using witness_547_le)
  · exact defect_ge_two_of (m := 426) (by norm_num) (bits 853) (by simpa using witness_853_le)
  · exact defect_ge_two_of (m := 1065) (by norm_num) (bits 2131) (by simpa using witness_2131_le)
  · exact defect_ge_two_of (m := 1398) (by norm_num) (bits 2797) (by simpa using witness_2797_le)

/-- Витрины в форме квантования: δ(p) ≠ 1 для всех шести p (следствие
`lc_quantum.quantization`; численно δ = 2 или 4). -/
theorem witness_delta_ne_one :
    (LCQuantum.defect 81 (bits 163) ≠ 1) ∧
    (LCQuantum.defect 174 (bits 349) ≠ 1) ∧
    (LCQuantum.defect 273 (bits 547) ≠ 1) ∧
    (LCQuantum.defect 426 (bits 853) ≠ 1) ∧
    (LCQuantum.defect 1065 (bits 2131) ≠ 1) ∧
    (LCQuantum.defect 1398 (bits 2797) ≠ 1) :=
  ⟨LCQuantum.defect_ne_one (m := 81) (by norm_num)
      (complement_of_half_mod (p := 163) (m := 81) (by norm_num) (by decide)),
    LCQuantum.defect_ne_one (m := 174) (by norm_num)
      (complement_of_half_mod (p := 349) (m := 174) (by norm_num) (by decide)),
    LCQuantum.defect_ne_one (m := 273) (by norm_num)
      (complement_of_half_mod (p := 547) (m := 273) (by norm_num) (by decide)),
    LCQuantum.defect_ne_one (m := 426) (by norm_num)
      (complement_of_half_mod (p := 853) (m := 426) (by norm_num) (by decide)),
    LCQuantum.defect_ne_one (m := 1065) (by norm_num)
      (complement_of_half_mod (p := 2131) (m := 1065) (by norm_num) (by decide)),
    LCQuantum.defect_ne_one (m := 1398) (by norm_num)
      (complement_of_half_mod (p := 2797) (m := 1398) (by norm_num) (by decide))⟩

end

end LcWitnesses
