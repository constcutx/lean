import Mathlib
import lc_def
import midy_general

/-!
# lc_bound.lean — граница линейной сложности: комплементарность половинок ⟹ LC ≤ m+1

Задача D2 (ROADMAP_MULTIMACHINE, theorems.md §III, Теорема A / «Универсальная лемма»):
для битового периода `(d_0,…,d_{T−1})` длины `T = 2m` (цифры 1/p в базе 2),
у которого половинки комплементарны (Миди, b = 2):

    d_{m+i} = 1 − d_i   (над F₂ то же, что d_{m+i} = 1 + d_i),    i < m,

линейная сложность ограничена:  LC ≤ m+1  (= (P+1)/2 для full reptend P = 2m+1).

МАТЕМАТИКА (F₂[x]; N = Σ_{i<T} d_i·x^i, B = x^T+1, LC = T − deg gcd(N,B)):
комплементарность даёт разложение

    N(x) = G0(x)·Q(x),   G0(x) := 1 + x + … + x^{m−1} = (x^m+1)/(x+1),   Q = (x+1)·A + x^m,

где A = Σ_{i<m} d_i·x^i. Действительно (в F₂): N = A + x^m·(A + G0) = (x^m+1)·A + x^m·G0,
а x^m+1 = (x+1)·G0 (телескоп: (x+1)·Σ_{i<m}x^i = 1 + x^m, т.к. 1+1=0).
Кроме того B = x^{2m}+1 = (x^m+1)² (характеристика 2), а x^m+1 = (x+1)·G0,
так что G0 | gcd(N,B) и deg gcd ≥ deg G0 = m−1, откуда

    LC = 2m − deg gcd(N,B) ≤ 2m − (m−1) = m+1.

Эквивалентный аннуляторный взгляд: C4 := (x+1)(x^m+1) = B/G0 аннулирует период
(C4·N = Q·B), deg C4 = m+1, и любой аннулятор имеет степень ≥ LC
(лемма `LC.annihilator_degree_ge` из lc_def.lean) ⟹ LC ≤ deg C4 = m+1.

Здесь формализованы оба маршрута (gcd-оценка и аннулятор), а итог —
`linearComplexity_le_half` (для чётного T = 2m) и `lc_bound_prime_form`
(граница (P+1)/2 в форме full-reptend P = 2m+1).

Файл импортирует только lc_def (D1): `digitPoly`, `periodPoly`, `linearComplexity`,
`Annihilates` из namespace `LC`.
-/

open scoped Polynomial BigOperators
open Polynomial

noncomputable section

namespace LCBound

/-- Коэффициентное кольцо F₂. -/
abbrev F2 : Type := ZMod 2

-- =====================================================================
-- 1. Геометрическая сумма G0(m) = Σ_{i<m} x^i и её свойства в F₂
-- =====================================================================

/-- G0(x) = 1 + x + … + x^{m−1} = (x^m+1)/(x+1) в F₂[x]. -/
def g0 (m : ℕ) : Polynomial F2 :=
  ∑ i ∈ Finset.range m, X ^ i

/-- В F₂[x] выполнено −1 = 1 (характеристика 2). -/
lemma neg_one_eq_one : (-1 : Polynomial F2) = 1 := by
  ext n
  by_cases hn : n = 0 <;> simp

/-- Вычитание единицы в F₂[x] совпадает со сложением: p − 1 = p + 1. -/
lemma sub_one_eq_add_one (p : Polynomial F2) : p - 1 = p + 1 := by
  rw [sub_eq_add_neg, neg_one_eq_one]

/-- Телескоп для геометрической суммы в любой (полу)коммутативной алгебре:
G0·(x−1) = x^m−1 (здесь через mathlib `geom_sum_mul`). -/
lemma geom_sum_mul_X (m : ℕ) : g0 m * (X - 1) = X ^ m - 1 := by
  simpa [g0] using (geom_sum_mul (x := (X : Polynomial F2)) (n := m))

/-- В F₂: (x+1)·G0(m) = x^m + 1. -/
lemma geom_plus (m : ℕ) : (X + 1) * g0 m = X ^ m + 1 := by
  rw [← sub_one_eq_add_one (p := X)]
  rw [← sub_one_eq_add_one (p := X ^ m)]
  rw [mul_comm]
  exact geom_sum_mul_X m

/-- В F₂: G0(m)·(x+1) = x^m + 1 (коммутативный вариант). -/
lemma g0_mul_X_add_one (m : ℕ) : g0 m * (X + 1) = X ^ m + 1 := by
  rw [mul_comm]
  exact geom_plus m

/-- G0(m) ≠ 0 при m ≥ 1 (иначе (x+1)·G0 = x^m+1 ≠ 0 было бы нулём). -/
lemma g0_ne_zero {m : ℕ} (hm : 1 ≤ m) : g0 m ≠ 0 := by
  intro hz
  have hprod : (X + 1) * g0 m = 0 := by rw [hz, mul_zero]
  have hB : (X ^ m + 1 : Polynomial F2) ≠ 0 := by
    simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := m) (by omega))
  apply hB
  rw [← geom_plus m]
  exact hprod

/-- deg G0(m) = m − 1 при m ≥ 1 (из (x+1)·G0 = x^m+1 и deg-формулы произведения). -/
lemma g0_natDegree {m : ℕ} (hm : 1 ≤ m) : (g0 m).natDegree = m - 1 := by
  have h1 : (X + 1 : Polynomial F2) ≠ 0 := by
    simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := 1) (by norm_num))
  have hg0 : g0 m ≠ 0 := g0_ne_zero hm
  have hdegp : (X ^ m + 1 : Polynomial F2).natDegree = m := by
    simp
  have hdeg1 : (X + 1 : Polynomial F2).natDegree = 1 := by
    simp
  have hmul : (X ^ m + 1 : Polynomial F2).natDegree =
      (X + 1 : Polynomial F2).natDegree + (g0 m).natDegree := by
    rw [← geom_plus m]
    exact Polynomial.natDegree_mul h1 hg0
  rw [hdegp, hdeg1] at hmul
  omega

/-- X^(2m) + 1 = (X^m + 1)² в F₂ (характеристика 2: (x^m−1)(x^m+1) = x^{2m}−1 и −1 = 1). -/
lemma frobenius_sq (m : ℕ) : (X : Polynomial F2) ^ (2 * m) + 1 = (X ^ m + 1) * (X ^ m + 1) := by
  rw [show 2 * m = m + m by omega]
  rw [pow_add]
  rw [← sub_one_eq_add_one (p := X ^ m * X ^ m)]
  nth_rw 1 [← sub_one_eq_add_one (p := X ^ m)]
  ring

/-- B = x^{2m}+1 = G0·C4, где C4 = (x+1)·(x^m+1). -/
lemma periodPoly_two_mul_eq (m : ℕ) :
    LC.periodPoly (2 * m) = g0 m * ((X + 1) * (X ^ m + 1)) := by
  calc
    LC.periodPoly (2 * m) = X ^ (2 * m) + 1 := by rfl
    _ = (X ^ m + 1) * (X ^ m + 1) := frobenius_sq m
    _ = (g0 m * (X + 1)) * (X ^ m + 1) := by
          nth_rw 1 [← g0_mul_X_add_one m]
    _ = g0 m * ((X + 1) * (X ^ m + 1)) := by
          rw [mul_assoc]

-- =====================================================================
-- 2. Комплементарность половинок ⟹ N = G0·Q  (разложение периода)
-- =====================================================================

/-- Разложение N по половинкам при комплементарности d_{m+i} = 1 + d_i:
N(x) = G0(m)·((x+1)·A(x) + x^m), где A = Σ_{i<m} d_i·x^i (первые m цифр). -/
lemma digitPoly_two_mul_eq {m : ℕ} {d : ℕ → F2}
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    LC.digitPoly (2 * m) d = g0 m * ((X + 1) * LC.digitPoly m d + X ^ m) := by
  unfold LC.digitPoly g0
  rw [show 2 * m = m + m by omega]
  rw [Finset.sum_range_add]
  -- вторая половина: S = x^m·(A + G0)
  have hS : (∑ i ∈ Finset.range m, C (d (m + i)) * X ^ (m + i))
      = X ^ m * ((∑ i ∈ Finset.range m, C (d i) * X ^ i) + (∑ i ∈ Finset.range m, X ^ i)) := by
    calc
      (∑ i ∈ Finset.range m, C (d (m + i)) * X ^ (m + i))
          = ∑ i ∈ Finset.range m, C (d (m + i)) * (X ^ m * X ^ i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← pow_add]
      _ = ∑ i ∈ Finset.range m, X ^ m * (C (d (m + i)) * X ^ i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ac_rfl
      _ = X ^ m * (∑ i ∈ Finset.range m, C (d (m + i)) * X ^ i) := by
            rw [Finset.mul_sum]
      _ = X ^ m * ((∑ i ∈ Finset.range m, C (d i) * X ^ i) + (∑ i ∈ Finset.range m, X ^ i)) := by
            apply congrArg (fun t => X ^ m * t)
            calc
              (∑ i ∈ Finset.range m, C (d (m + i)) * X ^ i)
                  = ∑ i ∈ Finset.range m, C (1 + d i) * X ^ i := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [hcomp i (Finset.mem_range.mp hi)]
              _ = ∑ i ∈ Finset.range m, (1 + C (d i)) * X ^ i := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [map_add, map_one]
              _ = ∑ i ∈ Finset.range m, (X ^ i + C (d i) * X ^ i) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [add_mul, one_mul]
              _ = (∑ i ∈ Finset.range m, X ^ i) + (∑ i ∈ Finset.range m, C (d i) * X ^ i) := by
                    rw [← Finset.sum_add_distrib]
              _ = (∑ i ∈ Finset.range m, C (d i) * X ^ i) + (∑ i ∈ Finset.range m, X ^ i) := by
                    ac_rfl
  rw [hS]
  -- сборка: A + x^m·(A+G0) = G0·((x+1)·A + x^m)
  let A1 : Polynomial F2 := ∑ i ∈ Finset.range m, C (d i) * X ^ i
  let G1 : Polynomial F2 := ∑ i ∈ Finset.range m, X ^ i
  change A1 + X ^ m * (A1 + G1) = G1 * ((X + 1) * A1 + X ^ m)
  have hGX : G1 * (X + 1) = X ^ m + 1 := by
    dsimp [G1]
    rw [mul_comm]
    exact geom_plus m
  calc
    A1 + X ^ m * (A1 + G1) = (X ^ m + 1) * A1 + X ^ m * G1 := by ring
    _ = (G1 * (X + 1)) * A1 + X ^ m * G1 := by rw [← hGX]
    _ = G1 * ((X + 1) * A1) + X ^ m * G1 := by rw [mul_assoc]
    _ = G1 * ((X + 1) * A1) + G1 * X ^ m := by rw [mul_comm (X ^ m) G1]
    _ = G1 * ((X + 1) * A1 + X ^ m) := by
          exact (mul_add G1 ((X + 1) * A1) (X ^ m)).symm

/-- Следствие: G0(m) | N для периода с комплементарными половинками. -/
lemma g0_dvd_digitPoly_two_mul {m : ℕ} {d : ℕ → F2}
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    g0 m ∣ LC.digitPoly (2 * m) d := by
  refine ⟨(X + 1) * LC.digitPoly m d + X ^ m, digitPoly_two_mul_eq hcomp⟩

/-- Следствие: G0(m) | x^{2m}+1 (так как x^{2m}+1 = G0·C4). -/
lemma g0_dvd_periodPoly_two_mul (m : ℕ) : g0 m ∣ LC.periodPoly (2 * m) := by
  refine ⟨(X + 1) * (X ^ m + 1), ?_⟩
  rw [periodPoly_two_mul_eq m]

-- =====================================================================
-- 3. Gcd-оценка: G0 | gcd(N, B) и deg gcd ≥ m − 1
-- =====================================================================

/-- G0(m) | gcd(N, B), где N = digitPoly(2m), B = periodPoly(2m). -/
lemma g0_dvd_gcd {m : ℕ} {d : ℕ → F2}
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    g0 m ∣ EuclideanDomain.gcd (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m)) := by
  exact EuclideanDomain.dvd_gcd (a := LC.digitPoly (2 * m) d) (b := LC.periodPoly (2 * m))
    (c := g0 m) (g0_dvd_digitPoly_two_mul hcomp) (g0_dvd_periodPoly_two_mul m)

/-- deg gcd(N, x^{2m}+1) ≥ m − 1 при комплементарности. -/
lemma gcd_natDegree_ge {m : ℕ} {d : ℕ → F2} (hm : 1 ≤ m)
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    m - 1 ≤ (EuclideanDomain.gcd (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m))).natDegree := by
  have hdvd : g0 m ∣ EuclideanDomain.gcd (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m)) :=
    g0_dvd_gcd hcomp
  have hgcd0 : EuclideanDomain.gcd (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m)) ≠ 0 := by
    intro hz
    have hd := EuclideanDomain.gcd_dvd_right (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m))
    rcases hd with ⟨c, hc⟩
    have hB0 : LC.periodPoly (2 * m) ≠ 0 := by
      simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := 2 * m) (by omega))
    apply hB0
    calc
      LC.periodPoly (2 * m) = EuclideanDomain.gcd (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m)) * c := hc
      _ = 0 := by rw [hz, zero_mul]
  have hle : (g0 m).natDegree ≤
      (EuclideanDomain.gcd (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m))).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hgcd0
  have hdeg : (g0 m).natDegree = m - 1 := g0_natDegree hm
  rwa [hdeg] at hle

-- =====================================================================
-- 4. Итоговая граница LC ≤ m + 1  (для T = 2m с комплементарными половинками)
-- =====================================================================

/-- Главная граница (универсальная лемма): для периода длины T = 2m с
комплементарными половинками d_{m+i} = 1 + d_i выполнено
LC ≤ m + 1 = T/2 + 1. -/
theorem linearComplexity_le_half {m : ℕ} {d : ℕ → F2} (hm : 1 ≤ m)
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    LC.linearComplexity (2 * m) d ≤ m + 1 := by
  unfold LC.linearComplexity
  have hle : m - 1 ≤ (EuclideanDomain.gcd (LC.digitPoly (2 * m) d) (LC.periodPoly (2 * m))).natDegree :=
    gcd_natDegree_ge hm hcomp
  omega

/-- Форма Теоремы A для full reptend: если P = 2m + 1 (т.е. T = P − 1 = 2m) и
половинки комплементарны, то LC(периода 1/P в базе 2) ≤ (P+1)/2. -/
theorem lc_bound_prime_form {p m : ℕ} {d : ℕ → F2} (hm : 1 ≤ m) (hp : p = 2 * m + 1)
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    LC.linearComplexity (p - 1) d ≤ (p + 1) / 2 := by
  have hT : p - 1 = 2 * m := by omega
  rw [hT]
  have hfrac : (p + 1) / 2 = m + 1 := by omega
  rw [hfrac]
  exact linearComplexity_le_half (m := m) (d := d) hm hcomp

-- =====================================================================
-- 5. Аннуляторный маршрут: C4 = (x+1)(x^m+1) аннулирует период
-- =====================================================================

/-- C4(x) = (x+1)·(x^m+1) ≠ 0 при m ≥ 1. -/
lemma c4_ne_zero {m : ℕ} (hm : 1 ≤ m) : (X + 1 : Polynomial F2) * (X ^ m + 1) ≠ 0 := by
  apply mul_ne_zero
  · simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := 1) (by norm_num))
  · simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := m) (by omega))

/-- Свободный член C4 равен 1 при m ≥ 1. -/
lemma c4_coeff_zero {m : ℕ} (hm : 1 ≤ m) :
    (((X + 1 : Polynomial F2) * (X ^ m + 1)).coeff 0) = (1 : F2) := by
  rw [Polynomial.mul_coeff_zero]
  have h0m : 0 ≠ m := by omega
  simp [h0m]

/-- deg C4 = m + 1 при m ≥ 1. -/
lemma c4_natDegree {m : ℕ} (hm : 1 ≤ m) :
    (((X + 1 : Polynomial F2) * (X ^ m + 1)).natDegree) = m + 1 := by
  have h1 : (X + 1 : Polynomial F2) ≠ 0 := by
    simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := 1) (by norm_num))
  have h2 : (X ^ m + 1 : Polynomial F2) ≠ 0 := by
    simpa [LC.periodPoly] using (LC.periodPoly_ne_zero (T := m) (by omega))
  rw [Polynomial.natDegree_mul h1 h2]
  have hd1 : (X + 1 : Polynomial F2).natDegree = 1 := by
    simp
  have hd2 : (X ^ m + 1 : Polynomial F2).natDegree = m := by
    simp
  rw [hd1, hd2]
  omega

/-- C4·N = Q·(x^{2m}+1): C4 аннулирует период (свидетель Q = (x+1)·A + x^m). -/
lemma c4_annihilates {m : ℕ} {d : ℕ → F2} (hm : 1 ≤ m)
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    LC.Annihilates (2 * m) d ((X + 1) * (X ^ m + 1)) := by
  let C4 : Polynomial F2 := (X + 1) * (X ^ m + 1)
  let Q : Polynomial F2 := (X + 1) * LC.digitPoly m d + X ^ m
  change LC.Annihilates (2 * m) d C4
  constructor
  · exact c4_ne_zero hm
  constructor
  · intro hz
    have hc : C4.coeff 0 = (1 : F2) := by
      simpa [C4] using (c4_coeff_zero (m := m) hm)
    rw [hc] at hz
    exact one_ne_zero hz
  · refine ⟨Q, ?_⟩
    calc
      C4 * LC.digitPoly (2 * m) d = C4 * (g0 m * Q) := by
        rw [digitPoly_two_mul_eq hcomp]
      _ = (C4 * g0 m) * Q := by
        rw [← mul_assoc]
      _ = (g0 m * C4) * Q := by
        rw [mul_comm C4 (g0 m)]
      _ = LC.periodPoly (2 * m) * Q := by
        rw [periodPoly_two_mul_eq m]
      _ = Q * LC.periodPoly (2 * m) := by
        rw [mul_comm]

/-- Аннуляторный вывод границы: любой аннулятор имеет степень ≥ LC, а C4 — аннулятор
степени m+1, значит LC ≤ m+1. -/
theorem linearComplexity_le_half_via_annihilator {m : ℕ} {d : ℕ → F2} (hm : 1 ≤ m)
    (hcomp : ∀ i, i < m → d (m + i) = 1 + d i) :
    LC.linearComplexity (2 * m) d ≤ m + 1 := by
  have hann : LC.Annihilates (2 * m) d ((X + 1) * (X ^ m + 1)) := c4_annihilates hm hcomp
  have hT : 2 * m ≠ 0 := by omega
  have hmin := (LC.linearComplexity_eq_min_annihilator (T := 2 * m) (d := d) hT).2.2
  have hle : LC.linearComplexity (2 * m) d ≤
      ((X + 1 : Polynomial F2) * (X ^ m + 1)).natDegree :=
    hmin (C := (X + 1) * (X ^ m + 1)) hann
  have hdeg : ((X + 1 : Polynomial F2) * (X ^ m + 1)).natDegree = m + 1 := c4_natDegree hm
  rwa [hdeg] at hle

-- =====================================================================
-- 6. УНИВЕРСАЛЬНАЯ ЛЕММА В PRIME-ФОРМЕ (произвольный чётный T = ord_2(p)):
--    порядок 2 по модулю p равен 2m (2^m ≡ −1 mod p автоматически, m ≥ 1)
--    ⟹ половинки периода 1/p комплементарны (Миди, b = 2) ⟹ LC ≤ m+1.
--    См. раздел III theorems.md «Универсальная лемма»; ср. `linearComplexity_le_half`
--    (лемма выше — последовательностный уровень, здесь — уровень простого p).
--    Цифры периода 1/p в базе 2 — `MidyGeneral.mg_d p 2 1` (длинное деление,
--    midy_general.lean); d_i ∈ {0,1}, их каст в F2 = ZMod 2.
-- =====================================================================

-- ---------------------------------------------------------------------
-- 6.1 Остатки длинного деления 1/p положительны (p — нечётное простое)
-- ---------------------------------------------------------------------

/-- 0 < (1·2^i) % p для нечётного простого p (p ∤ 2^i ⟹ остаток ненулевой). -/
lemma rest_pos_of_prime_ne_two {p i : ℕ} (hp : Nat.Prime p) (hne : p ≠ 2) :
    0 < (1 * 2 ^ i) % p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hnd : ¬ p ∣ 1 * 2 ^ i := by
    intro hd
    have hd2 : p ∣ 2 ^ i := by simpa using hd
    have hdiv2 : p ∣ 2 := hp.dvd_of_dvd_pow hd2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hdiv2
    omega
  have hx : (1 * 2 ^ i) % p ≠ 0 := by
    intro hz
    exact hnd ((Nat.dvd_iff_mod_eq_zero).2 hz)
  exact Nat.pos_of_ne_zero hx

/-- p ≠ 2 из 2^m % p = p − 1 (m ≥ 1): при p = 2 левая часть чётна, правая равна 1. -/
lemma prime_ne_two_of_two_pow_half_mod {p m : ℕ} (hbm : 2 ^ m % p = p - 1) (hm : 1 ≤ m) :
    p ≠ 2 := by
  intro hp2
  have hbm2 : 2 ^ m % 2 = 1 := by
    simpa [hp2] using hbm
  have hmod : 2 ^ m % 2 = 0 := by
    rcases m with _ | m
    · omega
    · rw [pow_succ, Nat.mul_mod]
      norm_num
  omega

-- ---------------------------------------------------------------------
-- 6.2 Порядок ⟹ 2^m ≡ −1 (mod p): сначала в ZMod p, затем на ℕ-уровне
-- ---------------------------------------------------------------------

/-- Порядок 2 по модулю p равен 2m (m ≥ 1) ⟹ (2 : ZMod p)^m = −1:
степень x = 2^m удовлетворяет x² = 1 в поле ZMod p, и x ≠ 1
(иначе orderOf 2 ≤ m < 2m). -/
lemma two_pow_half_eq_neg_one_of_orderOf {p m : ℕ} [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = 2 * m) (hm : 1 ≤ m) :
    (2 : ZMod p) ^ m = -1 := by
  have hx1 : (2 : ZMod p) ^ (2 * m) = 1 := by
    have h := pow_orderOf_eq_one (2 : ZMod p)
    rwa [hord] at h
  have hy2 : ((2 : ZMod p) ^ m) ^ 2 = 1 := by
    calc
      ((2 : ZMod p) ^ m) ^ 2 = (2 : ZMod p) ^ (m * 2) := by rw [pow_mul]
      _ = (2 : ZMod p) ^ (2 * m) := by rw [Nat.mul_comm m 2]
      _ = 1 := hx1
  have hsq := (sq_eq_one_iff.mp hy2)
  rcases hsq with h1 | hneg1
  · exfalso
    have hle : orderOf (2 : ZMod p) ≤ m := orderOf_le_of_pow_eq_one (by omega : 0 < m) h1
    rw [hord] at hle
    omega
  · exact hneg1

/-- ℕ-уровень: порядок 2 по модулю p равен 2m ⟹ 2^m % p = p − 1. -/
lemma two_pow_half_mod_eq_pred_of_orderOf {p m : ℕ} [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = 2 * m) (hm : 1 ≤ m) :
    2 ^ m % p = p - 1 := by
  have hneg1 : (2 : ZMod p) ^ m = -1 := two_pow_half_eq_neg_one_of_orderOf hord hm
  have hzmod : ((2 ^ m : ℕ) : ZMod p) = -1 := by
    norm_num at hneg1 ⊢
    exact hneg1
  have hp : Nat.Prime p := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have hx1 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    calc
      ((p - 1 : ℕ) : ZMod p) + 1 = (((p - 1) + 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_one]
      _ = (p : ZMod p) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ = 0 := ZMod.natCast_self p
  have hxneg : ((p - 1 : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hx1
  have hneg : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := hxneg.symm
  have hv : (-1 : ZMod p).val = p - 1 := by
    rw [hneg, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hcong := congrArg ZMod.val hzmod
  rw [ZMod.val_natCast, hv] at hcong
  exact hcong

-- ---------------------------------------------------------------------
-- 6.3 Комплементарность цифр периода 1/p (Миди, b=2) ⟹ применение леммы
-- ---------------------------------------------------------------------

/-- 2^m ≡ −1 (mod p) ⟹ половинки периода 1/p (база 2) комплементарны в F₂:
(mg_d p 2 1 (m+i) : F2) = 1 + (mg_d p 2 1 i : F2) при i < m. -/
lemma mg_digit_complementary {p m : ℕ} [Fact p.Prime] (hbm : 2 ^ m % p = p - 1)
    (hm : 1 ≤ m) :
    ∀ i, i < m → (MidyGeneral.mg_d p 2 1 (m + i) : F2) =
      1 + (MidyGeneral.mg_d p 2 1 i : F2) := by
  have hp : Nat.Prime p := Fact.out
  have hp0 : 0 < p := hp.pos
  have hne2 : p ≠ 2 := prime_ne_two_of_two_pow_half_mod hbm hm
  have hrestpos : ∀ i : ℕ, 0 < MidyGeneral.mg_r p 2 1 i := by
    intro i
    unfold MidyGeneral.mg_r
    exact (rest_pos_of_prime_ne_two (p := p) (i := i) hp hne2)
  have hres : ∀ i, i < m → MidyGeneral.mg_r p 2 1 (m + i) = p - MidyGeneral.mg_r p 2 1 i := by
    intro i hi
    exact MidyGeneral.mg_rest_half p 2 1 m i hp0 hbm (hrestpos i)
      (MidyGeneral.mg_rest_mod_lt p 2 1 i hp0)
  have hpos : ∀ i, i < m + 1 → 0 < MidyGeneral.mg_r p 2 1 i := by
    intro i hi
    exact hrestpos i
  have hcomp := MidyGeneral.mg_complement p 2 1 m (by norm_num : 0 < 2) hp0 hres hpos
  intro i hi
  have hc := hcomp i hi
  rw [hc]
  have hn : 2 - 1 - MidyGeneral.mg_d p 2 1 i = 1 - MidyGeneral.mg_d p 2 1 i := by omega
  rw [hn]
  have hdlt : MidyGeneral.mg_d p 2 1 i < 2 :=
    MidyGeneral.mg_digit_lt p 2 1 i (by norm_num : 0 < 2) hp0
  have hd01 : MidyGeneral.mg_d p 2 1 i = 0 ∨ MidyGeneral.mg_d p 2 1 i = 1 := by omega
  rcases hd01 with hd0 | hd1
  · rw [hd0]
    rw [Nat.sub_zero, Nat.cast_zero, Nat.cast_one]
    simp
  · rw [hd1]
    rw [Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    rw [show (1 : F2) + 1 = 0 by decide]

-- ---------------------------------------------------------------------
-- 6.4 Итоговые теоремы (универсальная лемма)
-- ---------------------------------------------------------------------

/-- Универсальная лемма (nat-форма): если период цифр 1/p в базе 2 равен
T = 2m и 2^m ≡ −1 (mod p) (2^m % p = p − 1), то LC(1/p) ≤ m + 1 = T/2 + 1. -/
theorem lc_bound_prime_half_mod {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hbm : 2 ^ m % p = p - 1) :
    LC.linearComplexity (2 * m) (fun i : ℕ => (MidyGeneral.mg_d p 2 1 i : F2)) ≤ m + 1 := by
  exact linearComplexity_le_half (m := m)
    (d := fun i : ℕ => (MidyGeneral.mg_d p 2 1 i : F2)) hm (mg_digit_complementary hbm hm)

/-- **УНИВЕРСАЛЬНАЯ ЛЕММА** (theorems.md §III): для ЛЮБОГО простого p (не только
full-рептенда) с чётным T = ord_2(p) = 2m (база 2; 2^m ≡ −1 mod p выполняется
автоматически, см. `two_pow_half_mod_eq_pred_of_orderOf`) линейная сложность
периода 1/p ограничена: LC ≤ m + 1 = T/2 + 1. -/
theorem lc_bound_any_even_T {p m : ℕ} [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = 2 * m) (hm : 1 ≤ m) :
    LC.linearComplexity (2 * m) (fun i : ℕ => (MidyGeneral.mg_d p 2 1 i : F2)) ≤ m + 1 := by
  exact lc_bound_prime_half_mod hm (two_pow_half_mod_eq_pred_of_orderOf hord hm)

/-- Вариант в форме «порядок равен T, T чётно»: T = ord_2(p) = 2m, LC ≤ m+1 = T/2+1. -/
theorem lc_bound_prime_even_period {p m T : ℕ} [Fact p.Prime]
    (hord : orderOf (2 : ZMod p) = T) (hT : T = 2 * m) (hm : 1 ≤ m) :
    LC.linearComplexity T (fun i : ℕ => (MidyGeneral.mg_d p 2 1 i : F2)) ≤ m + 1 := by
  have hord' : orderOf (2 : ZMod p) = 2 * m := by
    rw [hT] at hord
    exact hord
  rw [hT]
  exact lc_bound_any_even_T hord' hm

-- ---------------------------------------------------------------------
-- 6.5 Свидетели (half-рептенды/произвольные чётные периоды, b = 2)
--    python-проверка реальной LC для p < 200: 31 простое с чётным ord_2 и
--    2^m ≡ −1, все LC ≤ m+1; равенство LC = m+1 у p ∈ {3,5,11,13,17,19,37,41,43,…},
--    строгое LC < m+1 у p = 29 (LC 12 ≤ 15), p = 163 (80 ≤ 82), p = 197 (96 ≤ 99).
-- ---------------------------------------------------------------------

instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- Свидетель: p = 43 (полупериод 1/43 в базе 2: T = ord_2(43) = 14 = 2·7,
2^7 = 128 ≡ −1 mod 43), LC(1/43) ≤ 8 = m+1 (python: реальная LC = 8). -/
example : LC.linearComplexity 14 (fun i : ℕ => (MidyGeneral.mg_d 43 2 1 i : F2)) ≤ 8 := by
  have hord : orderOf (2 : ZMod 43) = 2 * 7 := by
    rw [orderOf_eq_iff (x := (2 : ZMod 43)) (n := 14) (by norm_num : 0 < 14)]
    constructor
    · decide
    · intro k hk hk0
      interval_cases k <;> decide
  have hb := lc_bound_any_even_T (p := 43) (m := 7) hord (by norm_num : 1 ≤ 7)
  simpa using hb

/-- Свидетель: p = 11 (full-рептенд: T = 10 = 2·5, 2^5 = 32 ≡ −1 mod 11),
LC(1/11) ≤ 6 (python: реальная LC = 6 = m+1). -/
example : LC.linearComplexity 10 (fun i : ℕ => (MidyGeneral.mg_d 11 2 1 i : F2)) ≤ 6 := by
  have hord : orderOf (2 : ZMod 11) = 2 * 5 := by
    rw [orderOf_eq_iff (x := (2 : ZMod 11)) (n := 10) (by norm_num : 0 < 10)]
    constructor
    · decide
    · intro k hk hk0
      interval_cases k <;> decide
  have hb := lc_bound_any_even_T (p := 11) (m := 5) hord (by norm_num : 1 ≤ 5)
  simpa using hb

/-- Свидетель: p = 29 (T = 28 = 2·14, 2^14 ≡ −1 mod 29), LC(1/29) ≤ 15
(python: реальная LC = 12 < 15 — строгий случай δ ≥ 2). -/
example : LC.linearComplexity 28 (fun i : ℕ => (MidyGeneral.mg_d 29 2 1 i : F2)) ≤ 15 := by
  have hord : orderOf (2 : ZMod 29) = 2 * 14 := by
    rw [orderOf_eq_iff (x := (2 : ZMod 29)) (n := 28) (by norm_num : 0 < 28)]
    constructor
    · decide
    · intro k hk hk0
      interval_cases k <;> decide
  have hb := lc_bound_any_even_T (p := 29) (m := 14) hord (by norm_num : 1 ≤ 14)
  simpa using hb

end LCBound
