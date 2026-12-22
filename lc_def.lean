import Mathlib

/-!
# lc_def.lean — линейная сложность (LC) битового периода через gcd в F₂[X]

Задача D1 (ROADMAP_MULTIMACHINE): для периода `T` битовой последовательности
`d : ℕ → ZMod 2` (цифры 1/p в базе 2) положим

  N(x) = Σ_{i<T} d_i·x^i ∈ F₂[x],        B(x) = x^T + 1,

тогда линейная сложность

  LC = T − deg gcd(N(x), B(x)).

Ниже:
* определения `digitPoly`, `periodPoly`, `linearComplexity`, `Annihilates`;
* `gcdQuotB T d` — канонический аннулятор (частное B/g, g = gcd N B);
* (a) `gcd_annihilates`: C₀ = B/g аннулирует период;
* (b) `gcd_annihilator_deg`: deg C₀ = T − deg g;
* (c) `annihilator_degree_ge`: любой аннулятор имеет степень ≥ T − deg g;
* итог: `linearComplexity_annihilator_characterization`.
-/

open scoped Polynomial BigOperators
open Polynomial

noncomputable section

namespace LC

/-- Коэффициентное кольцо F₂. -/
abbrev F2 : Type := ZMod 2

/-- Полиномиальное представление периода: N(x) = Σ_{i<T} d_i·x^i ∈ F₂[x]. -/
def digitPoly (T : ℕ) (d : ℕ → F2) : Polynomial F2 :=
  ∑ i ∈ Finset.range T, Polynomial.C (d i) * Polynomial.X ^ i

/-- B(x) = x^T + 1 (в F₂ вычитание совпадает со сложением). -/
def periodPoly (T : ℕ) : Polynomial F2 := Polynomial.X ^ T + 1

/-- Линейная сложность периода: T − deg gcd(N, x^T+1). -/
def linearComplexity (T : ℕ) (d : ℕ → F2) : ℕ :=
  T - (EuclideanDomain.gcd (digitPoly T d) (periodPoly T)).natDegree

/-- `C` аннулирует период `(d_0,…,d_{T−1})` длины `T`:
`C ≠ 0`, `C(0) ≠ 0` и `C·N = Q·(x^T+1)` для некоторого `Q`. -/
def Annihilates (T : ℕ) (d : ℕ → F2) (C : Polynomial F2) : Prop :=
  C ≠ 0 ∧ C.coeff 0 ≠ 0 ∧ ∃ Q : Polynomial F2, C * digitPoly T d = Q * periodPoly T

-- =====================================================================
-- Простые факты о периодическом полиноме B(x) = x^T + 1
-- =====================================================================

/-- Свободный член x^T + 1 равен 1 при T ≠ 0. -/
lemma periodPoly_coeff_zero {T : ℕ} (hT : T ≠ 0) : (periodPoly T).coeff 0 = (1 : F2) := by
  unfold periodPoly
  have h0 : 0 ≠ T := by omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one, ite_eq_right h0]
  simp

/-- x^T + 1 ≠ 0 при T ≠ 0. -/
lemma periodPoly_ne_zero {T : ℕ} (hT : T ≠ 0) : periodPoly T ≠ 0 := by
  intro hz
  have hc := periodPoly_coeff_zero (T := T) hT
  rw [hz] at hc
  simp at hc

/-- deg (x^T + 1) = T. -/
lemma periodPoly_natDegree (T : ℕ) : (periodPoly T).natDegree = T := by
  unfold periodPoly
  rw [show (1 : Polynomial F2) = Polynomial.C (1 : F2) by simp]
  exact Polynomial.natDegree_X_pow_add_C (n := T) (r := (1 : F2))

-- =====================================================================
-- Частные gcd: N = g·a, B = g·b, где g = gcd N B
-- =====================================================================

/-- Частное B/g: свидетель деления `g ∣ B` (g = gcd N B). -/
def gcdQuotB (T : ℕ) (d : ℕ → F2) : Polynomial F2 := by
  classical
  exact Classical.choose (EuclideanDomain.gcd_dvd_right (digitPoly T d) (periodPoly T))

/-- Частное N/g: свидетель деления `g ∣ N` (g = gcd N B). -/
def gcdQuotN (T : ℕ) (d : ℕ → F2) : Polynomial F2 := by
  classical
  exact Classical.choose (EuclideanDomain.gcd_dvd_left (digitPoly T d) (periodPoly T))

/-- Спецификация gcdQuotB: periodPoly T = g · gcdQuotB T d. -/
lemma gcdQuotB_spec (T : ℕ) (d : ℕ → F2) :
    periodPoly T =
      EuclideanDomain.gcd (digitPoly T d) (periodPoly T) * gcdQuotB T d := by
  classical
  exact Classical.choose_spec (EuclideanDomain.gcd_dvd_right (digitPoly T d) (periodPoly T))

/-- Спецификация gcdQuotN: digitPoly T d = g · gcdQuotN T d. -/
lemma gcdQuotN_spec (T : ℕ) (d : ℕ → F2) :
    digitPoly T d =
      EuclideanDomain.gcd (digitPoly T d) (periodPoly T) * gcdQuotN T d := by
  classical
  exact Classical.choose_spec (EuclideanDomain.gcd_dvd_left (digitPoly T d) (periodPoly T))

-- =====================================================================
-- (a) C₀ = (x^T+1)/g аннулирует период:
--     C₀·N = (N/g)·(x^T+1), в частности C₀·N кратен x^T+1.
-- =====================================================================

lemma gcdQuotB_annihilates_aux (T : ℕ) (d : ℕ → F2) :
    gcdQuotB T d * digitPoly T d = gcdQuotN T d * periodPoly T := by
  classical
  let g : Polynomial F2 := EuclideanDomain.gcd (digitPoly T d) (periodPoly T)
  have hN : digitPoly T d = g * gcdQuotN T d := by
    simpa [g] using gcdQuotN_spec T d
  have hB : periodPoly T = g * gcdQuotB T d := by
    simpa [g] using gcdQuotB_spec T d
  calc
    gcdQuotB T d * digitPoly T d = gcdQuotB T d * (g * gcdQuotN T d) := by rw [hN]
    _ = gcdQuotN T d * (g * gcdQuotB T d) := by ring
    _ = gcdQuotN T d * periodPoly T := by rw [← hB]

/-- (a) Канонический аннулятор C₀ = (x^T+1)/g: C₀ ≠ 0, C₀(0) ≠ 0 и
`C₀·N` кратен x^T+1. -/
lemma gcd_annihilates {T : ℕ} {d : ℕ → F2} (hT : T ≠ 0) :
    Annihilates T d (gcdQuotB T d) := by
  constructor
  · intro hz
    apply periodPoly_ne_zero hT
    rw [gcdQuotB_spec T d, hz, mul_zero]
  · constructor
    · intro hz
      have hcB : (periodPoly T).coeff 0 = (1 : F2) := periodPoly_coeff_zero hT
      have hprod :
          ((EuclideanDomain.gcd (digitPoly T d) (periodPoly T)) * gcdQuotB T d).coeff 0 =
            (1 : F2) := by
        rw [← gcdQuotB_spec T d]
        exact hcB
      have hm : (EuclideanDomain.gcd (digitPoly T d) (periodPoly T)).coeff 0 *
            (gcdQuotB T d).coeff 0 = (1 : F2) := by
        rw [Polynomial.mul_coeff_zero] at hprod
        exact hprod
      rw [hz, mul_zero] at hm
      exact one_ne_zero hm.symm
    · refine ⟨gcdQuotN T d, gcdQuotB_annihilates_aux T d⟩

-- =====================================================================
-- (b) deg C₀ = T − deg g
-- =====================================================================

/-- (b) deg ( (x^T+1)/g ) = T − deg g, где g = gcd N B. -/
lemma gcd_annihilator_deg {T : ℕ} {d : ℕ → F2} (hT : T ≠ 0) :
    (gcdQuotB T d).natDegree =
      T - (EuclideanDomain.gcd (digitPoly T d) (periodPoly T)).natDegree := by
  classical
  let g : Polynomial F2 := EuclideanDomain.gcd (digitPoly T d) (periodPoly T)
  let b : Polynomial F2 := gcdQuotB T d
  change b.natDegree = T - g.natDegree
  have hB0 : periodPoly T ≠ 0 := periodPoly_ne_zero hT
  have hB : periodPoly T = g * b := by
    simpa [g, b] using gcdQuotB_spec T d
  have hg0 : g ≠ 0 := by
    intro hgz
    apply hB0
    calc
      periodPoly T = g * b := hB
      _ = 0 := by rw [hgz]; simp
  have hb0 : b ≠ 0 := by
    intro hbz
    apply hB0
    calc
      periodPoly T = g * b := hB
      _ = 0 := by rw [hbz]; simp
  have hdegB : (periodPoly T).natDegree = g.natDegree + b.natDegree := by
    rw [hB]
    exact Polynomial.natDegree_mul hg0 hb0
  have hgl : g.natDegree ≤ (periodPoly T).natDegree := by
    exact Polynomial.natDegree_le_of_dvd ⟨b, hB⟩ hB0
  have htmp : b.natDegree = (periodPoly T).natDegree - g.natDegree := by
    omega
  calc
    b.natDegree = (periodPoly T).natDegree - g.natDegree := htmp
    _ = T - g.natDegree := by rw [periodPoly_natDegree T]

-- =====================================================================
-- (c) Минимальность: любой аннулятор имеет степень ≥ T − deg g
-- =====================================================================

/-- (c) Если `C` аннулирует период, то deg C ≥ T − deg gcd(N, x^T+1). -/
lemma annihilator_degree_ge {T : ℕ} {d : ℕ → F2} (hT : T ≠ 0) {C : Polynomial F2}
    (hAnn : Annihilates T d C) :
    T - (EuclideanDomain.gcd (digitPoly T d) (periodPoly T)).natDegree ≤ C.natDegree := by
  classical
  let g : Polynomial F2 := EuclideanDomain.gcd (digitPoly T d) (periodPoly T)
  let a : Polynomial F2 := gcdQuotN T d
  let b : Polynomial F2 := gcdQuotB T d
  change T - g.natDegree ≤ C.natDegree
  rcases hAnn with ⟨hC0, hC00, Q, hCQ⟩
  have hB0 : periodPoly T ≠ 0 := periodPoly_ne_zero hT
  have hN : digitPoly T d = g * a := by
    simpa [g, a] using gcdQuotN_spec T d
  have hB : periodPoly T = g * b := by
    simpa [g, b] using gcdQuotB_spec T d
  have hg0 : g ≠ 0 := by
    intro hgz
    apply hB0
    calc
      periodPoly T = g * b := hB
      _ = 0 := by rw [hgz]; simp
  have hb0 : b ≠ 0 := by
    intro hbz
    apply hB0
    calc
      periodPoly T = g * b := hB
      _ = 0 := by rw [hbz]; simp
  -- сокращаем g в C·(g·a) = Q·(g·b): получаем C·a = Q·b
  have hCa : C * a = Q * b := by
    apply mul_left_cancel₀ hg0
    calc
      g * (C * a) = C * (g * a) := by ring
      _ = C * digitPoly T d := by rw [hN]
      _ = Q * periodPoly T := hCQ
      _ = Q * (g * b) := by rw [hB]
      _ = g * (Q * b) := by ring
  -- любой общий делитель a и b является единицей
  have hcd_unit : ∀ ⦃p : Polynomial F2⦄, p ∣ a → p ∣ b → IsUnit p := by
    intro p hpa hpb
    have h1 : g * p ∣ digitPoly T d := by
      rcases hpa with ⟨e, he⟩
      refine ⟨e, ?_⟩
      calc
        digitPoly T d = g * a := hN
        _ = g * (p * e) := by rw [he]
        _ = (g * p) * e := by rw [mul_assoc]
    have h2 : g * p ∣ periodPoly T := by
      rcases hpb with ⟨e, he⟩
      refine ⟨e, ?_⟩
      calc
        periodPoly T = g * b := hB
        _ = g * (p * e) := by rw [he]
        _ = (g * p) * e := by rw [mul_assoc]
    have hgp_g : g * p ∣ g := by
      change g * p ∣ EuclideanDomain.gcd (digitPoly T d) (periodPoly T)
      exact EuclideanDomain.dvd_gcd (a := digitPoly T d) (b := periodPoly T) (c := g * p) h1 h2
    rcases hgp_g with ⟨w, hw⟩
    have hcancel : g * (1 : Polynomial F2) = g * (p * w) := by
      calc
        g * 1 = g := by rw [mul_one]
        _ = (g * p) * w := hw
        _ = g * (p * w) := by rw [mul_assoc]
    have h1w : (1 : Polynomial F2) = p * w := mul_left_cancel₀ hg0 hcancel
    refine ⟨⟨p, w, h1w.symm, ?_⟩, rfl⟩
    rw [mul_comm]
    exact h1w.symm
  -- значит gcd(a,b) — единица, т.е. IsCoprime a b
  have hab_coprime : IsCoprime a b := by
    have hu : IsUnit (EuclideanDomain.gcd a b) :=
      hcd_unit (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
    exact (EuclideanDomain.gcd_isUnit_iff).1 hu
  -- Евклидова лемма: b ∣ C·a и IsCoprime b a ⇒ b ∣ C
  have hbC : b ∣ C := by
    apply (IsCoprime.dvd_of_dvd_mul_left (x := b) (y := a) (z := C) (IsCoprime.symm hab_coprime))
    rw [mul_comm a C]
    refine ⟨Q, ?_⟩
    calc
      C * a = Q * b := hCa
      _ = b * Q := by rw [mul_comm]
  -- степени: deg b ≤ deg C, deg b = deg B − deg g = T − deg g
  have hdegC : b.natDegree ≤ C.natDegree := by
    exact Polynomial.natDegree_le_of_dvd hbC hC0
  have hdegB : (periodPoly T).natDegree = g.natDegree + b.natDegree := by
    rw [hB]
    exact Polynomial.natDegree_mul hg0 hb0
  have hgl : g.natDegree ≤ (periodPoly T).natDegree := by
    exact Polynomial.natDegree_le_of_dvd ⟨b, hB⟩ hB0
  have htmp : b.natDegree = (periodPoly T).natDegree - g.natDegree := by
    omega
  calc
    T - g.natDegree = (periodPoly T).natDegree - g.natDegree := by rw [periodPoly_natDegree T]
    _ = b.natDegree := htmp.symm
    _ ≤ C.natDegree := hdegC

-- =====================================================================
-- Итог: характеристика linearComplexity через аннуляторы
-- =====================================================================

/-- Итоговая характеристика: канонический аннулятор C₀ = (x^T+1)/g имеет степень
ровно `linearComplexity T d`, и любой аннулятор имеет степень не меньше. -/
theorem linearComplexity_eq_min_annihilator {T : ℕ} {d : ℕ → F2} (hT : T ≠ 0) :
    Annihilates T d (gcdQuotB T d) ∧
      (gcdQuotB T d).natDegree = linearComplexity T d ∧
      ∀ ⦃C : Polynomial F2⦄, Annihilates T d C → linearComplexity T d ≤ C.natDegree := by
  constructor
  · exact gcd_annihilates hT
  constructor
  · simpa [linearComplexity] using gcd_annihilator_deg (T := T) (d := d) hT
  · intro C hC
    simpa [linearComplexity] using annihilator_degree_ge (T := T) (d := d) hT (C := C) hC

end LC
