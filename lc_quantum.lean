import lc_def

/-!
# lc_quantum.lean — квантование дефекта δ (задача D3)

Задача D3 (ROADMAP_MULTIMACHINE; theorems.md §III теорема B / CODE1_report §3.6):
«P ≡ 3 mod 8 ⟹ δ ≥ 2 (x+1 ∤ N)». Точная формализуемая версия (hlc_check §5,
CODE1_report «Теорема B (дефект δ ≥ 2, доказана)»):

Пусть период битов d : ℕ → F₂ длины T = m+m комплементарен (Midy, b=2):
d_{i+m} = 1 − d_i для всех i < m. Тогда (обозначения lc_def):

  N(x) = Σ_{i<T} d_i·x^i = G0(x)·N1(x),   G0 = 1+x+…+x^{m−1} = (x^m+1)/(x+1),
  N1(x) = x^m + (1+x)·A(x),               A = первые m бит,

причём N1(1) = 1, поэтому x+1 ∤ N1; при нечётном m (случай P ≡ 3 mod 8:
v₂(T) = v₂(p−1) = 1, вес периода m нечётен) N(1) = 1 и x+1 ∤ N.
Из структуры x^{m+m}+1 = (x+1)²·G0² и deg G0 = m−1 следует (теорема
`quantization`): deg gcd(N, x^{m+m}+1) ≠ m, т.е. δ = deg gcd − (m−1) ≠ 1
(δ ∈ {0} ∪ [2, ∞)): линейная сложность LC = T − deg gcd не принимает значение m,
т.е. LC = m+1 (δ = 0, «4-отвода») либо LC ≤ m−1 (δ ≥ 2). Доказательство общее:
работает для ЛЮБОГО комплементарного периода (m ≥ 1), не только P ≡ 3 mod 8.
-/

open scoped Polynomial BigOperators
open Polynomial

noncomputable section

namespace LCQuantum

-- =====================================================================
-- F₂-помощники (ZMod 2: два элемента; характеристика 2)
-- =====================================================================

/-- В F₂ только два элемента. -/
lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hxv : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  have hlt : x.val < 2 := ZMod.val_lt x
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h | h
  · left; rw [← hxv, h]; simp
  · right; rw [← hxv, h]; simp

/-- 2 = 0 в F₂. -/
lemma two_zmod : (2 : ZMod 2) = 0 := by
  exact ZMod.natCast_self (n := 2)

/-- x + x = 0 в F₂. -/
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, two_zmod]
  simp

/-- В F₂ минус совпадает с плюсом. -/
lemma f2_neg (x : ZMod 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact zmod2_add_self x

/-- В F₂: 1 − x = 1 + x. -/
lemma f2_one_sub (x : ZMod 2) : 1 - x = 1 + x := by
  rw [sub_eq_add_neg, f2_neg]

/-- Нечётное число, приведённое в F₂, равно 1. -/
lemma natCast_odd_eq_one {m : ℕ} (hm : Odd m) : (m : ZMod 2) = 1 := by
  have hm2 : m % 2 = 1 := (Nat.odd_iff).1 hm
  have hcast : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq m 2).symm
  rw [hcast, hm2]
  norm_num

-- =====================================================================
-- Характеристика 2 в кольце многочленов над F₂
-- =====================================================================

/-- p + p = 0 для любого многочлена над F₂. -/
lemma poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext i
  rw [Polynomial.coeff_add]
  exact zmod2_add_self (p.coeff i)

/-- −p = p для любого многочлена над F₂. -/
lemma poly_neg (p : Polynomial (ZMod 2)) : -p = p := by
  ext i
  rw [Polynomial.coeff_neg]
  exact f2_neg (p.coeff i)

-- =====================================================================
-- eval-факты
-- =====================================================================

/-- N(1) = сумма цифр. -/
lemma digitPoly_eval_one (T : ℕ) (d : ℕ → ZMod 2) :
    eval 1 (LC.digitPoly T d) = ∑ i ∈ Finset.range T, d i := by
  unfold LC.digitPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp

/-- X+1 | f  ⟹  f(1) = 0. -/
lemma eval_one_eq_zero_of_dvd_X_add_one {f : Polynomial (ZMod 2)}
    (h : X + (1 : Polynomial (ZMod 2)) ∣ f) :
    eval 1 f = 0 := by
  rcases h with ⟨q, rfl⟩
  rw [Polynomial.eval_mul]
  have hX : eval 1 (X + (1 : Polynomial (ZMod 2))) = (0 : ZMod 2) := by
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact zmod2_add_self (1 : ZMod 2)
  rw [hX, zero_mul]

/-- X | f  ⟹  f(0) = 0. -/
lemma eval_zero_eq_zero_of_dvd_X {f : Polynomial (ZMod 2)} (h : X ∣ f) :
    eval 0 f = 0 := by
  rcases h with ⟨q, rfl⟩
  rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

/-- f(1) ≠ 0  ⟹  x+1 ∤ f. -/
lemma X_add_one_not_dvd_of_eval_one_ne_zero {f : Polynomial (ZMod 2)}
    (h : eval 1 f ≠ 0) : ¬ (X + (1 : Polynomial (ZMod 2))) ∣ f := by
  intro hd
  exact h (eval_one_eq_zero_of_dvd_X_add_one hd)

-- =====================================================================
-- G0(x) = 1 + x + … + x^{m−1} = (x^m+1)/(x+1)
-- =====================================================================

/-- G0 = 1+x+…+x^{m−1}. -/
def G0 (m : ℕ) : Polynomial (ZMod 2) :=
  LC.digitPoly m (fun _ : ℕ => (1 : ZMod 2))

/-- (x+1)·G0 = x^m + 1 (характеристика 2). -/
lemma geom_sum_mul (m : ℕ) :
    (X + (1 : Polynomial (ZMod 2))) * G0 m = X ^ m + (1 : Polynomial (ZMod 2)) := by
  induction m with
  | zero =>
      simp [G0, LC.digitPoly, poly_add_self]
  | succ m ih =>
      have hG : G0 (m + 1) = G0 m + X ^ m := by
        unfold G0 LC.digitPoly
        rw [Finset.sum_range_succ]
        congr 1
        rw [Polynomial.C_1, one_mul]
      have hXm : (X + (1 : Polynomial (ZMod 2))) * X ^ m =
          X ^ (m + 1) + X ^ m := by
        rw [add_mul, one_mul, ← pow_succ']
      calc
        (X + (1 : Polynomial (ZMod 2))) * G0 (m + 1) =
            (X + (1 : Polynomial (ZMod 2))) * (G0 m + X ^ m) := by rw [hG]
        _ = (X + (1 : Polynomial (ZMod 2))) * G0 m +
            (X + (1 : Polynomial (ZMod 2))) * X ^ m := by rw [mul_add]
        _ = (X ^ m + (1 : Polynomial (ZMod 2))) + (X ^ (m + 1) + X ^ m) := by
          rw [ih, hXm]
        _ = X ^ (m + 1) + (1 : Polynomial (ZMod 2)) := by
          calc
            (X ^ m + 1) + (X ^ (m + 1) + X ^ m) = (X ^ m + X ^ m) + (1 + X ^ (m + 1)) := by
              ring
            _ = 1 + X ^ (m + 1) := by rw [poly_add_self (X ^ m), zero_add]
            _ = X ^ (m + 1) + 1 := by rw [add_comm]

/-- G0(m) ≠ 0 при m ≥ 1. -/
lemma G0_ne_zero {m : ℕ} (hm : 0 < m) : G0 m ≠ 0 := by
  intro hz
  have hg := geom_sum_mul m
  rw [hz, mul_zero] at hg
  have hne : X ^ m + (1 : Polynomial (ZMod 2)) ≠ 0 := by
    simpa [Polynomial.C_1] using
      (Polynomial.X_pow_add_C_ne_zero (n := m) hm (1 : ZMod 2))
  exact hne hg.symm

/-- deg G0 = m − 1 при m ≥ 1. -/
lemma G0_natDegree {m : ℕ} (hm : 0 < m) : (G0 m).natDegree = m - 1 := by
  have hg := geom_sum_mul m
  have hG0 : G0 m ≠ 0 := G0_ne_zero hm
  have hX1 : X + (1 : Polynomial (ZMod 2)) ≠ 0 :=
    Polynomial.X_add_C_ne_zero (1 : ZMod 2)
  have hmul := Polynomial.natDegree_mul hX1 hG0
  have hrhs : (X ^ m + (1 : Polynomial (ZMod 2))).natDegree = m := by
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_X_pow_add_C (n := m) (r := (1 : ZMod 2))
  have hnd : (X + (1 : Polynomial (ZMod 2))).natDegree + (G0 m).natDegree = m := by
    calc
      (X + 1).natDegree + (G0 m).natDegree = ((X + 1) * G0 m).natDegree := by
        rw [hmul]
      _ = (X ^ m + 1).natDegree := by rw [hg]
      _ = m := hrhs
  have hXnd : (X + (1 : Polynomial (ZMod 2))).natDegree = 1 := by
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_X_add_C (1 : ZMod 2)
  omega

/-- G0(0) = 1 (свободный член равен 1). -/
lemma G0_eval_zero {m : ℕ} (hm : 0 < m) : eval 0 (G0 m) = (1 : ZMod 2) := by
  unfold G0 LC.digitPoly
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single (0 : ℕ)]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp
  · intro b hb hb0
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [zero_pow hb0]
    simp
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hm))

-- =====================================================================
-- N1(x) = x^m + (1+x)·A, структура N = G0·N1 при комплементарности
-- =====================================================================

/-- N1(x) = x^m + (1+x)·A, где A = первые m бит. -/
def N1 (m : ℕ) (d : ℕ → ZMod 2) : Polynomial (ZMod 2) :=
  X ^ m + (X + (1 : Polynomial (ZMod 2))) * LC.digitPoly m d

/-- X^m · (Σ f_i x^i) = Σ f_i x^{i+m}. -/
lemma digitPoly_half_shift (m : ℕ) (f : ℕ → ZMod 2) :
    X ^ m * LC.digitPoly m f = ∑ i ∈ Finset.range m, C (f i) * X ^ (i + m) := by
  unfold LC.digitPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    X ^ m * (C (f i) * X ^ i) = C (f i) * (X ^ m * X ^ i) := by ring
    _ = C (f i) * X ^ (m + i) := by rw [← pow_add]
    _ = C (f i) * X ^ (i + m) := by rw [Nat.add_comm m i]

/-- digitPoly (m+m) d = A + x^m·(сдвинутая вторая половина). -/
lemma digitPoly_range_add (m : ℕ) (d : ℕ → ZMod 2) :
    LC.digitPoly (m + m) d =
      LC.digitPoly m d + X ^ m * LC.digitPoly m (fun i => d (i + m)) := by
  calc
    LC.digitPoly (m + m) d = ∑ i ∈ Finset.range (m + m), C (d i) * X ^ i := by rfl
    _ = (∑ i ∈ Finset.range m, C (d i) * X ^ i) +
        (∑ i ∈ Finset.range m, C (d (m + i)) * X ^ (m + i)) := by
      rw [Finset.sum_range_add]
    _ = (∑ i ∈ Finset.range m, C (d i) * X ^ i) +
        (∑ i ∈ Finset.range m, C (d (i + m)) * X ^ (i + m)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.add_comm m i]
    _ = LC.digitPoly m d + X ^ m * LC.digitPoly m (fun i => d (i + m)) := by
      rw [digitPoly_half_shift m (fun i => d (i + m))]
      rfl

/-- Комплементарность ⟹ вторая половина = G0 − A. -/
lemma half_complement (m : ℕ) (d : ℕ → ZMod 2)
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) :
    LC.digitPoly m (fun i => d (i + m)) = G0 m - LC.digitPoly m d := by
  rw [show LC.digitPoly m (fun i => d (i + m)) =
      ∑ i ∈ Finset.range m, C (d (i + m)) * X ^ i by rfl]
  unfold G0
  unfold LC.digitPoly
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    C (d (i + m)) * X ^ i = C (1 - d i) * X ^ i := by
      rw [hcomp i (Finset.mem_range.mp hi)]
    _ = C (1 + d i) * X ^ i := by rw [f2_one_sub (d i)]
    _ = (C (1 : ZMod 2) + C (d i)) * X ^ i := by rw [Polynomial.C.map_add]
    _ = ((1 : Polynomial (ZMod 2)) + C (d i)) * X ^ i := by rw [Polynomial.C_1]
    _ = (1 - C (d i)) * X ^ i := by
      congr 1
      rw [sub_eq_add_neg, poly_neg (C (d i))]
    _ = (1 : Polynomial (ZMod 2)) * X ^ i - C (d i) * X ^ i := by rw [sub_mul]
    _ = C (1 : ZMod 2) * X ^ i - C (d i) * X ^ i := by rw [Polynomial.C_1]

/-- Комплементарность ⟹ N = G0·N1 (главная структурная лемма). -/
lemma digitPoly_eq_G0_mul_N1 {m : ℕ} (d : ℕ → ZMod 2)
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) :
    LC.digitPoly (m + m) d = G0 m * N1 m d := by
  let A : Polynomial (ZMod 2) := LC.digitPoly m d
  have hsplit : LC.digitPoly (m + m) d = A + X ^ m * (G0 m - A) := by
    rw [digitPoly_range_add m d]
    rw [half_complement m d hcomp]
  calc
    LC.digitPoly (m + m) d = A + X ^ m * (G0 m - A) := hsplit
    _ = X ^ m * G0 m + (A - X ^ m * A) := by ring
    _ = X ^ m * G0 m + (X ^ m + (1 : Polynomial (ZMod 2))) * A := by
      congr 1
      calc
        A - X ^ m * A = A + X ^ m * A := by
          rw [sub_eq_add_neg, poly_neg (X ^ m * A)]
        _ = (X ^ m + 1) * A := by rw [add_mul, one_mul, add_comm]
    _ = G0 m * X ^ m + G0 m * (X + (1 : Polynomial (ZMod 2))) * A := by
      congr 1
      · ring
      · rw [← geom_sum_mul m]
        ring
    _ = G0 m * (X ^ m + (X + (1 : Polynomial (ZMod 2))) * A) := by
      rw [mul_assoc, ← mul_add]
    _ = G0 m * N1 m d := by
      rw [show X ^ m + (X + (1 : Polynomial (ZMod 2))) * A = N1 m d by rfl]

/-- N1(1) = 1. -/
lemma N1_eval_one (m : ℕ) (d : ℕ → ZMod 2) : eval 1 (N1 m d) = (1 : ZMod 2) := by
  unfold N1
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h01 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
  rw [one_pow, h01, zero_mul, add_zero]

/-- x+1 ∤ N1 (механизм δ≠1). -/
theorem X_add_one_not_dvd_N1 {m : ℕ} (d : ℕ → ZMod 2) :
    ¬ (X + (1 : Polynomial (ZMod 2))) ∣ N1 m d := by
  apply X_add_one_not_dvd_of_eval_one_ne_zero
  rw [N1_eval_one]
  norm_num

-- =====================================================================
-- (i)+(ii): случай P ≡ 3 mod 8 (m нечётно): N(1) = 1 ⟹ x+1 ∤ N
-- =====================================================================

/-- N(1) = m при комплементарности (число единиц периода = m). -/
lemma eval_one_complement (m : ℕ) (d : ℕ → ZMod 2)
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) :
    eval 1 (LC.digitPoly (m + m) d) = (m : ZMod 2) := by
  rw [digitPoly_eval_one]
  rw [Finset.sum_range_add]
  rw [show (∑ i ∈ Finset.range m, d (m + i)) = ∑ i ∈ Finset.range m, (1 - d i) by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_comm m i]
    exact hcomp i (Finset.mem_range.mp hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_const]
  simp

/-- N(1) = 1 при нечётном m (случай P ≡ 3 mod 8). -/
theorem eval_one_eq_one_of_odd {m : ℕ} (hm : Odd m) (d : ℕ → ZMod 2)
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) :
    eval 1 (LC.digitPoly (m + m) d) = (1 : ZMod 2) := by
  rw [eval_one_complement m d hcomp]
  exact natCast_odd_eq_one hm

/-- (ii): P ≡ 3 mod 8 (m нечётно): x+1 ∤ N. -/
theorem X_add_one_not_dvd_digitPoly_of_odd {m : ℕ} (hm : Odd m) (d : ℕ → ZMod 2)
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) :
    ¬ (X + (1 : Polynomial (ZMod 2))) ∣ LC.digitPoly (m + m) d := by
  apply X_add_one_not_dvd_of_eval_one_ne_zero
  rw [eval_one_eq_one_of_odd hm d hcomp]
  norm_num

-- =====================================================================
-- Структура x^{m+m}+1 = (x+1)²·G0²
-- =====================================================================

/-- (x^m+1)² = x^{m+m} + 1 (характеристика 2). -/
lemma periodPoly_sq (m : ℕ) :
    (X ^ m + (1 : Polynomial (ZMod 2))) ^ 2 = X ^ (m + m) + (1 : Polynomial (ZMod 2)) := by
  rw [add_pow_char (X ^ m) (1 : Polynomial (ZMod 2)) 2]
  rw [← pow_mul, Nat.mul_comm, two_mul]
  simp

/-- x^{m+m}+1 = (x+1)²·G0². -/
lemma periodPoly_sq_geom (m : ℕ) :
    X ^ (m + m) + (1 : Polynomial (ZMod 2)) =
      (X + (1 : Polynomial (ZMod 2))) ^ 2 * (G0 m) ^ 2 := by
  calc
    X ^ (m + m) + 1 = (X ^ m + 1) ^ 2 := (periodPoly_sq m).symm
    _ = ((X + 1) * G0 m) ^ 2 := by rw [geom_sum_mul]
    _ = (X + 1) ^ 2 * (G0 m) ^ 2 := by rw [mul_pow]

-- =====================================================================
-- deg-1 делитель над F₂: X ∣ c ∨ (X+1) ∣ c
-- =====================================================================

/-- Полином степени 1 над F₂ делится на X или на X+1. -/
lemma dvd_X_or_dvd_X_add_one_of_natDegree_eq_one {c : Polynomial (ZMod 2)}
    (hc0 : c ≠ 0) (hdeg : c.natDegree = 1) :
    X ∣ c ∨ X + (1 : Polynomial (ZMod 2)) ∣ c := by
  let a : ZMod 2 := c.coeff 1
  let b : ZMod 2 := c.coeff 0
  have hrep : c = C b + C a * X := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow c
    rw [hdeg] at hsum
    norm_num [Finset.sum_range_succ] at hsum
    simpa [a, b, pow_zero, pow_one, add_comm] using hsum
  have ha : a ≠ 0 := by
    intro ha0
    have hlc : c.leadingCoeff = 0 := by
      rw [← Polynomial.coeff_natDegree, hdeg]
      simpa [a] using ha0
    exact hc0 ((Polynomial.leadingCoeff_eq_zero).mp hlc)
  rcases zmod2_cases b with hb | hb
  · left
    rw [hrep, hb]
    rw [Polynomial.C_0, zero_add]
    refine ⟨C a, ?_⟩
    rw [mul_comm]
  · right
    rcases zmod2_cases a with ha0 | ha1
    · exfalso
      exact ha ha0
    · rw [hrep, hb, ha1]
      rw [Polynomial.C_1]
      refine ⟨(1 : Polynomial (ZMod 2)), ?_⟩
      rw [mul_one, add_comm, one_mul]

-- =====================================================================
-- Главная теорема: квантование LC ≠ m (δ ≠ 1)
-- =====================================================================

/-- Главная теорема D3: при комплементарности половинок `LC ≠ m`, т.е.
δ = deg gcd − (m−1) ∉ {1}: LC = m+1 (δ = 0, «4-отвода») либо LC ≤ m−1 (δ ≥ 2).
Покрывает P ≡ 3 mod 8 (и любой комплементарный период с чётным T = 2m). -/
theorem quantization {m : ℕ} (hm : 0 < m) {d : ℕ → ZMod 2}
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) :
    LC.linearComplexity (m + m) d ≠ m := by
  let g : Polynomial (ZMod 2) :=
    EuclideanDomain.gcd (LC.digitPoly (m + m) d) (LC.periodPoly (m + m))
  intro hLC
  have hBne : LC.periodPoly (m + m) ≠ 0 := LC.periodPoly_ne_zero (by omega)
  have hgB : g ∣ LC.periodPoly (m + m) := EuclideanDomain.gcd_dvd_right _ _
  have hgN : g ∣ LC.digitPoly (m + m) d := EuclideanDomain.gcd_dvd_left _ _
  have hgne : g ≠ 0 := by
    rcases hgB with ⟨k, hk⟩
    intro hgz
    apply hBne
    rw [hk, hgz]
    simp
  have hgdeg_le : g.natDegree ≤ m + m := by
    have h := Polynomial.natDegree_le_of_dvd hgB hBne
    rw [LC.periodPoly_natDegree] at h
    exact h
  have hdeg : g.natDegree = m := by
    unfold LC.linearComplexity at hLC
    dsimp [g]
    dsimp [g] at hgdeg_le
    omega
  -- G0 ∣ g (так как G0 ∣ N и G0 ∣ B)
  have hG0ne : G0 m ≠ 0 := G0_ne_zero hm
  have hstruct := digitPoly_eq_G0_mul_N1 (m := m) (d := d) hcomp
  have hG0dvdN : G0 m ∣ LC.digitPoly (m + m) d := by
    refine ⟨N1 m d, ?_⟩
    exact hstruct
  have hB2 : LC.periodPoly (m + m) = (X + (1 : Polynomial (ZMod 2))) ^ 2 * (G0 m) ^ 2 := by
    unfold LC.periodPoly
    exact periodPoly_sq_geom m
  have hG0dvdB : G0 m ∣ LC.periodPoly (m + m) := by
    rw [hB2]
    refine ⟨(X + (1 : Polynomial (ZMod 2))) ^ 2 * G0 m, ?_⟩
    rw [pow_two]
    ring
  have hG0dvdg : G0 m ∣ g := by
    dsimp [g]
    exact EuclideanDomain.dvd_gcd hG0dvdN hG0dvdB
  rcases hG0dvdg with ⟨c, hg⟩
  -- deg g = deg G0 + deg c  ⟹  deg c = 1
  have hc0 : c ≠ 0 := by
    intro hcz
    apply hgne
    rw [hg, hcz, mul_zero]
  have hdegc : c.natDegree = 1 := by
    have hmul := Polynomial.natDegree_mul hG0ne hc0
    have hG0nd := G0_natDegree hm
    have htmp : (G0 m).natDegree + c.natDegree = m := by
      rw [← hmul, ← hg, hdeg]
    omega
  -- c ∣ N1 и c ∣ (X+1)²·G0
  have hcdvdN1 : c ∣ N1 m d := by
    rcases hgN with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ hG0ne
    calc
      G0 m * N1 m d = LC.digitPoly (m + m) d := hstruct.symm
      _ = g * q := hq
      _ = (G0 m * c) * q := by rw [hg]
      _ = G0 m * (c * q) := by rw [mul_assoc]
  have hcdvdB2 : c ∣ (X + (1 : Polynomial (ZMod 2))) ^ 2 * G0 m := by
    rcases hgB with ⟨q2, hq2⟩
    refine ⟨q2, ?_⟩
    apply mul_left_cancel₀ hG0ne
    calc
      G0 m * ((X + 1) ^ 2 * G0 m) = (X + 1) ^ 2 * (G0 m * G0 m) := by ring
      _ = (X + 1) ^ 2 * (G0 m) ^ 2 := by rw [← pow_two]
      _ = LC.periodPoly (m + m) := by
        rw [← hB2]
      _ = g * q2 := hq2
      _ = (G0 m * c) * q2 := by rw [hg]
      _ = G0 m * (c * q2) := by rw [mul_assoc]
  -- deg c = 1 ⟹ X ∣ c ∨ X+1 ∣ c — оба случая противоречивы
  rcases dvd_X_or_dvd_X_add_one_of_natDegree_eq_one hc0 hdegc with hcX | hcX1
  · -- X | c: тогда X | (X+1)²·G0 — противоречие с G0(0) = 1
    have hXf : X ∣ (X + (1 : Polynomial (ZMod 2))) ^ 2 * G0 m :=
      dvd_trans hcX hcdvdB2
    have h0 : eval 0 ((X + (1 : Polynomial (ZMod 2))) ^ 2 * G0 m) = (0 : ZMod 2) :=
      eval_zero_eq_zero_of_dvd_X hXf
    have h1 : eval 0 ((X + (1 : Polynomial (ZMod 2))) ^ 2 * G0 m) = (1 : ZMod 2) := by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, G0_eval_zero hm]
      simp
    rw [h1] at h0
    norm_num at h0
  · -- X+1 | c: тогда X+1 | N1 — противоречие с N1(1) = 1
    have hX1N1 : X + (1 : Polynomial (ZMod 2)) ∣ N1 m d := dvd_trans hcX1 hcdvdN1
    have h0 : eval 1 (N1 m d) = (0 : ZMod 2) := eval_one_eq_zero_of_dvd_X_add_one hX1N1
    rw [N1_eval_one] at h0
    norm_num at h0

/-- Дефект δ = m+1−LC (hlc_check §3.3 / theorems.md §III). -/
def defect (m : ℕ) (d : ℕ → ZMod 2) : ℕ :=
  m + 1 - LC.linearComplexity (m + m) d

/-- Квантование в терминах дефекта: δ ≠ 1 (δ = 0 или δ ≥ 2). -/
theorem defect_ne_one {m : ℕ} (hm : 0 < m) {d : ℕ → ZMod 2}
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) : defect m d ≠ 1 := by
  intro hδ
  have hLC : LC.linearComplexity (m + m) d = m := by
    unfold defect at hδ
    omega
  exact quantization (m := m) hm hcomp hLC

/-- Версия D3 для P ≡ 3 mod 8 (m нечётно): квантование + x+1 ∤ N. -/
theorem quantization_of_odd {m : ℕ} (hm : 0 < m) (hmod : Odd m) {d : ℕ → ZMod 2}
    (hcomp : ∀ i, i < m → d (i + m) = 1 - d i) :
    LC.linearComplexity (m + m) d ≠ m ∧
      ¬ (X + (1 : Polynomial (ZMod 2))) ∣ LC.digitPoly (m + m) d := by
  constructor
  · exact quantization (m := m) hm hcomp
  · exact X_add_one_not_dvd_digitPoly_of_odd (m := m) hmod d hcomp

end LCQuantum
