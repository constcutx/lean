import analytic_ground
import witness_p7
import witness_p19
import WitnessP23
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# analytic_units_generic.lean — единицы 𝓞 K_p = {±1} для мнимых квадратичных K_p

Параметрическая классификация единиц мнимых квадратичных полей
K_p = ℚ(√−p), p ≡ 3 (mod 4), p ≥ 7. Для p ≡ 3 (mod 4) кольцо целых
𝓞 K_p = ℤ[ω], где ω = (1+√−p)/2, ω² = ω − c, c = (1+p)/4. Для x = a + bω:

  N(x) = a² + ab + cb²,   4·N(x) = (2a+b)² + (4c−1)·b² = (2a+b)² + p·b².

Если x — единица, то |N(x)| = 1, а форма положительно определена
(4c−1 = p ≥ 7 > 0), так что N(x) = 1; тогда (2a+b)² + p·b² = 4, и b ≠ 0
дало бы p·b² ≥ p ≥ 7 > 4. Значит b = 0 и a² = 1: a = ±1. ИТОГ: для ЛЮБОГО
такого p единицы 𝓞 K_p суть {±1} (torsionOrder = 2, rank = 0).

Структура файла (rc=0, 0 sorry/axiom/admit):
1. **§1 — чистая ℤ-арифметика** (общая лемма):
   `aug_form_eq_one_of_int a b c (hc : 2 ≤ c) : a²+ab+cb² = 1 → b=0 ∧ a=±1`
   и параметрический вариант через c = (1+p)/4, p ≡ 3 (mod 4):
   `aug_form_eq_one_of_cOfP (hp : 7 ≤ p) (hp4 : p % 4 = 3)`.
2. **§2 — общая координатная машинерия** (для ЛЮБОГО поля K с ℚ-базисом
   (1, ω) и ω² = ω − c): `aug_repr_coord`, `aug_mul_omega_coord`,
   `aug_norm_coord_generic` (норма через `Algebra.norm_eq_matrix_det`).
3. **§3–§6 — применения к K7, K11, K19, K23** (c = 2, 3, 5, 6; p = 7, 11, 19, 23):
   `aug_norm_coord_K7/11/19/23` и
   `aug_unit_eq_one_or_neg_one_K7/11/19/23` — КАЖДАЯ единица равна ±1.
4. **§7 — torsionOrder = 2**: общий перенос `aug_torsionOrder_of_unit_class`
   и `aug_torsionOrder_K7/K11/K19/K23 = 2`.

Имена с префиксом `aug_`, namespace `AnalyticUnitsGeneric`, — файл можно
импортировать вместе с `analytic_special.lean` (там другой namespace) и
`analytic_ground.lean`/`witness_*.lean`. K7/K19/K23-материал (ℤ-базисы
(1, ω), sigma-машинерия) берётся из witness_p7/p19/WitnessP23, K11 — из
analytic_ground; аналитический файл analytic_special.lean НЕ импортируется
(его параллельно дополняет другой субагент).
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped Polynomial NumberField Matrix
open Polynomial

namespace AnalyticUnitsGeneric

-- =====================================================================
-- §1. Чистая ℤ-арифметика: квадратичная форма a² + ab + cb² = 1
-- =====================================================================

/-- Общая лемма о форме нормы 𝓞 K_p: при c ≥ 2 (т.е. p = 4c−1 ≥ 7) из
a² + ab + cb² = 1 следует b = 0 и a = ±1.
Доказательство: 4·(a²+ab+cb²) = (2a+b)² + (4c−1)b² (ring), 4c−1 ≥ 7 > 0,
форма неотрицательна, значит из |N| = 1 получаем N = 1; далее
(2a+b)² + (4c−1)b² = 4, и при b ≠ 0 левая часть ≥ (4c−1)·1 ≥ 7 > 4. -/
lemma aug_form_eq_one_of_int (a b c : ℤ) (hc : 2 ≤ c)
    (h : a ^ 2 + a * b + c * b ^ 2 = 1) : b = 0 ∧ (a = 1 ∨ a = -1) := by
  have hq : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c : ℚ) * (b : ℚ) ^ 2 = 1 := by
    exact_mod_cast h
  have hcq : (2 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
  have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c : ℚ) * (b : ℚ) ^ 2 := by
    have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c : ℚ) * (b : ℚ) ^ 2) =
        (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (4 * (c : ℚ) - 1) * (b : ℚ) ^ 2 := by ring
    have hc7 : 0 ≤ 4 * (c : ℚ) - 1 := by nlinarith [hcq]
    have hprod : 0 ≤ (4 * (c : ℚ) - 1) * (b : ℚ) ^ 2 :=
      mul_nonneg hc7 (sq_nonneg (b : ℚ))
    nlinarith [h4, sq_nonneg (2 * (a : ℚ) + (b : ℚ)), hprod]
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (4 * (c : ℚ) - 1) * (b : ℚ) ^ 2 = 4 := by
      have h4' : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c : ℚ) * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (4 * (c : ℚ) - 1) * (b : ℚ) ^ 2 := by ring
      rw [hq] at h4'
      norm_num at h4'
      exact h4'.symm
    by_contra hb0
    have hcasesZ : (1 : ℤ) ≤ b ∨ b ≤ -1 := by omega
    rcases hcasesZ with hbpos | hbneg
    · have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        have hbq : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hbpos
        nlinarith [sq_nonneg ((b : ℚ) - 1)]
      have hle : (7 : ℚ) ≤ (4 * (c : ℚ) - 1) * (b : ℚ) ^ 2 := by
        have hA : 0 ≤ (4 * (c : ℚ) - 1 - 7) * ((b : ℚ) ^ 2 - 1) := by
          exact mul_nonneg (by nlinarith [hcq]) (by nlinarith [hsq])
        nlinarith
      nlinarith [h4, hle, sq_nonneg (2 * (a : ℚ) + (b : ℚ))]
    · have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        have hbq : (b : ℚ) ≤ -1 := by exact_mod_cast hbneg
        nlinarith [sq_nonneg ((b : ℚ) + 1)]
      have hle : (7 : ℚ) ≤ (4 * (c : ℚ) - 1) * (b : ℚ) ^ 2 := by
        have hA : 0 ≤ (4 * (c : ℚ) - 1 - 7) * ((b : ℚ) ^ 2 - 1) := by
          exact mul_nonneg (by nlinarith [hcq]) (by nlinarith [hsq])
        nlinarith
      nlinarith [h4, hle, sq_nonneg (2 * (a : ℚ) + (b : ℚ))]
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hq
  have ha : a = 1 ∨ a = -1 := by
    rcases (sq_eq_one_iff.mp ha2) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  exact ⟨rfl, ha⟩

/-- при c = (1+p)/4, p ≡ 3 (mod 4), выполнено 4c − 1 = p -/
lemma aug_four_mul_cOfP_sub_one (p : ℤ) (hp4 : p % 4 = 3) :
    4 * ((1 + p) / 4) - 1 = p := by
  omega

/-- ПАРАМЕТРИЧЕСКАЯ форма (чистая ℤ-арифметика): для p ≡ 3 (mod 4), p ≥ 7,
c = (1+p)/4 — целое и c ≥ 2, так что a²+ab+cb² = 1 влечёт b = 0 ∧ a = ±1.
(Здесь c = (1+p)/4 : ℤ — деление корректно при p % 4 = 3, т.е. 1+p ≡ 0 mod 4.) -/
lemma aug_form_eq_one_of_cOfP {p a b : ℤ} (hp : 7 ≤ p) (hp4 : p % 4 = 3)
    (h : a ^ 2 + a * b + ((1 + p) / 4) * b ^ 2 = 1) : b = 0 ∧ (a = 1 ∨ a = -1) := by
  have hc2 : 2 ≤ (1 + p) / 4 := by omega
  rcases aug_form_eq_one_of_int a b ((1 + p) / 4) hc2 h with ⟨hb, ha⟩
  exact ⟨hb, ha⟩

-- =====================================================================
-- §2. Общая координатная машинерия (любое K с ℚ-базисом (1, ω), ω² = ω − c)
-- =====================================================================

/-- координаты z = u + v·ω в ℚ-базисе (b 0 = 1, b 1 = ω) равны (u, v) -/
lemma aug_repr_coord {K : Type*} [Field K] [Algebra ℚ K]
    (b : Module.Basis (Fin 2) ℚ K) (omega : K)
    (hb0 : b 0 = (1 : K)) (hb1 : b 1 = omega)
    {z : K} {u v : ℚ} (hz : z = algebraMap ℚ K u + algebraMap ℚ K v * omega) :
    b.repr z 0 = u ∧ b.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hsmul : z = u • (1 : K) + v • omega := by
    rw [hz]
    rw [show algebraMap ℚ K u = u • (1 : K) by rw [Algebra.smul_def]; simp]
    rw [show algebraMap ℚ K v * omega = v • omega by rw [Algebra.smul_def]]
  have hrepr : b.repr z = c := by
    calc
      b.repr z = b.repr (u • (1 : K) + v • omega) := by rw [hsmul]
      _ = u • b.repr (1 : K) + v • b.repr omega := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show b.repr (1 : K) = Finsupp.single 0 (1 : ℚ) by
          rw [← hb0]
          exact b.repr_self 0]
        rw [show b.repr omega = Finsupp.single 1 (1 : ℚ) by
          rw [← hb1]
          exact b.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- (u + v·ω)·ω = −cv + (u+v)·ω при ω² = ω − c -/
lemma aug_mul_omega_coord {K : Type*} [Field K] [Algebra ℚ K]
    (omega : K) (c : ℚ) (hw : omega * omega = omega - algebraMap ℚ K c)
    {u v : ℚ} :
    (algebraMap ℚ K u + algebraMap ℚ K v * omega) * omega =
      algebraMap ℚ K (-(c * v)) + algebraMap ℚ K (u + v) * omega := by
  calc
    (algebraMap ℚ K u + algebraMap ℚ K v * omega) * omega
        = algebraMap ℚ K u * omega + algebraMap ℚ K v * (omega * omega) := by ring
    _ = algebraMap ℚ K u * omega + algebraMap ℚ K v * (omega - algebraMap ℚ K c) := by
        rw [hw]
    _ = algebraMap ℚ K u * omega + (algebraMap ℚ K v * omega - algebraMap ℚ K (v * c)) := by
        rw [mul_sub]
        rw [← map_mul]
    _ = (algebraMap ℚ K u + algebraMap ℚ K v) * omega - algebraMap ℚ K (v * c) := by ring
    _ = algebraMap ℚ K (u + v) * omega - algebraMap ℚ K (v * c) := by
        rw [← map_add]
    _ = algebraMap ℚ K (-(c * v)) + algebraMap ℚ K (u + v) * omega := by
        rw [sub_eq_add_neg]
        rw [← map_neg]
        rw [show -(v * c) = -(c * v) by ring]
        ring

/-- ОБЩАЯ формула нормы: если x = u + v·ω (u, v ∈ ℚ), b — ℚ-базис
(1, ω), ω² = ω − c, то N(x) = u² + uv + cv² (через детерминант матрицы
умножения в базисе b: `Algebra.norm_eq_matrix_det`). -/
lemma aug_norm_coord_generic {K : Type*} [Field K] [Algebra ℚ K]
    (b : Module.Basis (Fin 2) ℚ K) (omega : K) (c : ℚ)
    (hb0 : b 0 = (1 : K)) (hb1 : b 1 = omega)
    (hw : omega * omega = omega - algebraMap ℚ K c)
    {x : K} {u v : ℚ} (hx : x = algebraMap ℚ K u + algebraMap ℚ K v * omega) :
    Algebra.norm ℚ x = u ^ 2 + u * v + c * v ^ 2 := by
  rw [Algebra.norm_eq_matrix_det b]
  have hmulω : (algebraMap ℚ K u + algebraMap ℚ K v * omega) * omega =
      algebraMap ℚ K (-(c * v)) + algebraMap ℚ K (u + v) * omega :=
    aug_mul_omega_coord omega c hw (u := u) (v := v)
  have hM : Algebra.leftMulMatrix b x = !![u, -(c * v); v, u + v] := by
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one]
      exact (aug_repr_coord b omega hb0 hb1 (u := u) (v := v) hx).1
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hb1]
      rw [hx]
      exact (aug_repr_coord b omega hb0 hb1 (u := -(c * v)) (v := u + v) hmulω).1
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one]
      exact (aug_repr_coord b omega hb0 hb1 (u := u) (v := v) hx).2
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hb1]
      rw [hx]
      exact (aug_repr_coord b omega hb0 hb1 (u := -(c * v)) (v := u + v) hmulω).2
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- общий перенос классификации единиц на torsionOrder = 2 -/
lemma aug_torsion_eq_one_or_neg_one_of_unit_class {K : Type*} [Field K]
    [Algebra ℚ K] [NumberField K]
    (hclass : ∀ x : (𝓞 K)ˣ, x = 1 ∨ x = -1)
    (x : NumberField.Units.torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 :=
  hclass x.1

/-- если каждая единица равна ±1, то torsionOrder K = 2
(структура как в mathlib `Units.torsionOrder_eq_two_of_odd_finrank`) -/
theorem aug_torsionOrder_of_unit_class {K : Type*} [Field K] [Algebra ℚ K]
    [NumberField K] (hclass : ∀ x : (𝓞 K)ˣ, x = 1 ∨ x = -1) :
    NumberField.Units.torsionOrder K = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact hclass x.1

-- =====================================================================
-- §3. K7: 𝓞 K7 = ℤ[ω7], ω7² = ω7 − 2 (c = 2, p = 7)
-- =====================================================================

/-- ω7·ω7 = ω7 − 2 (алгебраическая форма для §2) -/
lemma aug_hw_K7 : WitnessP7.omega * WitnessP7.omega =
    WitnessP7.omega - algebraMap ℚ WitnessP7.K7 (2 : ℚ) := by
  rw [← pow_two, WitnessP7.omega_sq]
  rw [show (2 : WitnessP7.K7) = algebraMap ℚ WitnessP7.K7 (2 : ℚ) by norm_num]

/-- N(a + bω7) = a² + ab + 2b² для x = a + bω7 ∈ 𝓞 K7 -/
theorem aug_norm_coord_K7 {x : (𝓞 WitnessP7.K7)ˣ} {a b : ℤ}
    (hab : (x : WitnessP7.K7) = algebraMap ℚ WitnessP7.K7 (a : ℚ) +
      algebraMap ℚ WitnessP7.K7 (b : ℚ) * WitnessP7.omega) :
    Algebra.norm ℚ (x : WitnessP7.K7) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 := by
  exact aug_norm_coord_generic (b := WitnessP7.b7Q) (omega := WitnessP7.omega)
    (c := (2 : ℚ)) (hb0 := WitnessP7.b7Q_zero) (hb1 := WitnessP7.b7Q_one)
    (hw := aug_hw_K7) (x := (x : WitnessP7.K7)) (u := (a : ℚ)) (v := (b : ℚ)) hab

/-- КАЖДАЯ единица 𝓞 K7 равна ±1 (K7 = ℚ(√−7), c = 2, p = 7 ≥ 7). -/
theorem aug_unit_eq_one_or_neg_one_K7 (x : (𝓞 WitnessP7.K7)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases WitnessP7.integral_basis (x : 𝓞 WitnessP7.K7) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : WitnessP7.K7) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 := aug_norm_coord_K7 hab
  have hnorm1 : |Algebra.norm ℚ (x : WitnessP7.K7)| = 1 := by
    simpa using (NumberField.Units.norm (K := WitnessP7.K7) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 7 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hz : a ^ 2 + a * b + 2 * b ^ 2 = 1 := by
    exact_mod_cast hquad
  rcases aug_form_eq_one_of_int a b 2 (by norm_num) hz with ⟨hb, ha⟩
  subst b
  rcases ha with ha1 | ha2
  · left
    have hxK : (x : WitnessP7.K7) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : WitnessP7.K7) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsionOrder K7 = 2 -/
theorem aug_torsionOrder_K7 : NumberField.Units.torsionOrder WitnessP7.K7 = 2 :=
  aug_torsionOrder_of_unit_class (K := WitnessP7.K7) aug_unit_eq_one_or_neg_one_K7

-- =====================================================================
-- §4. K11: 𝓞 K11 = ℤ[ω11], ω11² = ω11 − 3 (c = 3, p = 11)
--      (базис — analytic_ground; дублирует AnalyticSpecial намеренно,
--       чтобы файл был самодостаточен и не зависел от analytic_special)
-- =====================================================================

/-- ω11·ω11 = ω11 − 3 (алгебраическая форма) -/
lemma aug_hw_K11 : AnalyticGround.omega11 * AnalyticGround.omega11 =
    AnalyticGround.omega11 - algebraMap ℚ AnalyticGround.K11 (3 : ℚ) := by
  rw [← pow_two, AnalyticGround.omega11_sq]
  rw [show (3 : AnalyticGround.K11) = algebraMap ℚ AnalyticGround.K11 (3 : ℚ) by norm_num]

/-- N(a + bω11) = a² + ab + 3b² для x = a + bω11 ∈ 𝓞 K11 -/
theorem aug_norm_coord_K11 {x : (𝓞 AnalyticGround.K11)ˣ} {a b : ℤ}
    (hab : (x : AnalyticGround.K11) = algebraMap ℚ AnalyticGround.K11 (a : ℚ) +
      algebraMap ℚ AnalyticGround.K11 (b : ℚ) * AnalyticGround.omega11) :
    Algebra.norm ℚ (x : AnalyticGround.K11) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 := by
  exact aug_norm_coord_generic (b := AnalyticGround.basis_K11)
    (omega := AnalyticGround.omega11) (c := (3 : ℚ))
    (hb0 := AnalyticGround.basis_K11_0) (hb1 := AnalyticGround.basis_K11_1)
    (hw := aug_hw_K11) (x := (x : AnalyticGround.K11))
    (u := (a : ℚ)) (v := (b : ℚ)) hab

/-- КАЖДАЯ единица 𝓞 K11 равна ±1 (K11 = ℚ(√−11), c = 3, p = 11 ≥ 7). -/
theorem aug_unit_eq_one_or_neg_one_K11 (x : (𝓞 AnalyticGround.K11)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases AnalyticGround.integral_basis11 (x : 𝓞 AnalyticGround.K11) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : AnalyticGround.K11) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 := aug_norm_coord_K11 hab
  have hnorm1 : |Algebra.norm ℚ (x : AnalyticGround.K11)| = 1 := by
    simpa using (NumberField.Units.norm (K := AnalyticGround.K11) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 11 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hz : a ^ 2 + a * b + 3 * b ^ 2 = 1 := by
    exact_mod_cast hquad
  rcases aug_form_eq_one_of_int a b 3 (by norm_num) hz with ⟨hb, ha⟩
  subst b
  rcases ha with ha1 | ha2
  · left
    have hxK : (x : AnalyticGround.K11) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : AnalyticGround.K11) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsionOrder K11 = 2 (своя копия: не зависит от AnalyticSpecial) -/
theorem aug_torsionOrder_K11 : NumberField.Units.torsionOrder AnalyticGround.K11 = 2 :=
  aug_torsionOrder_of_unit_class (K := AnalyticGround.K11) aug_unit_eq_one_or_neg_one_K11

-- =====================================================================
-- §5. K19: 𝓞 K19 = ℤ[ω19], ω19² = ω19 − 5 (c = 5, p = 19)
-- =====================================================================

/-- ω19·ω19 = ω19 − 5 (алгебраическая форма) -/
lemma aug_hw_K19 : WitnessP19.omega19 * WitnessP19.omega19 =
    WitnessP19.omega19 - algebraMap ℚ WitnessP19.K19 (5 : ℚ) := by
  rw [← pow_two, WitnessP19.omega19_sq]
  rw [show (5 : WitnessP19.K19) = algebraMap ℚ WitnessP19.K19 (5 : ℚ) by norm_num]

/-- N(a + bω19) = a² + ab + 5b² для x = a + bω19 ∈ 𝓞 K19 -/
theorem aug_norm_coord_K19 {x : (𝓞 WitnessP19.K19)ˣ} {a b : ℤ}
    (hab : (x : WitnessP19.K19) = algebraMap ℚ WitnessP19.K19 (a : ℚ) +
      algebraMap ℚ WitnessP19.K19 (b : ℚ) * WitnessP19.omega19) :
    Algebra.norm ℚ (x : WitnessP19.K19) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 := by
  exact aug_norm_coord_generic (b := WitnessP19.bQ) (omega := WitnessP19.omega19)
    (c := (5 : ℚ)) (hb0 := WitnessP19.bQ_apply_zero) (hb1 := WitnessP19.bQ_apply_one)
    (hw := aug_hw_K19) (x := (x : WitnessP19.K19)) (u := (a : ℚ)) (v := (b : ℚ)) hab

/-- КАЖДАЯ единица 𝓞 K19 равна ±1 (K19 = ℚ(√−19), c = 5, p = 19 ≥ 7). -/
theorem aug_unit_eq_one_or_neg_one_K19 (x : (𝓞 WitnessP19.K19)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases WitnessP19.integral_basis19 (x : 𝓞 WitnessP19.K19) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : WitnessP19.K19) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 := aug_norm_coord_K19 hab
  have hnorm1 : |Algebra.norm ℚ (x : WitnessP19.K19)| = 1 := by
    simpa using (NumberField.Units.norm (K := WitnessP19.K19) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 5 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 19 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hz : a ^ 2 + a * b + 5 * b ^ 2 = 1 := by
    exact_mod_cast hquad
  rcases aug_form_eq_one_of_int a b 5 (by norm_num) hz with ⟨hb, ha⟩
  subst b
  rcases ha with ha1 | ha2
  · left
    have hxK : (x : WitnessP19.K19) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : WitnessP19.K19) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsionOrder K19 = 2 -/
theorem aug_torsionOrder_K19 : NumberField.Units.torsionOrder WitnessP19.K19 = 2 :=
  aug_torsionOrder_of_unit_class (K := WitnessP19.K19) aug_unit_eq_one_or_neg_one_K19

-- =====================================================================
-- §6. K23: 𝓞 K23 = ℤ[ω23], ω23² = ω23 − 6 (c = 6, p = 23)
-- =====================================================================

/-- ω23·ω23 = ω23 − 6 (алгебраическая форма) -/
lemma aug_hw_K23 : WitnessP23.omega23 * WitnessP23.omega23 =
    WitnessP23.omega23 - algebraMap ℚ WitnessP23.K23 (6 : ℚ) := by
  rw [← pow_two, WitnessP23.omega23_sq]
  rw [show (6 : WitnessP23.K23) = algebraMap ℚ WitnessP23.K23 (6 : ℚ) by norm_num]

/-- N(a + bω23) = a² + ab + 6b² для x = a + bω23 ∈ 𝓞 K23 -/
theorem aug_norm_coord_K23 {x : (𝓞 WitnessP23.K23)ˣ} {a b : ℤ}
    (hab : (x : WitnessP23.K23) = algebraMap ℚ WitnessP23.K23 (a : ℚ) +
      algebraMap ℚ WitnessP23.K23 (b : ℚ) * WitnessP23.omega23) :
    Algebra.norm ℚ (x : WitnessP23.K23) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 := by
  exact aug_norm_coord_generic (b := WitnessP23.basis_K23) (omega := WitnessP23.omega23)
    (c := (6 : ℚ)) (hb0 := WitnessP23.basis_K23_0) (hb1 := WitnessP23.basis_K23_1)
    (hw := aug_hw_K23) (x := (x : WitnessP23.K23)) (u := (a : ℚ)) (v := (b : ℚ)) hab

/-- КАЖДАЯ единица 𝓞 K23 равна ±1 (K23 = ℚ(√−23), c = 6, p = 23 ≥ 7). -/
theorem aug_unit_eq_one_or_neg_one_K23 (x : (𝓞 WitnessP23.K23)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases WitnessP23.integral_basis23 (x : 𝓞 WitnessP23.K23) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : WitnessP23.K23) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 := aug_norm_coord_K23 hab
  have hnorm1 : |Algebra.norm ℚ (x : WitnessP23.K23)| = 1 := by
    simpa using (NumberField.Units.norm (K := WitnessP23.K23) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 23 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hz : a ^ 2 + a * b + 6 * b ^ 2 = 1 := by
    exact_mod_cast hquad
  rcases aug_form_eq_one_of_int a b 6 (by norm_num) hz with ⟨hb, ha⟩
  subst b
  rcases ha with ha1 | ha2
  · left
    have hxK : (x : WitnessP23.K23) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : WitnessP23.K23) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsionOrder K23 = 2 -/
theorem aug_torsionOrder_K23 : NumberField.Units.torsionOrder WitnessP23.K23 = 2 :=
  aug_torsionOrder_of_unit_class (K := WitnessP23.K23) aug_unit_eq_one_or_neg_one_K23

end AnalyticUnitsGeneric
