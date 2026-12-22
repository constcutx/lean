import witness_p7
import analytic_L
import coeff_identity7
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Сборка (проект ath/lean; нужны olean'ы witness_p7 / analytic_L
в корне или .lake/build/lib/lean):
```
lake env lean -R . -o witness_p7.olean witness_p7.lean
lake env lean -R . -o analytic_L.olean analytic_L.lean
LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . analytic_special7.lean
```
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-!
# analytic_special7.lean — задача E-C для K7 = ℚ(√−7) (ещё одна residue-витрина)

Порт K11/K23-секций `analytic_special.lean` на седьмое простое p = 7.
Объект поля — `WitnessP7.K7 = AdjoinRoot (X²−X+2)` с `WitnessP7.omega` = (1+√−7)/2
(ω² = ω − 2, (2ω−1)² = −7). В witness_p7.lean УЖЕ доказаны (переиспользуем):
`discr_neg_seven : NumberField.discr K7 = −7`, `nrRealPlaces_zero`,
`nrComplexPlaces_one`, `no_real_embedding`, `integral_basis` ((1,ω) — ℤ-базис 𝓞 K7),
`ringOfIntegers_PID : IsPrincipalIdealRing (𝓞 K7)`, `witness7_classNumber_one`.

Здесь, для K7 доказываются (rc=0, 0 sorry/axiom):

1. **Единицы и кручение** (§1–§2): через норму N(a+b·ω) = a²+ab+2b² = |N| = 1,
   4N = (2a+b)²+7b² ⟹ b = 0, a = ±1: `unit_eq_one_or_neg_one_K7`,
   `torsionOrder_K7 = 2`.

2. **Регулятор** (§3): `regulator_K7 = 1` — ранг 0, детерминант пустой матрицы
   (`Matrix.det_isEmpty` через `Units.regulator_eq_det`).

3. **Residue ζ_K7** (§4): подстановка r1 = 0, r2 = 1, reg = 1, torsion = 2,
   discr = −7 (все — из witness_p7/§2–§3) в `dedekindZeta_residue_def`:
   `dedekindZeta_residue_K7 = π·h(K7)/√7`, а после подстановки
   h(K7) = 1 (witness_p7: `witness7_classNumber_one`, 𝓞 K7 — PID):
   `residue_value_K7 : dedekindZeta_residue K7 = π/√7` БЕЗУСЛОВНО.

4. **Специальное значение** (§5): при факторизации ζ_K7(s) = ζ(s)·L(s,χ₇) на
   Re s > 1 (гипотеза, W-D3) получаем L(1,χ₇) = π·h(K7)/√7, численно = π/√7
   (`specialValue_K7_of_factorization`, `specialValue_K7_one_of_factorization`).
   χ₇ = `AnalyticL.chi_p 7` = (·/7) (общая конструкция analytic_L, W-B1).

5. **K7-ФИНАЛ** (§8): факторизация ζ_K7 = ζ·L(χ₇) на Re s > 1 доказана
   БЕЗУСЛОВНО в coeff_identity7.lean (`CoeffIdentity7.zetaK7_unconditional`,
   из `coeffIdentityK7_proved` через
   `dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`); сшивка с residue
   (§4: residue ζ_K7 = π/√7 безусловно) даёт БЕЗУСЛОВНО
   `specialValue_K7_unconditional : L(1,χ₇) = π/√7` (образец моста —
   `specialValue_K23_unconditional` в coeff_identity23_final.lean).
-/

noncomputable section

open scoped Real NumberField Topology
open Complex
open Filter

namespace AnalyticSpecial7

/-- p = 7 простое (инстанс для `AnalyticL.chi_p 7`; в mathlib нет готового). -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- K7 = ℚ(ω), ω = (1+√−7)/2 (объект witness_p7) -/
abbrev K7 : Type := WitnessP7.K7

/-- ω7 = (1+√−7)/2: корень X²−X+2 в K7 (witness_p7: ω² = ω−2) -/
abbrev omega7 : K7 := WitnessP7.omega

-- =====================================================================
-- §1. Алгебра в K7: умножение на ω7 в координатах (u, v) и репры базиса
-- =====================================================================

/-- ω² = ω − 2, где 2 как рациональная константа -/
lemma omega7_sq_map : omega7 ^ 2 = omega7 - algebraMap ℚ K7 (2 : ℚ) := by
  rw [WitnessP7.omega_sq]
  rw [show (2 : K7) = algebraMap ℚ K7 (2 : ℚ) by norm_num]

/-- (u + v·ω)·ω = −2v + (u+v)·ω (координатное умножение на ω) -/
lemma mul_omega7_eq (u v : ℚ) :
    (algebraMap ℚ K7 u + algebraMap ℚ K7 v * omega7) * omega7 =
      algebraMap ℚ K7 (-(2 * v)) + algebraMap ℚ K7 (u + v) * omega7 := by
  calc
    (algebraMap ℚ K7 u + algebraMap ℚ K7 v * omega7) * omega7
        = algebraMap ℚ K7 u * omega7 + algebraMap ℚ K7 v * (omega7 ^ 2) := by ring
    _ = algebraMap ℚ K7 u * omega7 + algebraMap ℚ K7 v *
        (omega7 - algebraMap ℚ K7 (2 : ℚ)) := by
        rw [omega7_sq_map]
    _ = algebraMap ℚ K7 (-(2 * v)) + algebraMap ℚ K7 (u + v) * omega7 := by
        rw [mul_sub, ← map_mul, mul_comm v (2 : ℚ), map_neg, map_add, map_mul]
        ring

/-- координаты элемента z = u·1 + v·ω в ℚ-базисе (1, ω) (`WitnessP7.b7Q`) -/
lemma basis_K7_repr_coord {z : K7} {u v : ℚ}
    (hz : z = u • (1 : K7) + v • omega7) :
    WitnessP7.b7Q.repr z 0 = u ∧ WitnessP7.b7Q.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : WitnessP7.b7Q.repr z = c := by
    calc
      WitnessP7.b7Q.repr z = WitnessP7.b7Q.repr (u • (1 : K7) + v • omega7) := by rw [hz]
      _ = u • WitnessP7.b7Q.repr (1 : K7) + v • WitnessP7.b7Q.repr omega7 := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show WitnessP7.b7Q.repr (1 : K7) = Finsupp.single 0 (1 : ℚ) by
          rw [← WitnessP7.b7Q_zero]
          exact WitnessP7.b7Q.repr_self 0]
        rw [show WitnessP7.b7Q.repr omega7 = Finsupp.single 1 (1 : ℚ) by
          rw [show omega7 = WitnessP7.b7Q 1 by exact (WitnessP7.b7Q_one).symm]
          exact WitnessP7.b7Q.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- z·ω в ℚ-базисе (1, ω): координаты (−2v, u+v), если z = u + v·ω -/
lemma repr_mul_omega7 {z : K7} {u v : ℚ}
    (hz : z = u • (1 : K7) + v • omega7) :
    WitnessP7.b7Q.repr (z * omega7) 0 = -(2 * v) ∧
    WitnessP7.b7Q.repr (z * omega7) 1 = u + v := by
  rw [hz, WitnessP7.smul_coord_alg u v]
  rw [mul_omega7_eq u v]
  rw [← WitnessP7.smul_coord_alg (-(2 * v)) (u + v)]
  exact basis_K7_repr_coord (u := -(2 * v)) (v := u + v) rfl

-- =====================================================================
-- §2. Единицы 𝓞 K7 и torsionOrder K7 = 2
-- =====================================================================

/-- Норма N(x) = a² + ab + 2b² для x = a + b·ω ∈ 𝓞 K7 (через матрицу
умножения в ℚ-базисе (1, ω): `Algebra.norm_eq_matrix_det`). -/
theorem norm_coord_K7 {x : (𝓞 K7)ˣ} {a b : ℤ}
    (hab : (x : K7) = algebraMap ℚ K7 (a : ℚ) + algebraMap ℚ K7 (b : ℚ) * omega7) :
    Algebra.norm ℚ (x : K7) = (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det WitnessP7.b7Q]
  have hM : Algebra.leftMulMatrix WitnessP7.b7Q (x : K7) =
      !![(a : ℚ), -(2 * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    have hsmul : (x : K7) = (a : ℚ) • (1 : K7) + (b : ℚ) • omega7 := by
      rw [← WitnessP7.smul_coord_alg (a : ℚ) (b : ℚ)] at hab
      simpa using hab
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP7.b7Q_zero, mul_one,
        (basis_K7_repr_coord hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP7.b7Q_one, (repr_mul_omega7 hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP7.b7Q_zero, mul_one,
        (basis_K7_repr_coord hsmul).2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessP7.b7Q_one, (repr_mul_omega7 hsmul).2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица кольца целых K7 равна ±1.
Доказательство: x = a + b·ω (a,b ∈ ℤ — ℤ-базис 𝓞 K7: `WitnessP7.integral_basis`),
|N(x)| = 1 (`NumberField.Units.norm`), N(x) = a²+ab+2b² ≥ 0, откуда a²+ab+2b² = 1;
4·(a²+ab+2b²) = (2a+b)² + 7b² = 4 ⟹ b = 0, a = ±1. -/
theorem unit_eq_one_or_neg_one_K7 (x : (𝓞 K7)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases WitnessP7.integral_basis (x : 𝓞 K7) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : K7) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 :=
    norm_coord_K7 (x := x) (a := a) (b := b) hab
  have hnorm1 : |Algebra.norm ℚ (x : K7)| = 1 := by
    simpa using (NumberField.Units.norm (K := K7) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 7 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 7 * (b : ℚ) ^ 2 = 4 := by
      have h4' : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 2 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 7 * (b : ℚ) ^ 2 := by ring
      rw [hquad] at h4'
      norm_num at h4'
      exact h4'.symm
    have hle : 7 * (b : ℚ) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), h4]
    by_contra hb0
    have hcases : (1 : ℤ) ≤ b ∨ b ≤ -1 := by omega
    rcases hcases with hbpos | hbneg
    · have hbq : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hbpos
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) - 1)]
      nlinarith
    · have hbq : (b : ℚ) ≤ -1 := by exact_mod_cast hbneg
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) + 1)]
      nlinarith
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hquad
  have ha : a = 1 ∨ a = -1 := by
    rcases (sq_eq_one_iff.mp ha2) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rcases ha with ha1 | ha2
  · left
    have hxK : (x : K7) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K7) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- элементы torsion-подгруппы K7: только ±1 (следствие классификации единиц) -/
lemma torsion_eq_one_or_neg_one_K7 (x : NumberField.Units.torsion K7) :
    (x : (𝓞 K7)ˣ) = 1 ∨ (x : (𝓞 K7)ˣ) = -1 :=
  unit_eq_one_or_neg_one_K7 x.1

/-- torsionOrder K7 = 2: torsion-подгруппа = {±1} (структура доказательства —
как в mathlib `Units.torsionOrder_eq_two_of_odd_finrank`, но без Odd finrank:
единицы мы классифицировали напрямую; порт K11). -/
theorem torsionOrder_K7 : NumberField.Units.torsionOrder K7 = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K7) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one_K7 x

-- =====================================================================
-- §3. Регулятор: rank K7 = 0 ⟹ регулятор (covolume пустой матрицы) = 1
-- =====================================================================

/-- у K7 ровно одно бесконечное место: card (InfinitePlace K7) = r1 + r2 = 1 -/
lemma card_infinitePlace_K7 : Fintype.card (NumberField.InfinitePlace K7) = 1 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [WitnessP7.nrRealPlaces_zero, WitnessP7.nrComplexPlaces_one]

/-- ранг группы единиц K7 равен 0 (все единицы — корни из 1, см. §2) -/
lemma rank_K7 : NumberField.Units.rank K7 = 0 := by
  change Fintype.card (NumberField.InfinitePlace K7) - 1 = 0
  rw [card_infinitePlace_K7]

/-- регулятор K7 = 1: по формуле `Units.regulator_eq_det` матрица регулятора
индексирована пустым типом (w' — единственное место, исключаем его; rank = 0),
детерминант пустой матрицы = 1 (порт K11). -/
theorem regulator_K7 : NumberField.Units.regulator K7 = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace K7) = 1 := card_infinitePlace_K7
  let e0 : NumberField.InfinitePlace K7 ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace K7 := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace K7, w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace K7 // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  haveI : IsEmpty (Fin (NumberField.Units.rank K7)) := by
    rw [rank_K7]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace K7 // w ≠ w'} ≃ Fin (NumberField.Units.rank K7) :=
    Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K7) w' e]
  simp

-- =====================================================================
-- §4. Residue ζ_K7 в явных константах (W-E1 для K7)
-- =====================================================================

/-- discr K7 = −7 (witness_p7, `discr_neg_seven`; форма witness-файла) -/
theorem discr_K7 : NumberField.discr K7 = -((7 : ℤ)) :=
  WitnessP7.discr_neg_seven

/-- residue ζ_K7 = π·h(K7)/√7 при условии torsionOrder = 2, regulator = 1,
r1 = 0, r2 = 1, discr = −7 — подстановка в `dedekindZeta_residue_def`. -/
theorem dedekindZeta_residue_K7_of_torsion_reg
    (htor : NumberField.Units.torsionOrder K7 = 2)
    (hreg : NumberField.Units.regulator K7 = 1) :
    NumberField.dedekindZeta_residue K7 =
      (Real.pi * (NumberField.classNumber K7 : ℝ)) / Real.sqrt 7 := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [WitnessP7.nrRealPlaces_zero, WitnessP7.nrComplexPlaces_one, hreg, htor,
    WitnessP7.discr_neg_seven]
  norm_num
  field_simp [show (Real.sqrt (7 : ℝ)) ≠ 0 from (Real.sqrt_pos_of_pos (by norm_num)).ne']

/-- БЕЗУСЛОВНАЯ формула residue для K7: torsionOrder = 2 и regulator = 1 доказаны
выше, так что residue ζ_K7 = π·h(K7)/√7. -/
theorem dedekindZeta_residue_K7 :
    NumberField.dedekindZeta_residue K7 =
      (Real.pi * (NumberField.classNumber K7 : ℝ)) / Real.sqrt 7 :=
  dedekindZeta_residue_K7_of_torsion_reg torsionOrder_K7 regulator_K7

-- =====================================================================
-- §5. Специальное значение L(1, χ₇) = π·h(K7)/√7
--      (при гипотезе факторизации ζ_K7 = ζ·L(χ₇) на Re s > 1)
-- =====================================================================

/-- χ₇ нетривиален: χ₇(−1) = −1 ≠ 1 (нужно для дифференцируемости L в 1). -/
theorem chi_p7_ne_one : AnalyticL.chi_p 7 ≠ 1 := by
  intro h
  have hneg := DFunLike.congr_fun h (-1 : ZMod 7)
  have hv : AnalyticL.chi_p 7 (-1 : ZMod 7) = -1 :=
    AnalyticL.chi_p_neg_one 7 (by norm_num)
  have htriv : (1 : DirichletCharacter ℂ 7) (-1 : ZMod 7) = 1 := by
    change (1 : MulChar (ZMod 7) ℂ) (-1 : ZMod 7) = 1
    exact MulChar.one_apply (x := (-1 : ZMod 7))
      (isUnit_neg_one : IsUnit (-1 : ZMod 7))
  rw [hv, htriv] at hneg
  norm_num at hneg

/-- вложение ℝ → ℂ: предел при s → 1⁺ равен 1 -/
lemma tendsto_ofReal_nhdsGT_one :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  rw [← Complex.ofReal_one]
  exact ((continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

/-- вложение ℝ → ℂ: предел при s → 1⁺ в ПРОКОЛОТОЙ окрестности 1 -/
lemma tendsto_ofReal_nhdsGT_one_ne :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  rw [← Complex.ofReal_one]
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ => (s : ℂ)) ?h1 ?h2
  · exact tendsto_ofReal_nhdsGT_one
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro h
    have hs' : 1 < s := by simpa using hs
    have hre : (s : ℂ).re = ((1 : ℝ) : ℂ).re := congrArg Complex.re h
    have hs1 : s = 1 := by simpa using hre
    exact (ne_of_gt hs') hs1

/-- предел (s−1)·ζ(s) при s → 1⁺ (вещественная переменная) равен 1:
перенос `riemannZeta_residue_one` (ℂ, 𝓝[≠]) вдоль вложения ℝ → ℂ. -/
lemma tendsto_sub_one_mul_riemannZeta_gt :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (1 : ℂ)) := by
  exact riemannZeta_residue_one.comp tendsto_ofReal_nhdsGT_one_ne

/-- L(1, χ₇): специальное значение через residue ζ_K7. Если на Re s > 1 выполнена
факторизация ζ_K7(s) = ζ(s)·L(s,χ₇) (цель W-D3/`zetaFactorGoal`, гипотеза
`hFactor`), то L(1,χ₇) = residue ζ_K7 = π·h(K7)/√7 (residue — §4; порт K11: p = 7). -/
theorem specialValue_K7_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K7 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      (((Real.pi * (NumberField.classNumber K7 : ℝ)) / Real.sqrt (7 : ℝ)) : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p 7 ≠ 1 := chi_p7_ne_one
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p 7)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p 7) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p 7)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p 7) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1)) := by
    exact hLnhds.comp tendsto_ofReal_nhdsGT_one
  have hz := tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 7) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta K7 (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 7) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hres : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta K7 (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K7 : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K7)
  have hres_eq : ((NumberField.dedekindZeta_residue K7 : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 :=
    tendsto_nhds_unique (hres.congr' heq) hmul
  rw [dedekindZeta_residue_K7] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

-- =====================================================================
-- §6. Итоговые формулировки в стиле ROADMAP (E-C) для K7
-- =====================================================================

/-- E-C(1)/W-E1 для K7: из данных мнимого квадратичного поля (r1=0, r2=1,
reg=1, torsion=2, discr=−7 — ВСЁ доказано выше: witness_p7 + §2–§3!)
residue ζ_K7 = π·h(K7)/√7 (соответствует `AnalyticL.residueGoal` для p=7). -/
theorem residueGoal_K7 :
    NumberField.InfinitePlace.nrRealPlaces K7 = 0 ∧
    NumberField.InfinitePlace.nrComplexPlaces K7 = 1 ∧
    NumberField.Units.regulator K7 = 1 ∧ NumberField.Units.torsionOrder K7 = 2 ∧
    NumberField.discr K7 = -((7 : ℤ)) →
      NumberField.dedekindZeta_residue K7 =
        (Real.pi * (NumberField.classNumber K7 : ℝ)) / Real.sqrt (7 : ℝ) := by
  intro h
  exact dedekindZeta_residue_K7

/-- E-C(2)/W-E2: special value L(1,χ₇) = π·h(K7)/√7 при условии факторизации
(соответствует `AnalyticL.specialValueGoal` для p=7, K=K7; hfac — цель W-D3). -/
theorem specialValueGoal_K7_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K7 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s) :
    NumberField.discr K7 = -((7 : ℤ)) →
      DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
        (((Real.pi * (NumberField.classNumber K7 : ℝ)) / Real.sqrt (7 : ℝ)) : ℂ) := by
  intro hd
  exact specialValue_K7_of_factorization hfac

-- =====================================================================
-- §7. Численная residue-витрина: h(K7) = 1 (witness_p7) в безусловную
--      residue-формулу §4: residue ζ_K7 = π/√7.
-- =====================================================================

/-- **h(K7) = 1**: witness — `WitnessP7.witness7_classNumber_one` (witness_p7.lean,
Минковский ⟹ PID: `ringOfIntegers_PID`). -/
theorem classNumber_K7_eq_one : NumberField.classNumber K7 = 1 :=
  WitnessP7.witness7_classNumber_one

/-- **Численная residue-витрина K7**: residue ζ_K7 = π/√7 — подстановка
h(K7) = 1 в безусловную `dedekindZeta_residue_K7` = π·h(K7)/√7 (§4). -/
theorem dedekindZeta_residue_K7_one :
    NumberField.dedekindZeta_residue K7 = Real.pi / Real.sqrt 7 := by
  rw [dedekindZeta_residue_K7]
  rw [classNumber_K7_eq_one]
  norm_num

/-- Итоговая residue-витрина K7 (имя из ROADMAP/задачи; то же, что
`dedekindZeta_residue_K7_one`): residue ζ_K7 = π/√7 БЕЗУСЛОВНО. -/
theorem residue_value_K7 :
    NumberField.dedekindZeta_residue K7 = Real.pi / Real.sqrt 7 :=
  dedekindZeta_residue_K7_one

/-- **Численное специальное значение K7**: L(1,χ₇) = π/√7 при гипотезе
факторизации ζ_K7 = ζ·L(χ₇) на Re s > 1 (`hfac`, W-D3) — подстановка
h(K7) = 1 в `specialValue_K7_of_factorization` (§5), образец —
`specialValue_K11_one_of_factorization`. -/
theorem specialValue_K7_one_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K7 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      ((Real.pi / Real.sqrt (7 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
        (((Real.pi * (NumberField.classNumber K7 : ℝ)) / Real.sqrt (7 : ℝ)) : ℂ) :=
      specialValue_K7_of_factorization hfac
    _ = ((Real.pi / Real.sqrt (7 : ℝ)) : ℂ) := by
      have hc : (NumberField.classNumber K7 : ℝ) = (1 : ℝ) := by
        rw [classNumber_K7_eq_one]
        norm_num
      simp [hc]

/-- Сшивка для p = 7 закрыта modulo zetaFactor (как для K11/K23 в analytic_special):
E-C даёт residue ζ_K7 = π·h(K7)/√7 и (при hfac) L(1,χ₇) = π·h(K7)/√7;
witness_p7 (`witness7_classNumber_one`, 𝓞 K7 — PID) даёт h(K7) = 1, т.е.
residue = π/√7 (`residue_value_K7`); численно h₋(7) = 1 = classNumber K7
(связка h₋(p) = h(−p) = classNumber Kp — цель E-D, `glueGoalFinal`). -/
lemma K7_glue_comment : True := by trivial

-- =====================================================================
-- §8. K7-ФИНАЛ: L(1,χ₇) = π/√7 БЕЗУСЛОВНО (specialValue-мост:
--      zetaK7_unconditional + residue ζ_K7 = π/√7; образец —
--      `specialValue_K23_unconditional`, coeff_identity23_final.lean)
-- =====================================================================

/-- **L(1,χ₇) = π/√7 БЕЗУСЛОВНО** (K7-финал, задача E-C/K7d): подстановка
безусловной факторизации ζ_K7 = ζ·L(χ₇) на Re s > 1
(`CoeffIdentity7.zetaK7_unconditional` — coeff_identity7.lean, собрана из
`coeffIdentityK7_proved` через
`dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`) в
`specialValue_K7_one_of_factorization` (§7; внутри неё — §5-мост: предельный
переход (s−1)·ζ_K7(s) → (s−1)·ζ(s)·L(s,χ₇) при s → 1⁺, сокращение (s−1)-множителя
ζ, residue ζ_K7 из §4, и h(K7) = 1 из witness_p7 — `classNumber_K7_eq_one`).
Мост повторяет шаги `specialValue_K23_three_of_factorization`; гипотеза hfac
(W-D3) здесь закрыта zetaK7_unconditional. -/
theorem specialValue_K7_unconditional :
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      ((Real.pi / Real.sqrt (7 : ℝ)) : ℂ) := by
  exact specialValue_K7_one_of_factorization
    (fun s hs => CoeffIdentity7.zetaK7_unconditional hs)

/-- Итоговая запись K7-финала: L(1,χ₇) = π·1/√7 с h = 1 = classNumber K7
(полностью развёрнутая форма, зеркало `specialValue_K23_three`: здесь
специальное значение уже численно = π/√7; левая часть совпадает с
`specialValue_K7_unconditional`). -/
theorem specialValue_K7_h1 :
    DirichletCharacter.LFunction (AnalyticL.chi_p 7) 1 =
      ((Real.pi * (1 : ℝ) / Real.sqrt (7 : ℝ)) : ℂ) := by
  simpa using specialValue_K7_unconditional

end AnalyticSpecial7
