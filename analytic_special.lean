import analytic_ground
import analytic_L
import analytic_primitive
import WitnessP23
import p23_final_assemble
import witness_more
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Сборка (проект ath/lean; нужны olean'ы E-A/E-B в корне или .lake/build/lib/lean):
```
lake env lean -R . -o analytic_ground.olean analytic_ground.lean
lake env lean -R . -o analytic_L.olean analytic_L.lean
LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . analytic_special.lean
```
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-!
# analytic_special.lean — задача E-C: специальное значение L(1,χ_p) и residue ζ_K для K11

Продолжение E-A (`analytic_ground.lean`: K11 = AdjoinRoot (X²−X+3), discr_K11 = −11,
r1 = 0, r2 = 1) и E-B (`analytic_L.lean`: χ_p = (·/p) как `DirichletCharacter ℂ p`,
формулировки `residueGoal`/`specialValueGoal`). Здесь, для КОНКРЕТНОГО поля
K11 = ℚ(√−11), доказываются (rc=0, без sorry/axiom):

1. **Кручение и единицы** (§1–§2): КАЖДАЯ единица 𝓞 K11 равна ±1
   (`unit_eq_one_or_neg_one_K11`: через норму N(a+b·ω) = a²+ab+3b², |N|=1
   и положительность квадратичной формы); отсюда `torsionOrder_K11 = 2`
   (структура как в mathlib `Units.torsionOrder_eq_two_of_odd_finrank`).

2. **Регулятор** (§3): `regulator_K11 = 1` — ранг 0: матрица (в формуле
   `Units.regulator_eq_det`) индексирована пустым типом {w // w ≠ w₀}, детерминант
   пустой матрицы = 1 (`Matrix.det_isEmpty`).

3. **Residue ζ_K11** (§4): подстановка r1 = 0, r2 = 1, reg = 1, torsion = 2,
   discr = −11 в `dedekindZeta_residue_def` (формула числа классов в mathlib):
   `dedekindZeta_residue K11 = π·h(K11)/√11`.

4. **Специальное значение** (§5): если выполнена факторизация
   ζ_K11(s) = ζ(s)·L(s,χ₁₁) на Re s > 1 (цель W-D3/`zetaFactorGoal`, гипотеза
   `hFactor` — НЕ доказана в E-A/E-B), то L(1,χ₁₁) = π·h(K11)/√11
   (`specialValue_K11_of_factorization`): умножение пределов
   `tendsto_sub_one_mul_dedekindZeta_nhdsGT` + `riemannZeta_residue_one` +
   дифференцируемость `LFunction`; единственность предела даёт
   residue = L(1,χ), а residue посчитан в §4.

Остаётся (для полной цепочки E-C → E-D, за пределами этого файла): доказать
факторизацию ζ_K = ζ·L(χ_{−p}) на Re s > 1 (`hFactor`), примитивность χ_p
и ФУ (E-B), вещественность L(1,χ) — см. ROADMAP_MULTIMACHINE.md блок E и
SWARM_HANDOFF_v2_20260908.md §5б (W-D3, W-D5, W-E1..W-E4).
-/

noncomputable section

open scoped Real NumberField Topology
open Complex
open AnalyticGround
open Filter

namespace AnalyticSpecial

/-- p = 11 простое (инстанс для `chi_p 11`; в mathlib нет готового). -/
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- =====================================================================
-- §1. Алгебра в K11: умножение на ω в координатах (u, v) и репры базиса
-- =====================================================================

/-- ω² = ω − 3, где 3 как рациональная константа -/
lemma omega11_sq_map : omega11 ^ 2 = omega11 - algebraMap ℚ K11 (3 : ℚ) := by
  rw [omega11_sq]
  rw [show (3 : K11) = algebraMap ℚ K11 (3 : ℚ) by norm_num]

/-- (u + vω)·ω = −3v + (u+v)ω (координатное умножение на ω) -/
lemma mul_omega11_eq (u v : ℚ) :
    (algebraMap ℚ K11 u + algebraMap ℚ K11 v * omega11) * omega11 =
      algebraMap ℚ K11 (-(3 * v)) + algebraMap ℚ K11 (u + v) * omega11 := by
  calc
    (algebraMap ℚ K11 u + algebraMap ℚ K11 v * omega11) * omega11
        = algebraMap ℚ K11 u * omega11 + algebraMap ℚ K11 v * (omega11 ^ 2) := by ring
    _ = algebraMap ℚ K11 u * omega11 + algebraMap ℚ K11 v *
        (omega11 - algebraMap ℚ K11 (3 : ℚ)) := by
        rw [omega11_sq_map]
    _ = algebraMap ℚ K11 (-(3 * v)) + algebraMap ℚ K11 (u + v) * omega11 := by
        rw [mul_sub, ← map_mul, mul_comm v (3 : ℚ), map_neg, map_add, map_mul]
        ring

/-- z·ω в ℤ-базисе (1, ω): координаты (−3v, u+v), если z = u + vω -/
lemma repr_mul_omega11 {z : K11} {u v : ℚ}
    (hz : z = u • (1 : K11) + v • omega11) :
    basis_K11.repr (z * omega11) 0 = -(3 * v) ∧
    basis_K11.repr (z * omega11) 1 = u + v := by
  rw [hz, smul_coord_alg u v]
  rw [mul_omega11_eq u v]
  rw [← smul_coord_alg (-(3 * v)) (u + v)]
  exact basis_K11_repr_coord (u := -(3 * v)) (v := u + v) rfl

-- =====================================================================
-- §2. Единицы 𝓞 K11 и torsionOrder K11 = 2
-- =====================================================================

/-- Норма N(x) = a² + ab + 3b² для x = a + b·ω ∈ 𝓞 K11 (через матрицу
умножения в ℚ-базисе (1, ω): `Algebra.norm_eq_matrix_det`). -/
theorem norm_coord_K11 {x : (𝓞 K11)ˣ} {a b : ℤ}
    (hab : (x : K11) = algebraMap ℚ K11 (a : ℚ) + algebraMap ℚ K11 (b : ℚ) * omega11) :
    Algebra.norm ℚ (x : K11) = (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det basis_K11]
  have hM : Algebra.leftMulMatrix basis_K11 (x : K11) =
      !![(a : ℚ), -(3 * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    have hsmul : (x : K11) = (a : ℚ) • (1 : K11) + (b : ℚ) • omega11 := by
      rw [← smul_coord_alg (a : ℚ) (b : ℚ)] at hab
      simpa using hab
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K11_0, mul_one,
        (basis_K11_repr_coord hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K11_1, (repr_mul_omega11 hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K11_0, mul_one,
        (basis_K11_repr_coord hsmul).2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K11_1, (repr_mul_omega11 hsmul).2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица кольца целых K11 равна ±1.
Доказательство: x = a + b·ω (a,b ∈ ℤ — ℤ-базис 𝓞 K11), |N(x)| = 1
(`NumberField.Units.norm`), N(x) = a²+ab+3b² ≥ 0, откуда a²+ab+3b² = 1;
4·(a²+ab+3b²) = (2a+b)² + 11b² = 4 ⟹ b = 0, a = ±1. -/
theorem unit_eq_one_or_neg_one_K11 (x : (𝓞 K11)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases integral_basis11 (x : 𝓞 K11) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : K11) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 :=
    norm_coord_K11 (x := x) (a := a) (b := b) hab
  have hnorm1 : |Algebra.norm ℚ (x : K11)| = 1 := by
    simpa using (NumberField.Units.norm (K := K11) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 11 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 11 * (b : ℚ) ^ 2 = 4 := by
      have h4' : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 3 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 11 * (b : ℚ) ^ 2 := by ring
      rw [hquad] at h4'
      norm_num at h4'
      exact h4'.symm
    have hle : 11 * (b : ℚ) ^ 2 ≤ 4 := by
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
    have hxK : (x : K11) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K11) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- элементы torsion-подгруппы K11: только ±1 (следствие классификации единиц) -/
lemma torsion_eq_one_or_neg_one_K11 (x : NumberField.Units.torsion K11) :
    (x : (𝓞 K11)ˣ) = 1 ∨ (x : (𝓞 K11)ˣ) = -1 :=
  unit_eq_one_or_neg_one_K11 x.1

/-- torsionOrder K11 = 2: torsion-подгруппа = {±1} (структура доказательства —
как в mathlib `Units.torsionOrder_eq_two_of_odd_finrank`, но без Odd finrank:
единицы мы классифицировали напрямую). -/
theorem torsionOrder_K11 : NumberField.Units.torsionOrder K11 = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K11) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one_K11 x

-- =====================================================================
-- §3. Регулятор: rank K11 = 0 ⟹ регулятор (covolume пустой матрицы) = 1
-- =====================================================================

/-- у K11 ровно одно бесконечное место: card (InfinitePlace K11) = r1 + r2 = 1 -/
lemma card_infinitePlace_K11 : Fintype.card (NumberField.InfinitePlace K11) = 1 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [nrRealPlaces_zero11, nrComplexPlaces_one11]

/-- ранг группы единиц K11 равен 0 (все единицы — корни из 1, см. §2) -/
lemma rank_K11 : NumberField.Units.rank K11 = 0 := by
  change Fintype.card (NumberField.InfinitePlace K11) - 1 = 0
  rw [card_infinitePlace_K11]

/-- регулятор K11 = 1: по формуле `Units.regulator_eq_det` матрица регулятора
индексирована пустым типом (w' — единственное место, исключаем его; rank = 0),
детерминант пустой матрицы = 1. -/
theorem regulator_K11 : NumberField.Units.regulator K11 = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace K11) = 1 := card_infinitePlace_K11
  let e0 : NumberField.InfinitePlace K11 ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace K11 := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace K11, w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace K11 // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  haveI : IsEmpty (Fin (NumberField.Units.rank K11)) := by
    rw [rank_K11]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace K11 // w ≠ w'} ≃ Fin (NumberField.Units.rank K11) :=
    Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K11) w' e]
  simp

-- =====================================================================
-- §4. Residue ζ_K11 в явных константах (W-E1 для K11)
-- =====================================================================

/-- residue ζ_K11 = π·h(K11)/√11 при условии torsionOrder = 2, regulator = 1,
r1 = 0, r2 = 1, discr = −11 — подстановка в `dedekindZeta_residue_def`. -/
theorem dedekindZeta_residue_K11_of_torsion_reg
    (htor : NumberField.Units.torsionOrder K11 = 2)
    (hreg : NumberField.Units.regulator K11 = 1) :
    NumberField.dedekindZeta_residue K11 =
      (Real.pi * (NumberField.classNumber K11 : ℝ)) / Real.sqrt 11 := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [nrRealPlaces_zero11, nrComplexPlaces_one11, hreg, htor, discr_K11]
  norm_num
  field_simp [show (Real.sqrt (11 : ℝ)) ≠ 0 from (Real.sqrt_pos_of_pos (by norm_num)).ne']

/-- БЕЗУСЛОВНАЯ формула residue для K11: torsionOrder = 2 и regulator = 1 доказаны
выше, так что residue ζ_K11 = π·h(K11)/√11. -/
theorem dedekindZeta_residue_K11 :
    NumberField.dedekindZeta_residue K11 =
      (Real.pi * (NumberField.classNumber K11 : ℝ)) / Real.sqrt 11 :=
  dedekindZeta_residue_K11_of_torsion_reg torsionOrder_K11 regulator_K11

-- =====================================================================
-- §5. Специальное значение L(1, χ₁₁) = π·h(K11)/√11
--      (при гипотезе факторизации ζ_K11 = ζ·L(χ₁₁) на Re s > 1)
-- =====================================================================

/-- χ₁₁ нетривиален: χ₁₁(−1) = −1 ≠ 1 (нужно для дифференцируемости L в 1). -/
theorem chi_p11_ne_one : AnalyticL.chi_p 11 ≠ 1 := by
  intro h
  have hneg := DFunLike.congr_fun h (-1 : ZMod 11)
  have hv : AnalyticL.chi_p 11 (-1 : ZMod 11) = -1 :=
    AnalyticL.chi_p_neg_one 11 (by norm_num)
  have htriv : (1 : DirichletCharacter ℂ 11) (-1 : ZMod 11) = 1 := by
    change (1 : MulChar (ZMod 11) ℂ) (-1 : ZMod 11) = 1
    exact MulChar.one_apply (x := (-1 : ZMod 11))
      (isUnit_neg_one : IsUnit (-1 : ZMod 11))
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

/-- L(1, χ₁₁): специальное значение через residue ζ_K11. Если на Re s > 1 выполнена
факторизация ζ_K11(s) = ζ(s)·L(s,χ₁₁) (цель W-D3/`zetaFactorGoal`), то умножение
пределов в s → 1⁺ даёт L(1,χ₁₁) = residue ζ_K11 = π·h(K11)/√11 (residue — §4). -/
theorem specialValue_K11_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K11 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      (((Real.pi * (NumberField.classNumber K11 : ℝ)) / Real.sqrt (11 : ℝ)) : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p 11 ≠ 1 := chi_p11_ne_one
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p 11)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p 11) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p 11)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p 11) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1)) := by
    exact hLnhds.comp tendsto_ofReal_nhdsGT_one
  have hz := tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 11) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta K11 (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 11) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hres : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta K11 (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K11 : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K11)
  have hres_eq : ((NumberField.dedekindZeta_residue K11 : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 :=
    tendsto_nhds_unique (hres.congr' heq) hmul
  rw [dedekindZeta_residue_K11] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

-- =====================================================================
-- §6. Итоговые формулировки в стиле ROADMAP (E-C)
-- =====================================================================

/-- E-C(1)/W-E1 для K11: из данных мнимого квадратичного поля (r1=0, r2=1,
reg=1, torsion=2, discr=−11 — ВСЁ доказано выше для K11, вместе с reg/torsion!)
residue ζ_K11 = π·h(K11)/√11 (соответствует `AnalyticL.residueGoal` для p=11, K=K11). -/
theorem residueGoal_K11 :
    NumberField.InfinitePlace.nrRealPlaces K11 = 0 ∧
    NumberField.InfinitePlace.nrComplexPlaces K11 = 1 ∧
    NumberField.Units.regulator K11 = 1 ∧ NumberField.Units.torsionOrder K11 = 2 ∧
    NumberField.discr K11 = -((11 : ℤ)) →
      NumberField.dedekindZeta_residue K11 =
        (Real.pi * (NumberField.classNumber K11 : ℝ)) / Real.sqrt (11 : ℝ) := by
  intro h
  exact dedekindZeta_residue_K11

/-- E-C(2)/W-E2: special value L(1,χ₁₁) = π·h(K11)/√11 при условии факторизации
(соответствует `AnalyticL.specialValueGoal` для p=11, K=K11; hfac — цель W-D3). -/
theorem specialValueGoal_K11_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K11 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s) :
    NumberField.discr K11 = -((11 : ℤ)) →
      DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
        (((Real.pi * (NumberField.classNumber K11 : ℝ)) / Real.sqrt (11 : ℝ)) : ℂ) := by
  intro hd
  exact specialValue_K11_of_factorization hfac

end AnalyticSpecial

-- =====================================================================
--  E-C для K23 = ℚ(√−23) (p = 23, c = 6 = cOfP 23): ПОЛНЫЙ ПОРТ K11-секции
--  с заменой 3→6 (форма N(a+bω) = a²+ab+6b²), 11→23, √11→√23.
--
--  Источники фактов о K23 (namespace WitnessP23): witness_p23.lean
--  (K23 = AdjoinRoot (X²−X+6), omega23_sq : ω² = ω − 6, discr_K23 = −23,
--  integral_basis23, basis_K23, nrRealPlaces_zero/nrComplexPlaces_one)
--  и p23_final_assemble.lean (A2: classNumber_K23_eq_three — h(K23) = 3).
--  Новые теоремы (все rc=0, 0 sorry/axiom):
--    torsionOrder_K23 = 2, regulator_K23 = 1,
--    dedekindZeta_residue_K23 = π·h(K23)/√23, dedekindZeta_residue_K23_three = 3π/√23,
--    specialValue_K23_of_factorization: L(1,χ₂₃) = π·h(K23)/√23 при hfac
--    (χ₂₃ = AnalyticL.chi_p 23, chi_p_neg_one: 23 % 4 = 3).
--  Сшивка p = 23 закрыта modulo zetaFactor (как для K11): численно
--  h₋(23) = 3 = classNumber K23 (wh_hminus23 в master_cn23 + classNumber_K23_eq_three).
-- =====================================================================
namespace AnalyticSpecial

open scoped Real NumberField Topology
open Complex
open Filter
open WitnessP23

/-- p = 23 простое (инстанс для `chi_p 23`; в mathlib нет готового). -/
instance : Fact (Nat.Prime 23) := ⟨by decide⟩

-- =====================================================================
-- §7. Алгебра в K23: умножение на ω23 в координатах (u, v) и репры базиса
-- =====================================================================

/-- ω² = ω − 6, где 6 как рациональная константа -/
lemma omega23_sq_map : omega23 ^ 2 = omega23 - algebraMap ℚ K23 (6 : ℚ) := by
  rw [omega23_sq]
  rw [show (6 : K23) = algebraMap ℚ K23 (6 : ℚ) by norm_num]

/-- (u + v·ω23)·ω23 = −6v + (u+v)·ω23 (координатное умножение на ω23) -/
lemma mul_omega23_eq (u v : ℚ) :
    (algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23) * omega23 =
      algebraMap ℚ K23 (-(6 * v)) + algebraMap ℚ K23 (u + v) * omega23 := by
  calc
    (algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23) * omega23
        = algebraMap ℚ K23 u * omega23 + algebraMap ℚ K23 v * (omega23 ^ 2) := by ring
    _ = algebraMap ℚ K23 u * omega23 + algebraMap ℚ K23 v *
        (omega23 - algebraMap ℚ K23 (6 : ℚ)) := by
        rw [omega23_sq_map]
    _ = algebraMap ℚ K23 (-(6 * v)) + algebraMap ℚ K23 (u + v) * omega23 := by
        rw [mul_sub, ← map_mul, mul_comm v (6 : ℚ), map_neg, map_add, map_mul]
        ring

/-- z·ω23 в ℚ-базисе (1, ω23): координаты (−6v, u+v), если z = u + v·ω23 -/
lemma repr_mul_omega23 {z : K23} {u v : ℚ}
    (hz : z = u • (1 : K23) + v • omega23) :
    basis_K23.repr (z * omega23) 0 = -(6 * v) ∧
    basis_K23.repr (z * omega23) 1 = u + v := by
  rw [hz, WitnessP23.smul_coord_alg u v]
  rw [mul_omega23_eq u v]
  rw [← WitnessP23.smul_coord_alg (-(6 * v)) (u + v)]
  exact basis_K23_repr_coord (u := -(6 * v)) (v := u + v) rfl

-- =====================================================================
-- §8. Единицы 𝓞 K23 и torsionOrder K23 = 2
-- =====================================================================

/-- Норма N(x) = a² + ab + 6b² для x = a + b·ω ∈ 𝓞 K23 (через матрицу
умножения в ℚ-базисе (1, ω23): `Algebra.norm_eq_matrix_det`). -/
theorem norm_coord_K23 {x : (𝓞 K23)ˣ} {a b : ℤ}
    (hab : (x : K23) = algebraMap ℚ K23 (a : ℚ) + algebraMap ℚ K23 (b : ℚ) * omega23) :
    Algebra.norm ℚ (x : K23) = (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det basis_K23]
  have hM : Algebra.leftMulMatrix basis_K23 (x : K23) =
      !![(a : ℚ), -(6 * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    have hsmul : (x : K23) = (a : ℚ) • (1 : K23) + (b : ℚ) • omega23 := by
      rw [← WitnessP23.smul_coord_alg (a : ℚ) (b : ℚ)] at hab
      simpa using hab
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K23_0, mul_one,
        (basis_K23_repr_coord hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K23_1, (repr_mul_omega23 hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K23_0, mul_one,
        (basis_K23_repr_coord hsmul).2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, basis_K23_1, (repr_mul_omega23 hsmul).2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица кольца целых K23 равна ±1.
Доказательство: x = a + b·ω (a,b ∈ ℤ — ℤ-базис 𝓞 K23), |N(x)| = 1
(`NumberField.Units.norm`), N(x) = a²+ab+6b² ≥ 0, откуда a²+ab+6b² = 1;
4·(a²+ab+6b²) = (2a+b)² + 23b² = 4 ⟹ b = 0, a = ±1. -/
theorem unit_eq_one_or_neg_one_K23 (x : (𝓞 K23)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases integral_basis23 (x : 𝓞 K23) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : K23) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 :=
    norm_coord_K23 (x := x) (a := a) (b := b) hab
  have hnorm1 : |Algebra.norm ℚ (x : K23)| = 1 := by
    simpa using (NumberField.Units.norm (K := K23) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 23 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 23 * (b : ℚ) ^ 2 = 4 := by
      have h4' : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 6 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 23 * (b : ℚ) ^ 2 := by ring
      rw [hquad] at h4'
      norm_num at h4'
      exact h4'.symm
    have hle : 23 * (b : ℚ) ^ 2 ≤ 4 := by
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
    have hxK : (x : K23) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K23) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- элементы torsion-подгруппы K23: только ±1 (следствие классификации единиц) -/
lemma torsion_eq_one_or_neg_one_K23 (x : NumberField.Units.torsion K23) :
    (x : (𝓞 K23)ˣ) = 1 ∨ (x : (𝓞 K23)ˣ) = -1 :=
  unit_eq_one_or_neg_one_K23 x.1

/-- torsionOrder K23 = 2: torsion-подгруппа = {±1} (порт доказательства K11) -/
theorem torsionOrder_K23 : NumberField.Units.torsionOrder K23 = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K23) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one_K23 x

-- =====================================================================
-- §9. Регулятор: rank K23 = 0 ⟹ регулятор (covolume пустой матрицы) = 1
-- =====================================================================

/-- у K23 ровно одно бесконечное место: card (InfinitePlace K23) = r1 + r2 = 1 -/
lemma card_infinitePlace_K23 : Fintype.card (NumberField.InfinitePlace K23) = 1 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [nrRealPlaces_zero, nrComplexPlaces_one]

/-- ранг группы единиц K23 равен 0 (все единицы — корни из 1, см. §8) -/
lemma rank_K23 : NumberField.Units.rank K23 = 0 := by
  change Fintype.card (NumberField.InfinitePlace K23) - 1 = 0
  rw [card_infinitePlace_K23]

/-- регулятор K23 = 1 (порт K11: матрица регулятора индексирована пустым типом) -/
theorem regulator_K23 : NumberField.Units.regulator K23 = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace K23) = 1 := card_infinitePlace_K23
  let e0 : NumberField.InfinitePlace K23 ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace K23 := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace K23, w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace K23 // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  haveI : IsEmpty (Fin (NumberField.Units.rank K23)) := by
    rw [rank_K23]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace K23 // w ≠ w'} ≃ Fin (NumberField.Units.rank K23) :=
    Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K23) w' e]
  simp

-- =====================================================================
-- §10. Residue ζ_K23 в явных константах (W-E1 для K23)
-- =====================================================================

/-- residue ζ_K23 = π·h(K23)/√23 при условии torsionOrder = 2, regulator = 1,
r1 = 0, r2 = 1, discr = −23 — подстановка в `dedekindZeta_residue_def`. -/
theorem dedekindZeta_residue_K23_of_torsion_reg
    (htor : NumberField.Units.torsionOrder K23 = 2)
    (hreg : NumberField.Units.regulator K23 = 1) :
    NumberField.dedekindZeta_residue K23 =
      (Real.pi * (NumberField.classNumber K23 : ℝ)) / Real.sqrt 23 := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [nrRealPlaces_zero, nrComplexPlaces_one, hreg, htor, discr_K23]
  norm_num
  field_simp [show (Real.sqrt (23 : ℝ)) ≠ 0 from (Real.sqrt_pos_of_pos (by norm_num)).ne']

/-- БЕЗУСЛОВНАЯ формула residue для K23: torsionOrder = 2 и regulator = 1 доказаны
выше, так что residue ζ_K23 = π·h(K23)/√23. -/
theorem dedekindZeta_residue_K23 :
    NumberField.dedekindZeta_residue K23 =
      (Real.pi * (NumberField.classNumber K23 : ℝ)) / Real.sqrt 23 :=
  dedekindZeta_residue_K23_of_torsion_reg torsionOrder_K23 regulator_K23

/-- residue ζ_K23 = 3π/√23 (при подстановке h(K23) = 3 из A2:
`classNumber_K23_eq_three`, p23_final_assemble.lean). -/
theorem dedekindZeta_residue_K23_three :
    NumberField.dedekindZeta_residue K23 = 3 * Real.pi / Real.sqrt 23 := by
  rw [dedekindZeta_residue_K23, classNumber_K23_eq_three]
  norm_num
  ring

-- =====================================================================
-- §11. Специальное значение L(1, χ₂₃) = π·h(K23)/√23
--       (при гипотезе факторизации ζ_K23 = ζ·L(χ₂₃) на Re s > 1)
-- =====================================================================

/-- χ₂₃ нетривиален: χ₂₃(−1) = −1 ≠ 1 (нужно для дифференцируемости L в 1). -/
theorem chi_p23_ne_one : AnalyticL.chi_p 23 ≠ 1 := by
  intro h
  have hneg := DFunLike.congr_fun h (-1 : ZMod 23)
  have hv : AnalyticL.chi_p 23 (-1 : ZMod 23) = -1 :=
    AnalyticL.chi_p_neg_one 23 (by norm_num)
  have htriv : (1 : DirichletCharacter ℂ 23) (-1 : ZMod 23) = 1 := by
    change (1 : MulChar (ZMod 23) ℂ) (-1 : ZMod 23) = 1
    exact MulChar.one_apply (x := (-1 : ZMod 23))
      (isUnit_neg_one : IsUnit (-1 : ZMod 23))
  rw [hv, htriv] at hneg
  norm_num at hneg

/-- L(1, χ₂₃): специальное значение через residue ζ_K23. Если на Re s > 1 выполнена
факторизация ζ_K23(s) = ζ(s)·L(s,χ₂₃) (цель W-D3/`zetaFactorGoal`, гипотеза
`hFactor`), то L(1,χ₂₃) = residue ζ_K23 = π·h(K23)/√23 (порт K11: p = 23). -/
theorem specialValue_K23_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K23 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
      (((Real.pi * (NumberField.classNumber K23 : ℝ)) / Real.sqrt (23 : ℝ)) : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p 23 ≠ 1 := chi_p23_ne_one
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p 23)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p 23) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p 23)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p 23) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1)) := by
    exact hLnhds.comp tendsto_ofReal_nhdsGT_one
  have hz := tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 23) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta K23 (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 23) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hres : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta K23 (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K23 : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K23)
  have hres_eq : ((NumberField.dedekindZeta_residue K23 : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 :=
    tendsto_nhds_unique (hres.congr' heq) hmul
  rw [dedekindZeta_residue_K23] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

/-- L(1, χ₂₃) = 3π/√23 при hfac и h(K23) = 3 (A2). -/
theorem specialValue_K23_three_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K23 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
      ((3 * Real.pi / Real.sqrt (23 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
        (((Real.pi * (NumberField.classNumber K23 : ℝ)) / Real.sqrt (23 : ℝ)) : ℂ) :=
      specialValue_K23_of_factorization hfac
    _ = ((3 * Real.pi / Real.sqrt (23 : ℝ)) : ℂ) := by
      have hc : (NumberField.classNumber K23 : ℝ) = (3 : ℝ) := by
        rw [classNumber_K23_eq_three]
        norm_num
      rw [hc]
      apply Complex.ext
      · simp
        ring
      · simp

-- =====================================================================
-- §12. Итоговые формулировки в стиле ROADMAP (E-C) для K23
-- =====================================================================

/-- E-C(1)/W-E1 для K23: из данных мнимого квадратичного поля (r1=0, r2=1,
reg=1, torsion=2, discr=−23 — ВСЁ доказано выше для K23, вместе с reg/torsion!)
residue ζ_K23 = π·h(K23)/√23 (соответствует `AnalyticL.residueGoal` для p=23). -/
theorem residueGoal_K23 :
    NumberField.InfinitePlace.nrRealPlaces K23 = 0 ∧
    NumberField.InfinitePlace.nrComplexPlaces K23 = 1 ∧
    NumberField.Units.regulator K23 = 1 ∧ NumberField.Units.torsionOrder K23 = 2 ∧
    NumberField.discr K23 = -((23 : ℤ)) →
      NumberField.dedekindZeta_residue K23 =
        (Real.pi * (NumberField.classNumber K23 : ℝ)) / Real.sqrt (23 : ℝ) := by
  intro h
  exact dedekindZeta_residue_K23

/-- E-C(2)/W-E2: special value L(1,χ₂₃) = π·h(K23)/√23 при условии факторизации
(соответствует `AnalyticL.specialValueGoal` для p=23, K=K23; hfac — цель W-D3). -/
theorem specialValueGoal_K23_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K23 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s) :
    NumberField.discr K23 = -((23 : ℤ)) →
      DirichletCharacter.LFunction (AnalyticL.chi_p 23) 1 =
        (((Real.pi * (NumberField.classNumber K23 : ℝ)) / Real.sqrt (23 : ℝ)) : ℂ) := by
  intro hd
  exact specialValue_K23_of_factorization hfac

/-- Аналитическая сшивка для p = 23 закрыта modulo zetaFactor (как для K11):
E-C даёт residue ζ_K23 = π·h(K23)/√23 и (при hfac) L(1,χ₂₃) = π·h(K23)/√23;
A2 (`classNumber_K23_eq_three`) даёт h(K23) = 3, т.е. residue = 3π/√23
(`dedekindZeta_residue_K23_three`); численно h₋(23) = 3 = classNumber K23
(`wh_hminus23` в master_cn23; связка h₋(p) = h(−p) = classNumber Kp — цель E-D,
`glueGoalFinal`). -/
lemma K23_glue_comment : True := by trivial

end AnalyticSpecial

-- =====================================================================
-- §13. E-B-сводка для K11/K23: примитивность χ_p и функциональное
--      уравнение (W-B3/W-B4). Полные доказательства — в
--      analytic_primitive.lean (namespace AnalyticPrimitive, rc=0):
--      `chi_p_primitive` / `chi_p_primitive_of_three_mod_four` (W-B3),
--      `fe_one_sub_p_inv` / `fe_one_sub_p` (W-B4). Здесь — инстанцирование
--      для p = 11 и p = 23 (≡ 3 mod 4) в терминах `AnalyticL.chi_p`.
-- =====================================================================
namespace AnalyticSpecial

/-- Примитивность χ_p для p ≡ 3 (mod 4) — общая форма (W-B3).
В mathlib `IsPrimitive χ := conductor χ = n` (уровень равен conductor'у;
DirichletCharacter/Basic.lean:292). Для простого p: conductor χ_p ∣ p
(`conductor_dvd_level`) и conductor χ_p ≠ 1: иначе χ_p = 1 по
`eq_one_iff_conductor_eq_one`, а χ_p нетривиален при p ≠ 2 (`chi_p_ne_one`,
через `quadraticChar_exists_neg_one'`); у простого p нет других делителей,
значит conductor χ_p = p. (Доказательство — `AnalyticPrimitive.chi_p_primitive_of_three_mod_four`,
analytic_primitive.lean; p ≡ 3 mod 4 ⟹ p ≠ 2.) -/
theorem isPrimitive_chi_p (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    DirichletCharacter.IsPrimitive (AnalyticL.chi_p p) :=
  AnalyticPrimitive.chi_p_primitive_of_three_mod_four p hp4

/-- χ₁₁ = (·/11) примитивен: 11 простое и 11 ≡ 3 (mod 4) (W-B3 для p = 11). -/
theorem isPrimitive_chi_p11 : DirichletCharacter.IsPrimitive (AnalyticL.chi_p 11) := by
  exact isPrimitive_chi_p 11 (by norm_num)

/-- χ₂₃ = (·/23) примитивен: 23 простое и 23 ≡ 3 (mod 4) (W-B3 для p = 23). -/
theorem isPrimitive_chi_p23 : DirichletCharacter.IsPrimitive (AnalyticL.chi_p 23) := by
  exact isPrimitive_chi_p 23 (by norm_num)

/-- **ФУ для χ₁₁** (W-B4, форма mathlib с χ⁻¹): для всех s
`completedLFunction χ₁₁ (1−s) = 11^(s−1/2) · rootNumber χ₁₁ · completedLFunction χ₁₁⁻¹ s`.
Прямое применение `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`
(примитивность — `isPrimitive_chi_p11`). -/
theorem fe_chi_p11 (s : ℂ) :
    DirichletCharacter.completedLFunction (AnalyticL.chi_p 11) (1 - s) =
      (11 : ℂ) ^ (s - (1 / 2 : ℂ)) * DirichletCharacter.rootNumber (AnalyticL.chi_p 11) *
        DirichletCharacter.completedLFunction (AnalyticL.chi_p 11)⁻¹ s := by
  exact AnalyticPrimitive.fe_one_sub_p_inv 11 (by norm_num : 11 ≠ 2) s

/-- **ФУ для χ₁₁** после подстановки χ₁₁⁻¹ = χ₁₁ (`AnalyticL.chi_p_inv`: квадратичный
характер самосопряжён; значение (−1/p) = ±1) — форма `AnalyticL.feGoal`:
`completedLFunction χ₁₁ (1−s) = 11^(s−1/2) · rootNumber χ₁₁ · completedLFunction χ₁₁ s`. -/
theorem fe_chi_p11_self (s : ℂ) :
    DirichletCharacter.completedLFunction (AnalyticL.chi_p 11) (1 - s) =
      (11 : ℂ) ^ (s - (1 / 2 : ℂ)) * DirichletCharacter.rootNumber (AnalyticL.chi_p 11) *
        DirichletCharacter.completedLFunction (AnalyticL.chi_p 11) s := by
  exact AnalyticPrimitive.fe_one_sub_p 11 (by norm_num : 11 ≠ 2) s

/-- **ФУ для χ₂₃** (W-B4, форма mathlib с χ⁻¹; примитивность — `isPrimitive_chi_p23`). -/
theorem fe_chi_p23 (s : ℂ) :
    DirichletCharacter.completedLFunction (AnalyticL.chi_p 23) (1 - s) =
      (23 : ℂ) ^ (s - (1 / 2 : ℂ)) * DirichletCharacter.rootNumber (AnalyticL.chi_p 23) *
        DirichletCharacter.completedLFunction (AnalyticL.chi_p 23)⁻¹ s := by
  exact AnalyticPrimitive.fe_one_sub_p_inv 23 (by norm_num : 23 ≠ 2) s

/-- **ФУ для χ₂₃** после подстановки χ₂₃⁻¹ = χ₂₃ (`AnalyticL.chi_p_inv`) — форма
`AnalyticL.feGoal`. -/
theorem fe_chi_p23_self (s : ℂ) :
    DirichletCharacter.completedLFunction (AnalyticL.chi_p 23) (1 - s) =
      (23 : ℂ) ^ (s - (1 / 2 : ℂ)) * DirichletCharacter.rootNumber (AnalyticL.chi_p 23) *
        DirichletCharacter.completedLFunction (AnalyticL.chi_p 23) s := by
  exact AnalyticPrimitive.fe_one_sub_p 23 (by norm_num : 23 ≠ 2) s

/-- E-B(в) для p = 11 по существу: гипотеза `IsPrimitive` внутри def-цели
`AnalyticL.feGoal 11` закрывается `isPrimitive_chi_p11` (содержимое feGoal —
ровно `fe_chi_p11`). -/
example : AnalyticL.feGoal 11 := by
  intro _hprim s
  exact fe_chi_p11 s

/-- E-B(в) для p = 23 по существу (аналогично p = 11). -/
example : AnalyticL.feGoal 23 := by
  intro _hprim s
  exact fe_chi_p23 s

end AnalyticSpecial

-- =====================================================================
-- §14. Численные residue-витрины: подстановка h(K11) = 1 (WitnessMore.K11)
--      и h(K23) = 3 (A2) в безусловные residue-формулы §4/§10.
--
-- Мост K11-объектов: `AnalyticGround.K11` (§1–§6) и `WitnessMore.K11.K11`
-- (witness_more.lean, namespace `WitnessMore`, НЕ `W11`) — ОБА суть
-- `abbrev K11 : Type := AdjoinRoot f11` с одним и тем же
-- `abbrev f11 : ℚ[X] := X ^ 2 - X + 3`, т.е. definitionally equal
-- (проверено `rfl`), поэтому `NumberField.classNumber` (тип-индексированная
-- def, инстансы Field/NumberField — Prop-зависимые и proof-irrelevant)
-- переносится БЕЗ изоморфизма: `classNumber_K11_eq_one` получается
-- прямым `exact` из `WitnessMore.K11.witness11_classNumber_one`.
-- =====================================================================
namespace AnalyticSpecial

/-- **h(K11) = 1**: bridge AnalyticGround.K11 = WitnessMore.K11.K11 (rfl),
witness — `WitnessMore.K11.witness11_classNumber_one` (witness_more.lean,
Galois-Минковский ⟹ PID). -/
theorem classNumber_K11_eq_one : NumberField.classNumber K11 = 1 := by
  exact (WitnessMore.K11.witness11_classNumber_one)

/-- **Численная residue-витрина K11**: residue ζ_K11 = π/√11 — подстановка
h(K11) = 1 в безусловную `dedekindZeta_residue_K11` = π·h(K11)/√11 (§4). -/
theorem dedekindZeta_residue_K11_one :
    NumberField.dedekindZeta_residue K11 = Real.pi / Real.sqrt 11 := by
  rw [dedekindZeta_residue_K11]
  rw [classNumber_K11_eq_one]
  norm_num

/-- Итоговая residue-витрина K11 (имя из ROADMAP/задачи; то же, что
`dedekindZeta_residue_K11_one`): residue ζ_K11 = π/√11 БЕЗУСЛОВНО. -/
theorem residue_value_K11 :
    NumberField.dedekindZeta_residue K11 = Real.pi / Real.sqrt 11 :=
  dedekindZeta_residue_K11_one

/-- Итоговая residue-витрина K23 (имя из ROADMAP/задачи; содержание уже
доказано как `dedekindZeta_residue_K23_three` в §10 с h(K23) = 3 из A2):
residue ζ_K23 = 3π/√23 БЕЗУСЛОВНО. -/
theorem residue_value_K23 :
    NumberField.dedekindZeta_residue (WitnessP23.K23) = 3 * Real.pi / Real.sqrt 23 :=
  dedekindZeta_residue_K23_three

/-- **Численное специальное значение K11**: L(1,χ₁₁) = π/√11 при гипотезе
факторизации ζ_K11 = ζ·L(χ₁₁) на Re s > 1 (`hfac`, W-D3) — подстановка
h(K11) = 1 в `specialValue_K11_of_factorization` (§5), образец —
`specialValue_K23_three_of_factorization` (§11). -/
theorem specialValue_K11_one_of_factorization
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K11 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 11) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
      ((Real.pi / Real.sqrt (11 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 11) 1 =
        (((Real.pi * (NumberField.classNumber K11 : ℝ)) / Real.sqrt (11 : ℝ)) : ℂ) :=
      specialValue_K11_of_factorization hfac
    _ = ((Real.pi / Real.sqrt (11 : ℝ)) : ℂ) := by
      have hc : (NumberField.classNumber K11 : ℝ) = (1 : ℝ) := by
        rw [classNumber_K11_eq_one]
        norm_num
      simp [hc]

end AnalyticSpecial
