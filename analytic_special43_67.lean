import analytic_special
import witness_more
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! Сборка (проект ath/lean; нужны olean'ы analytic_special, witness_more):
```
LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . analytic_special43_67.lean
```
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# analytic_special43_67.lean — residue-витрины K43 и K67 (E-C-расширение)

Для p = 43 и p = 67 (оба p ≡ 3 mod 4, classNumber K_p = 1 из witness_more.lean:
`WitnessMore.K43.witness43_classNumber_one` / `WitnessMore.K67.witness67_classNumber_one`,
полный NumberField-каркас: K_p = AdjoinRoot (X²−X+c), c = (1+p)/4, c = 11 / 17,
интегральный ℤ-базис (1, ω), discr = −p, r1 = 0, r2 = 1, 𝓞 K_p — PID) собраны
residue-витрины по механике K19 (`analytic_ed7_11_19.lean`, §3):

* K43 (§1): КАЖДАЯ единица 𝓞 K43 равна ±1 (`unit_eq_one_or_neg_one_K43`: норма
  N(a+b·ω) = a²+ab+11b², |N| = 1, 4·(a²+ab+11b²) = (2a+b)² + 43b²);
  `torsionOrder_K43 = 2`, `regulator_K43 = 1` (ранг 0), classNumber = 1
  (witness_more) ⟹ residue ζ_K43 = π·h(K43)/√43 БЕЗУСЛОВНО
  (`dedekindZeta_residue_K43` — подстановка в `NumberField.dedekindZeta_residue_def`,
  класс-числовая формула mathlib) и численно = π/√43 (`residue_value_K43`).
* K67 (§2): то же для c = 17, 67b²: `dedekindZeta_residue_K67` (π·h(K67)/√67),
  `residue_value_K67` = π/√67.
* Специальные значения (§3): при гипотезе факторизации ζ_K_p = ζ·L(χ_p) на
  Re s > 1 (параметр `hfac`, как в K19-образце) L(1, χ₄₃) = π·h(K43)/√43
  (`specialValue_of_factorization_K43`) и = π/√43 (`specialValue_one_of_factorization_K43`);
  аналоги K67.

Численно: π/√43 ≈ 0.4788, π/√67 ≈ 0.3837 (сверено с L(1,χ₄₃) ≈ π/√43, python).

Правило имён: только ПОЛНЫЕ имена (без open чужих namespace).
0 sorry/axiom/admit/unsafe; rc = 0.
-/

noncomputable section

open Complex
open scoped Real NumberField Topology
open Filter

namespace AnalyticSpecial4367

-- =====================================================================
-- §1. p = 43: K43 = ℚ(√−43) = WitnessMore.K43.K43 = AdjoinRoot (X²−X+11).
--      Единицы 𝓞 K43, torsionOrder = 2, регулятор = 1, residue БЕЗУСЛОВНО.
-- =====================================================================

/-- K43 = ℚ(√−43) = WitnessMore.K43.K43 = AdjoinRoot (X²−X+11) (witness_more). -/
abbrev K43 : Type := WitnessMore.K43.K43

/-- ω43 = (1+√−43)/2: корень X²−X+11 в K43 (witness_more). -/
abbrev omega43 : K43 := WitnessMore.K43.omega43

/-- ω² = ω − 11, где 11 как рациональная константа. -/
lemma k43_omega_sq_map : omega43 ^ 2 = omega43 - algebraMap ℚ K43 (11 : ℚ) := by
  rw [WitnessMore.K43.omega43_sq]
  rw [show (11 : K43) = algebraMap ℚ K43 (11 : ℚ) by norm_num]

/-- (u + v·ω)·ω = −11v + (u+v)·ω (координатное умножение на ω). -/
lemma k43_mul_omega_eq (u v : ℚ) :
    (algebraMap ℚ K43 u + algebraMap ℚ K43 v * omega43) * omega43 =
      algebraMap ℚ K43 (-(11 * v)) + algebraMap ℚ K43 (u + v) * omega43 := by
  calc
    (algebraMap ℚ K43 u + algebraMap ℚ K43 v * omega43) * omega43
        = algebraMap ℚ K43 u * omega43 + algebraMap ℚ K43 v * (omega43 ^ 2) := by ring
    _ = algebraMap ℚ K43 u * omega43 + algebraMap ℚ K43 v *
        (omega43 - algebraMap ℚ K43 (11 : ℚ)) := by
        rw [k43_omega_sq_map]
    _ = algebraMap ℚ K43 (-(11 * v)) + algebraMap ℚ K43 (u + v) * omega43 := by
        rw [mul_sub, ← map_mul, mul_comm v (11 : ℚ), map_neg, map_add, map_mul]
        ring

/-- координаты элемента z = u·1 + v·ω в ℚ-базисе (1, ω) (`WitnessMore.K43.bQ`). -/
lemma k43_repr_coord {z : K43} {u v : ℚ}
    (hz : z = u • (1 : K43) + v • omega43) :
    WitnessMore.K43.bQ.repr z 0 = u ∧ WitnessMore.K43.bQ.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : WitnessMore.K43.bQ.repr z = c := by
    calc
      WitnessMore.K43.bQ.repr z = WitnessMore.K43.bQ.repr (u • (1 : K43) + v • omega43) := by
        rw [hz]
      _ = u • WitnessMore.K43.bQ.repr (1 : K43) + v • WitnessMore.K43.bQ.repr omega43 := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show WitnessMore.K43.bQ.repr (1 : K43) = Finsupp.single 0 (1 : ℚ) by
          rw [← WitnessMore.K43.bQ_apply_zero]
          exact WitnessMore.K43.bQ.repr_self 0]
        rw [show WitnessMore.K43.bQ.repr omega43 = Finsupp.single 1 (1 : ℚ) by
          rw [show omega43 = WitnessMore.K43.bQ 1 by exact (WitnessMore.K43.bQ_apply_one).symm]
          exact WitnessMore.K43.bQ.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- z·ω в ℚ-базисе (1, ω): координаты (−11v, u+v), если z = u + v·ω. -/
lemma k43_repr_mul_omega {z : K43} {u v : ℚ}
    (hz : z = u • (1 : K43) + v • omega43) :
    WitnessMore.K43.bQ.repr (z * omega43) 0 = -(11 * v) ∧
    WitnessMore.K43.bQ.repr (z * omega43) 1 = u + v := by
  rw [hz, WitnessMore.K43.smul_coord_alg u v]
  rw [k43_mul_omega_eq u v]
  rw [← WitnessMore.K43.smul_coord_alg (-(11 * v)) (u + v)]
  exact k43_repr_coord (u := -(11 * v)) (v := u + v) rfl

/-- Норма N(x) = a² + ab + 11b² для x = a + b·ω ∈ 𝓞 K43 (через матрицу
умножения в ℚ-базисе (1, ω): `Algebra.norm_eq_matrix_det`). -/
theorem norm_coord_K43 {x : (𝓞 K43)ˣ} {a b : ℤ}
    (hab : (x : K43) = algebraMap ℚ K43 (a : ℚ) + algebraMap ℚ K43 (b : ℚ) * omega43) :
    Algebra.norm ℚ (x : K43) = (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 11 * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det WitnessMore.K43.bQ]
  have hM : Algebra.leftMulMatrix WitnessMore.K43.bQ (x : K43) =
      !![(a : ℚ), -(11 * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    have hsmul : (x : K43) = (a : ℚ) • (1 : K43) + (b : ℚ) • omega43 := by
      rw [← WitnessMore.K43.smul_coord_alg (a : ℚ) (b : ℚ)] at hab
      simpa using hab
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K43.bQ_apply_zero, mul_one,
        (k43_repr_coord hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K43.bQ_apply_one,
        (k43_repr_mul_omega hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K43.bQ_apply_zero, mul_one,
        (k43_repr_coord hsmul).2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K43.bQ_apply_one,
        (k43_repr_mul_omega hsmul).2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица кольца целых K43 равна ±1.
Доказательство: x = a + b·ω (a,b ∈ ℤ — ℤ-базис 𝓞 K43: `WitnessMore.K43.integral_basis43`),
|N(x)| = 1 (`NumberField.Units.norm`), N(x) = a²+ab+11b² ≥ 0, откуда a²+ab+11b² = 1;
4·(a²+ab+11b²) = (2a+b)² + 43b² = 4 ⟹ b = 0, a = ±1 (порт K19: ed19_unit_eq_one_or_neg_one). -/
theorem unit_eq_one_or_neg_one_K43 (x : (𝓞 K43)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases WitnessMore.K43.integral_basis43 (x : 𝓞 K43) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : K43) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 11 * (b : ℚ) ^ 2 :=
    norm_coord_K43 (x := x) (a := a) (b := b) hab
  have hnorm1 : |Algebra.norm ℚ (x : K43)| = 1 := by
    simpa using (NumberField.Units.norm (K := K43) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 11 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 11 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 11 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 43 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 43 * (b : ℚ) ^ 2 = 4 := by
      have h4' : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 11 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 43 * (b : ℚ) ^ 2 := by ring
      rw [hquad] at h4'
      norm_num at h4'
      exact h4'.symm
    have hle : 43 * (b : ℚ) ^ 2 ≤ 4 := by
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
    have hxK : (x : K43) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K43) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- элементы torsion-подгруппы K43: только ±1 (следствие классификации единиц). -/
lemma torsion_eq_one_or_neg_one_K43 (x : NumberField.Units.torsion K43) :
    (x : (𝓞 K43)ˣ) = 1 ∨ (x : (𝓞 K43)ˣ) = -1 :=
  unit_eq_one_or_neg_one_K43 x.1

/-- torsionOrder K43 = 2: torsion-подгруппа = {±1} (порт K19/K11). -/
theorem torsionOrder_K43 : NumberField.Units.torsionOrder K43 = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K43) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one_K43 x

/-- у K43 ровно одно бесконечное место: card (InfinitePlace K43) = r1 + r2 = 1. -/
lemma card_infinitePlace_K43 : Fintype.card (NumberField.InfinitePlace K43) = 1 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [WitnessMore.K43.nrRealPlaces_zero43, WitnessMore.K43.nrComplexPlaces_one43]

/-- ранг группы единиц K43 равен 0 (все единицы — корни из 1). -/
lemma rank_K43 : NumberField.Units.rank K43 = 0 := by
  change Fintype.card (NumberField.InfinitePlace K43) - 1 = 0
  rw [card_infinitePlace_K43]

/-- регулятор K43 = 1: матрица регулятора индексирована пустым типом,
детерминант пустой матрицы = 1 (порт K19/K11). -/
theorem regulator_K43 : NumberField.Units.regulator K43 = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace K43) = 1 := card_infinitePlace_K43
  let e0 : NumberField.InfinitePlace K43 ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace K43 := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace K43, w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace K43 // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  haveI : IsEmpty (Fin (NumberField.Units.rank K43)) := by
    rw [rank_K43]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace K43 // w ≠ w'} ≃ Fin (NumberField.Units.rank K43) :=
    Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K43) w' e]
  simp

/-- h(K43) = 1 (witness_more: `WitnessMore.K43.witness43_classNumber_one`, 𝓞 K43 — PID). -/
theorem classNumber_K43_eq_one : NumberField.classNumber K43 = 1 :=
  WitnessMore.K43.witness43_classNumber_one

/-- residue ζ_K43 = π·h(K43)/√43 при условии torsionOrder = 2, regulator = 1,
r1 = 0, r2 = 1, discr = −43 — подстановка в `dedekindZeta_residue_def`. -/
theorem dedekindZeta_residue_K43_of_torsion_reg
    (htor : NumberField.Units.torsionOrder K43 = 2)
    (hreg : NumberField.Units.regulator K43 = 1) :
    NumberField.dedekindZeta_residue K43 =
      (Real.pi * (NumberField.classNumber K43 : ℝ)) / Real.sqrt 43 := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [WitnessMore.K43.nrRealPlaces_zero43, WitnessMore.K43.nrComplexPlaces_one43, hreg, htor,
    WitnessMore.K43.discr_K43]
  norm_num
  field_simp [show (Real.sqrt (43 : ℝ)) ≠ 0 from (Real.sqrt_pos_of_pos (by norm_num)).ne']

/-- **residue ζ_K43 = π·h(K43)/√43 — БЕЗУСЛОВНО** (E-C(1)/W-E1 для K43;
torsionOrder и regulator доказаны выше, classNumber-формула mathlib). -/
theorem dedekindZeta_residue_K43 :
    NumberField.dedekindZeta_residue K43 =
      (Real.pi * (NumberField.classNumber K43 : ℝ)) / Real.sqrt 43 :=
  dedekindZeta_residue_K43_of_torsion_reg torsionOrder_K43 regulator_K43

/-- **residue-витрина K43**: residue ζ_K43 = π/√43 — подстановка h(K43) = 1
в безусловную `dedekindZeta_residue_K43`. -/
theorem residue_value_K43 :
    NumberField.dedekindZeta_residue K43 = Real.pi / Real.sqrt 43 := by
  rw [dedekindZeta_residue_K43]
  rw [classNumber_K43_eq_one]
  norm_num

-- =====================================================================
-- §2. p = 67: K67 = ℚ(√−67) = WitnessMore.K67.K67 = AdjoinRoot (X²−X+17).
--      (порт §1: c = 17, 4·(a²+ab+17b²) = (2a+b)² + 67b²)
-- =====================================================================

/-- K67 = ℚ(√−67) = WitnessMore.K67.K67 = AdjoinRoot (X²−X+17) (witness_more). -/
abbrev K67 : Type := WitnessMore.K67.K67

/-- ω67 = (1+√−67)/2: корень X²−X+17 в K67 (witness_more). -/
abbrev omega67 : K67 := WitnessMore.K67.omega67

/-- ω² = ω − 17, где 17 как рациональная константа. -/
lemma k67_omega_sq_map : omega67 ^ 2 = omega67 - algebraMap ℚ K67 (17 : ℚ) := by
  rw [WitnessMore.K67.omega67_sq]
  rw [show (17 : K67) = algebraMap ℚ K67 (17 : ℚ) by norm_num]

/-- (u + v·ω)·ω = −17v + (u+v)·ω (координатное умножение на ω). -/
lemma k67_mul_omega_eq (u v : ℚ) :
    (algebraMap ℚ K67 u + algebraMap ℚ K67 v * omega67) * omega67 =
      algebraMap ℚ K67 (-(17 * v)) + algebraMap ℚ K67 (u + v) * omega67 := by
  calc
    (algebraMap ℚ K67 u + algebraMap ℚ K67 v * omega67) * omega67
        = algebraMap ℚ K67 u * omega67 + algebraMap ℚ K67 v * (omega67 ^ 2) := by ring
    _ = algebraMap ℚ K67 u * omega67 + algebraMap ℚ K67 v *
        (omega67 - algebraMap ℚ K67 (17 : ℚ)) := by
        rw [k67_omega_sq_map]
    _ = algebraMap ℚ K67 (-(17 * v)) + algebraMap ℚ K67 (u + v) * omega67 := by
        rw [mul_sub, ← map_mul, mul_comm v (17 : ℚ), map_neg, map_add, map_mul]
        ring

/-- координаты элемента z = u·1 + v·ω в ℚ-базисе (1, ω) (`WitnessMore.K67.bQ`). -/
lemma k67_repr_coord {z : K67} {u v : ℚ}
    (hz : z = u • (1 : K67) + v • omega67) :
    WitnessMore.K67.bQ.repr z 0 = u ∧ WitnessMore.K67.bQ.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : WitnessMore.K67.bQ.repr z = c := by
    calc
      WitnessMore.K67.bQ.repr z = WitnessMore.K67.bQ.repr (u • (1 : K67) + v • omega67) := by
        rw [hz]
      _ = u • WitnessMore.K67.bQ.repr (1 : K67) + v • WitnessMore.K67.bQ.repr omega67 := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show WitnessMore.K67.bQ.repr (1 : K67) = Finsupp.single 0 (1 : ℚ) by
          rw [← WitnessMore.K67.bQ_apply_zero]
          exact WitnessMore.K67.bQ.repr_self 0]
        rw [show WitnessMore.K67.bQ.repr omega67 = Finsupp.single 1 (1 : ℚ) by
          rw [show omega67 = WitnessMore.K67.bQ 1 by exact (WitnessMore.K67.bQ_apply_one).symm]
          exact WitnessMore.K67.bQ.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- z·ω в ℚ-базисе (1, ω): координаты (−17v, u+v), если z = u + v·ω. -/
lemma k67_repr_mul_omega {z : K67} {u v : ℚ}
    (hz : z = u • (1 : K67) + v • omega67) :
    WitnessMore.K67.bQ.repr (z * omega67) 0 = -(17 * v) ∧
    WitnessMore.K67.bQ.repr (z * omega67) 1 = u + v := by
  rw [hz, WitnessMore.K67.smul_coord_alg u v]
  rw [k67_mul_omega_eq u v]
  rw [← WitnessMore.K67.smul_coord_alg (-(17 * v)) (u + v)]
  exact k67_repr_coord (u := -(17 * v)) (v := u + v) rfl

/-- Норма N(x) = a² + ab + 17b² для x = a + b·ω ∈ 𝓞 K67 (через матрицу
умножения в ℚ-базисе (1, ω): `Algebra.norm_eq_matrix_det`). -/
theorem norm_coord_K67 {x : (𝓞 K67)ˣ} {a b : ℤ}
    (hab : (x : K67) = algebraMap ℚ K67 (a : ℚ) + algebraMap ℚ K67 (b : ℚ) * omega67) :
    Algebra.norm ℚ (x : K67) = (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 17 * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det WitnessMore.K67.bQ]
  have hM : Algebra.leftMulMatrix WitnessMore.K67.bQ (x : K67) =
      !![(a : ℚ), -(17 * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    have hsmul : (x : K67) = (a : ℚ) • (1 : K67) + (b : ℚ) • omega67 := by
      rw [← WitnessMore.K67.smul_coord_alg (a : ℚ) (b : ℚ)] at hab
      simpa using hab
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K67.bQ_apply_zero, mul_one,
        (k67_repr_coord hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K67.bQ_apply_one,
        (k67_repr_mul_omega hsmul).1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K67.bQ_apply_zero, mul_one,
        (k67_repr_coord hsmul).2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, WitnessMore.K67.bQ_apply_one,
        (k67_repr_mul_omega hsmul).2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица кольца целых K67 равна ±1 (порт K43: форма a²+ab+17b²,
4·(...) = (2a+b)² + 67b² = 4 ⟹ b = 0, a = ±1). -/
theorem unit_eq_one_or_neg_one_K67 (x : (𝓞 K67)ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases WitnessMore.K67.integral_basis67 (x : 𝓞 K67) with ⟨a, b, hab⟩
  have hN : Algebra.norm ℚ (x : K67) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 17 * (b : ℚ) ^ 2 :=
    norm_coord_K67 (x := x) (a := a) (b := b) hab
  have hnorm1 : |Algebra.norm ℚ (x : K67)| = 1 := by
    simpa using (NumberField.Units.norm (K := K67) x)
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 17 * (b : ℚ) ^ 2 = 1 := by
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 17 * (b : ℚ) ^ 2 := by
      have h4 : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 17 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 67 * (b : ℚ) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 67 * (b : ℚ) ^ 2 = 4 := by
      have h4' : 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + 17 * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + 67 * (b : ℚ) ^ 2 := by ring
      rw [hquad] at h4'
      norm_num at h4'
      exact h4'.symm
    have hle : 67 * (b : ℚ) ^ 2 ≤ 4 := by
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
    have hxK : (x : K67) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K67) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- элементы torsion-подгруппы K67: только ±1 (следствие классификации единиц). -/
lemma torsion_eq_one_or_neg_one_K67 (x : NumberField.Units.torsion K67) :
    (x : (𝓞 K67)ˣ) = 1 ∨ (x : (𝓞 K67)ˣ) = -1 :=
  unit_eq_one_or_neg_one_K67 x.1

/-- torsionOrder K67 = 2: torsion-подгруппа = {±1} (порт K43). -/
theorem torsionOrder_K67 : NumberField.Units.torsionOrder K67 = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K67) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one_K67 x

/-- у K67 ровно одно бесконечное место: card (InfinitePlace K67) = r1 + r2 = 1. -/
lemma card_infinitePlace_K67 : Fintype.card (NumberField.InfinitePlace K67) = 1 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [WitnessMore.K67.nrRealPlaces_zero67, WitnessMore.K67.nrComplexPlaces_one67]

/-- ранг группы единиц K67 равен 0 (все единицы — корни из 1). -/
lemma rank_K67 : NumberField.Units.rank K67 = 0 := by
  change Fintype.card (NumberField.InfinitePlace K67) - 1 = 0
  rw [card_infinitePlace_K67]

/-- регулятор K67 = 1: матрица регулятора индексирована пустым типом,
детерминант пустой матрицы = 1 (порт K43). -/
theorem regulator_K67 : NumberField.Units.regulator K67 = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace K67) = 1 := card_infinitePlace_K67
  let e0 : NumberField.InfinitePlace K67 ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace K67 := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace K67, w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace K67 // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  haveI : IsEmpty (Fin (NumberField.Units.rank K67)) := by
    rw [rank_K67]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace K67 // w ≠ w'} ≃ Fin (NumberField.Units.rank K67) :=
    Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K67) w' e]
  simp

/-- h(K67) = 1 (witness_more: `WitnessMore.K67.witness67_classNumber_one`, 𝓞 K67 — PID). -/
theorem classNumber_K67_eq_one : NumberField.classNumber K67 = 1 :=
  WitnessMore.K67.witness67_classNumber_one

/-- residue ζ_K67 = π·h(K67)/√67 при условии torsionOrder = 2, regulator = 1,
r1 = 0, r2 = 1, discr = −67 — подстановка в `dedekindZeta_residue_def`. -/
theorem dedekindZeta_residue_K67_of_torsion_reg
    (htor : NumberField.Units.torsionOrder K67 = 2)
    (hreg : NumberField.Units.regulator K67 = 1) :
    NumberField.dedekindZeta_residue K67 =
      (Real.pi * (NumberField.classNumber K67 : ℝ)) / Real.sqrt 67 := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [WitnessMore.K67.nrRealPlaces_zero67, WitnessMore.K67.nrComplexPlaces_one67, hreg, htor,
    WitnessMore.K67.discr_K67]
  norm_num
  field_simp [show (Real.sqrt (67 : ℝ)) ≠ 0 from (Real.sqrt_pos_of_pos (by norm_num)).ne']

/-- **residue ζ_K67 = π·h(K67)/√67 — БЕЗУСЛОВНО** (E-C(1)/W-E1 для K67;
torsionOrder и regulator доказаны выше, classNumber-формула mathlib). -/
theorem dedekindZeta_residue_K67 :
    NumberField.dedekindZeta_residue K67 =
      (Real.pi * (NumberField.classNumber K67 : ℝ)) / Real.sqrt 67 :=
  dedekindZeta_residue_K67_of_torsion_reg torsionOrder_K67 regulator_K67

/-- **residue-витрина K67**: residue ζ_K67 = π/√67 — подстановка h(K67) = 1
в безусловную `dedekindZeta_residue_K67`. -/
theorem residue_value_K67 :
    NumberField.dedekindZeta_residue K67 = Real.pi / Real.sqrt 67 := by
  rw [dedekindZeta_residue_K67]
  rw [classNumber_K67_eq_one]
  norm_num

-- =====================================================================
-- §3. Специальные значения L(1, χ₄₃) и L(1, χ₆₇) при гипотезе
--      факторизации ζ_K_p = ζ·L(χ_p) на Re s > 1 (hfac; порт K19)
-- =====================================================================

/-- χ₄₃ нетривиален: χ₄₃(−1) = −1 ≠ 1 (нужно для дифференцируемости L в 1). -/
theorem chi_ne_one_K43 : AnalyticL.chi_p 43 ≠ 1 := by
  intro h
  have hneg := DFunLike.congr_fun h (-1 : ZMod 43)
  have hv : AnalyticL.chi_p 43 (-1 : ZMod 43) = -1 :=
    AnalyticL.chi_p_neg_one 43 (by norm_num : 43 % 4 = 3)
  have htriv : (1 : DirichletCharacter ℂ 43) (-1 : ZMod 43) = 1 := by
    change (1 : MulChar (ZMod 43) ℂ) (-1 : ZMod 43) = 1
    exact MulChar.one_apply (x := (-1 : ZMod 43))
      (isUnit_neg_one : IsUnit (-1 : ZMod 43))
  rw [hv, htriv] at hneg
  norm_num at hneg

/-- L(1, χ₄₃): специальное значение через residue ζ_K43. Если на Re s > 1 выполнена
факторизация ζ_K43(s) = ζ(s)·L(s,χ₄₃) (гипотеза `hfac`), то умножение пределов
в s → 1⁺ даёт L(1,χ₄₃) = residue ζ_K43 = π·h(K43)/√43 (порт K19). -/
theorem specialValue_of_factorization_K43
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K43 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 43) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 43) 1 =
      (((Real.pi * (NumberField.classNumber K43 : ℝ)) / Real.sqrt (43 : ℝ)) : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p 43 ≠ 1 := chi_ne_one_K43
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p 43)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p 43) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p 43)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 43) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p 43) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 43) 1)) := by
    exact hLnhds.comp AnalyticSpecial.tendsto_ofReal_nhdsGT_one
  have hz := AnalyticSpecial.tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 43) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 43) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta K43 (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 43) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hres : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta K43 (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K43 : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K43)
  have hres_eq : ((NumberField.dedekindZeta_residue K43 : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p 43) 1 :=
    tendsto_nhds_unique (hres.congr' heq) hmul
  rw [dedekindZeta_residue_K43] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

/-- **Численное специальное значение K43**: L(1,χ₄₃) = π/√43 при гипотезе
факторизации ζ_K43 = ζ·L(χ₄₃) (`hfac`) — подстановка h(K43) = 1. -/
theorem specialValue_one_of_factorization_K43
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K43 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 43) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 43) 1 =
      ((Real.pi / Real.sqrt (43 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 43) 1 =
        (((Real.pi * (NumberField.classNumber K43 : ℝ)) / Real.sqrt (43 : ℝ)) : ℂ) :=
      specialValue_of_factorization_K43 hfac
    _ = ((Real.pi / Real.sqrt (43 : ℝ)) : ℂ) := by
      have hc : (NumberField.classNumber K43 : ℝ) = (1 : ℝ) := by
        rw [classNumber_K43_eq_one]
        norm_num
      simp [hc]

/-- χ₆₇ нетривиален: χ₆₇(−1) = −1 ≠ 1 (нужно для дифференцируемости L в 1). -/
theorem chi_ne_one_K67 : AnalyticL.chi_p 67 ≠ 1 := by
  intro h
  have hneg := DFunLike.congr_fun h (-1 : ZMod 67)
  have hv : AnalyticL.chi_p 67 (-1 : ZMod 67) = -1 :=
    AnalyticL.chi_p_neg_one 67 (by norm_num : 67 % 4 = 3)
  have htriv : (1 : DirichletCharacter ℂ 67) (-1 : ZMod 67) = 1 := by
    change (1 : MulChar (ZMod 67) ℂ) (-1 : ZMod 67) = 1
    exact MulChar.one_apply (x := (-1 : ZMod 67))
      (isUnit_neg_one : IsUnit (-1 : ZMod 67))
  rw [hv, htriv] at hneg
  norm_num at hneg

/-- L(1, χ₆₇): специальное значение через residue ζ_K67 при гипотезе
факторизации ζ_K67 = ζ·L(χ₆₇) (`hfac`) — порт K43/K19. -/
theorem specialValue_of_factorization_K67
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K67 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 67) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 67) 1 =
      (((Real.pi * (NumberField.classNumber K67 : ℝ)) / Real.sqrt (67 : ℝ)) : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p 67 ≠ 1 := chi_ne_one_K67
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p 67)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p 67) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p 67)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 67) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p 67) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 67) 1)) := by
    exact hLnhds.comp AnalyticSpecial.tendsto_ofReal_nhdsGT_one
  have hz := AnalyticSpecial.tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 67) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 67) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta K67 (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 67) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hres : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta K67 (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K67 : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K67)
  have hres_eq : ((NumberField.dedekindZeta_residue K67 : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p 67) 1 :=
    tendsto_nhds_unique (hres.congr' heq) hmul
  rw [dedekindZeta_residue_K67] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

/-- **Численное специальное значение K67**: L(1,χ₆₇) = π/√67 при гипотезе
факторизации ζ_K67 = ζ·L(χ₆₇) (`hfac`) — подстановка h(K67) = 1. -/
theorem specialValue_one_of_factorization_K67
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K67 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 67) s) :
    DirichletCharacter.LFunction (AnalyticL.chi_p 67) 1 =
      ((Real.pi / Real.sqrt (67 : ℝ)) : ℂ) := by
  calc
    DirichletCharacter.LFunction (AnalyticL.chi_p 67) 1 =
        (((Real.pi * (NumberField.classNumber K67 : ℝ)) / Real.sqrt (67 : ℝ)) : ℂ) :=
      specialValue_of_factorization_K67 hfac
    _ = ((Real.pi / Real.sqrt (67 : ℝ)) : ℂ) := by
      have hc : (NumberField.classNumber K67 : ℝ) = (1 : ℝ) := by
        rw [classNumber_K67_eq_one]
        norm_num
      simp [hc]

end AnalyticSpecial4367
