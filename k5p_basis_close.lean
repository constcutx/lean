import k5p_kd
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# k5p_basis_close.lean — ЗАКРЫТИЕ ℤ-БАЗИСА (1, ω), ДИСКРИМИНАНТА И |𝓞/q𝓞| ДЛЯ K5p
(namespace `K5pBasisClose`; импорты: k5p_kd (→ k5p_qr → k5p_ground → quad_generic);
 mathlib @5aedf732)

Четвёртый-пятый файл K5p-конвейера: закрывает §6′ файла `k5p_kd` (его `next_file_goals`):
  * `K5pKD.basis_close_goal_obasis` (= `ground_goal_obasis`) — (1, ω) ℤ-базис 𝓞(K5p);
  * `K5pKD.basis_close_goal_discr`  (= `ground_goal_discr`)  — discr K5p = −5p.
Образец: `param_basis_close.lean` (те же доказательства для K_p = ℚ(ω_p)); отличие —
составной бесквадратный параметр c5 = (5p+1)/4 (композит 5p), но кирпичи спуска
(`K5pGround.integral_basis_coord`) и ℚ-базис (`QuadGeneric`) уже заземлены в k5p_ground.

ЗАКРЫВАЕТСЯ (0 sorry/axiom/admit/unsafe):
  §1. ℤ-БАЗИС (1, ω) кольца 𝓞(K5p): семейство `bvec` = (Oe0, ω_int);
      * ℤ-линейная независимость: спуск в K5p + ℚ-базис `AdjoinRoot.powerBasis`
        (переиндексированный на Fin 2) — `linIndep_Q_one_omega`, `z_coord_eq_zero`,
        `linIndep_bvec`;
      * порождение: покоординатный спуск `K5pGround.integral_basis_coord` —
        `span_bvec_top`; итоговый `obasis : Module.Basis (Fin 2) ℤ (𝓞 (K5P p))`
        с `coe_obasis_zero : (obasis 0 : K5P p) = 1`, `coe_obasis_one : … = ω`;
      * `ground_obasis_closed` + `basis_close_goal_obasis_closed`.
  §2. ДИСКРИМИНАНТ: `discr_K5P : NumberField.discr (K5P p) = −5p` через
      `QuadGeneric.discr_field_of_obasis` (c = c5, cZ = c5, НОВЫЙ `obasis`);
      `basis_close_goal_discr_closed`.
  §3. `finrank ℤ (𝓞 K5p) = 2` (через новый `obasis`) и |𝓞/q𝓞| = q² для любого q:
      `absNorm (qIdeal q) = q ^ 2` (`absNorm_span_intCast`, аналог param_basis_close §2).
  §4. `next_file_goals` — заготовка целей `k5p_identity`: полная мультипликативность
      и периодичность χ_{−5p} = `K5pGround.chi5p`. Коэффициентные цели уровня
      zetaCoeff/aK (порт `ParamIdentity.local_power_goal`/`aK_mul_goal`/`identity_goal`)
      формулируются в самом `k5p_identity` после импорта `analytic_factor`.

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k5p_basis_close.lean
-/

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial K5pGround

namespace K5pBasisClose

-- =====================================================================
-- §1. ℤ-БАЗИС (1, ω) КОЛЬЦА ЦЕЛЫХ 𝓞(K5p)
-- =====================================================================

section obasis

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℤ-скаляр на 𝓞-элементе при вложении в K5p: n•x ↦ alg(n)·x -/
lemma coe_zsmul (n : ℤ) (x : 𝓞 (K5P p)) :
    (((n : ℤ) • x : 𝓞 (K5P p)) : K5P p) = algebraMap ℚ (K5P p) (n : ℚ) * (x : K5P p) := by
  have hx : IsIntegral ℤ (x : K5P p) := x.2
  change (((n : ℤ) • (x : 𝓞 (K5P p)) : 𝓞 (K5P p)) : K5P p) =
    algebraMap ℚ (K5P p) (n : ℚ) * (x : K5P p)
  rw [Algebra.smul_def]
  change ((algebraMap ℤ (𝓞 (K5P p)) n * x : 𝓞 (K5P p)) : K5P p) =
    algebraMap ℚ (K5P p) (n : ℚ) * (x : K5P p)
  rw [show (algebraMap ℤ (𝓞 (K5P p)) n * x : 𝓞 (K5P p)) =
      ⟨algebraMap ℤ (K5P p) n * (x : K5P p), by
        exact IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := K5P p) (x := n)) hx⟩ by
    rfl]
  change algebraMap ℤ (K5P p) n * (x : K5P p) =
    algebraMap ℚ (K5P p) (n : ℚ) * (x : K5P p)
  congr 1

/-- ℤ-скаляр на 1 при вложении -/
lemma coe_zsmul_one (n : ℤ) :
    (((n : ℤ) • Oe0 p : 𝓞 (K5P p)) : K5P p) =
      algebraMap ℚ (K5P p) (n : ℚ) := by
  rw [coe_zsmul, coe_Oe0, mul_one]

/-- ℤ-скаляр на ω при вложении -/
lemma coe_zsmul_omega (n : ℤ) :
    (((n : ℤ) • omegaK5_int p : 𝓞 (K5P p)) : K5P p) =
      algebraMap ℚ (K5P p) (n : ℚ) * omegaK5 p := by
  rw [coe_zsmul, coe_omegaK5_int]

/-- ℤ- и ℚ-действия на K5p согласованы -/
lemma zsmul_eq_rat (n : ℤ) (x : K5P p) : (n : ℤ) • x = (n : ℚ) • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- семейство векторов ℤ-базиса (1, ω) в 𝓞(K5p) -/
def bvec (i : Fin 2) : 𝓞 (K5P p) := ![Oe0 p, omegaK5_int p] i

@[simp] lemma bvec_zero : bvec 0 = Oe0 p := by simp [bvec]
@[simp] lemma bvec_one : bvec 1 = omegaK5_int p := by simp [bvec]

/-- ℚ-линейная независимость (1, ω) в K5p (PowerBasis AdjoinRoot fQ (c5 p)) -/
lemma linIndep_Q_one_omega :
    LinearIndependent ℚ (fun i : Fin 2 => ![((1 : K5P p)), omegaK5 p] i) := by
  let pb : PowerBasis ℚ (K5P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := QuadGeneric.fQ (c5 p : ℚ)) (QuadGeneric.fQ_ne_zero (c5 p : ℚ))
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (c5 p : ℚ))
      (QuadGeneric.fQ_ne_zero (c5 p : ℚ))).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact QuadGeneric.fQ_natDegree (c5 p : ℚ)
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K5P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K5P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK5 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (QuadGeneric.fQ (c5 p : ℚ)) = omegaK5 p
    rfl
  have hfun : (fun i : Fin 2 => ![((1 : K5P p)), omegaK5 p] i) =
      (fun i : Fin 2 => b i) := by
    funext i
    fin_cases i <;> simp [hb0, hb1]
  rw [hfun]
  exact b.linearIndependent

/-- ℚ-соотношение между 1 и ω тривиально -/
lemma q_coord_eq_zero {u v : ℚ} (h : u • (1 : K5P p) + v • omegaK5 p = 0) :
    u = 0 ∧ v = 0 := by
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : K5P p)), omegaK5 p] i) i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa using h
  have hLI : ∀ (s : Finset (Fin 2)) (g : Fin 2 → ℚ),
      (∑ i ∈ s, g i • (fun i : Fin 2 => ![((1 : K5P p)), omegaK5 p] i) i) = 0 →
        ∀ i ∈ s, g i = 0 :=
    (linearIndependent_iff'.1 linIndep_Q_one_omega)
  let g : Fin 2 → ℚ := fun i => ![u, v] i
  have hg0 : g 0 = 0 := hLI Finset.univ g hsum 0 (by simp)
  have hg1 : g 1 = 0 := hLI Finset.univ g hsum 1 (by simp)
  exact ⟨by simpa [g] using hg0, by simpa [g] using hg1⟩

/-- ℤ-соотношение между 1 и ω тривиально -/
lemma z_coord_eq_zero {a b : ℤ} (h : (a : ℤ) • (1 : K5P p) + (b : ℤ) • omegaK5 p = 0) :
    a = 0 ∧ b = 0 := by
  have hQ : (a : ℚ) • (1 : K5P p) + (b : ℚ) • omegaK5 p = 0 := by
    rw [← zsmul_eq_rat a (1 : K5P p), ← zsmul_eq_rat b (omegaK5 p)]
    exact h
  rcases q_coord_eq_zero hQ with ⟨ha, hb⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- ℤ-линейная независимость семейства (1,ω), смотрящего в K5p -/
lemma linIndep_Z_coe :
    LinearIndependent ℤ (fun i : Fin 2 => (bvec (p := p) i : K5P p)) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro f g hfg
  have hz : (∑ i : Fin 2, (f - g) i • (bvec (p := p) i : K5P p)) = 0 := by
    have hL : Fintype.linearCombination ℤ (fun i : Fin 2 => (bvec (p := p) i : K5P p)) (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    rw [Fintype.linearCombination_apply] at hL
    exact hL
  rw [Fin.sum_univ_two] at hz
  have hz' : ((f - g) 0 : ℤ) • (1 : K5P p) + ((f - g) 1 : ℤ) • omegaK5 p = 0 := by
    simpa [bvec] using hz
  rcases z_coord_eq_zero hz' with ⟨h0, h1⟩
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h0)
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h1)

/-- (Oe0, omegaK5_int) ℤ-линейно независимы в 𝓞(K5p) -/
lemma linIndep_bvec : LinearIndependent ℤ (bvec (p := p)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzK : ((g 0 : ℤ) • (1 : K5P p) + (g 1 : ℤ) • omegaK5 p) = 0 := by
    have hco := congrArg (fun t : 𝓞 (K5P p) => (t : K5P p)) hg
    simpa [bvec, coe_Oe0, coe_omegaK5_int] using hco
  rcases z_coord_eq_zero hzK with ⟨h0, h1⟩
  fin_cases i <;> assumption

/-- 𝓞(K5p) порождается (Oe0, omegaK5_int) как ℤ-модуль -/
lemma span_bvec_top : ⊤ ≤ Submodule.span ℤ (Set.range (bvec (p := p))) := by
  intro x hx
  rcases K5pGround.integral_basis_coord (p := p) x with ⟨a, b, hz⟩
  have hspan0 : (a : ℤ) • Oe0 p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (a : ℤ) (Submodule.subset_span ⟨0, by simp [bvec]⟩)
  have hspan1 : (b : ℤ) • omegaK5_int p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (b : ℤ) (Submodule.subset_span ⟨1, by simp [bvec]⟩)
  have hsum : (a : ℤ) • Oe0 p + (b : ℤ) • omegaK5_int p ∈
      Submodule.span ℤ (Set.range (bvec (p := p))) :=
    Submodule.add_mem _ hspan0 hspan1
  have hxeq : x = (a : ℤ) • Oe0 p + (b : ℤ) • omegaK5_int p := by
    apply Subtype.ext
    calc
      (x : K5P p) = algebraMap ℚ (K5P p) (a : ℚ) + algebraMap ℚ (K5P p) (b : ℚ) * omegaK5 p := hz
      _ = (((a : ℤ) • Oe0 p : 𝓞 (K5P p)) : K5P p) +
          (((b : ℤ) • omegaK5_int p : 𝓞 (K5P p)) : K5P p) := by
        rw [coe_zsmul_one, coe_zsmul_omega]
      _ = (((a : ℤ) • Oe0 p + (b : ℤ) • omegaK5_int p : 𝓞 (K5P p)) : K5P p) := by
        simp
  exact hxeq ▸ hsum

/-- (1, ω) — ℤ-базис 𝓞(K5p): b 0 = 1, b 1 = ω (коэффициенты-проекции в K5p).
ЗАКРЫВАЕТ `K5pKD.basis_close_goal_obasis` / `K5pGround.ground_goal_obasis`. -/
noncomputable def obasis : Module.Basis (Fin 2) ℤ (𝓞 (K5P p)) :=
  Module.Basis.mk linIndep_bvec span_bvec_top

@[simp] lemma coe_obasis_zero : ((obasis (p := p) 0 : 𝓞 (K5P p)) : K5P p) = 1 := by
  simp [obasis, Module.Basis.mk_apply, bvec]

@[simp] lemma coe_obasis_one : ((obasis (p := p) 1 : 𝓞 (K5P p)) : K5P p) = omegaK5 p := by
  simp [obasis, Module.Basis.mk_apply, bvec]

/-- ЗАКРЫТИЕ `K5pGround.ground_goal_obasis`: ∃ ℤ-базис (1, ω) -/
theorem ground_obasis_closed : ground_goal_obasis (p := p) := by
  unfold ground_goal_obasis
  refine ⟨obasis (p := p), ?_, ?_⟩
  · simpa using (coe_obasis_zero (p := p))
  · simpa using (coe_obasis_one (p := p))

/-- ЗАКРЫТИЕ `K5pKD.basis_close_goal_obasis` (цель §6′ файла k5p_kd) -/
theorem basis_close_goal_obasis_closed : K5pKD.basis_close_goal_obasis (p := p) := by
  unfold K5pKD.basis_close_goal_obasis K5pGround.ground_goal_obasis
  refine ⟨obasis (p := p), ?_, ?_⟩
  · simpa using (coe_obasis_zero (p := p))
  · simpa using (coe_obasis_one (p := p))

end obasis

-- =====================================================================
-- §2. ДИСКРИМИНАНТ: discr K5p = −5p (через QuadGeneric.discr_field_of_obasis)
-- =====================================================================

section discr

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- discr K5p = −5p: `QuadGeneric.discr_field_of_obasis` на НОВОМ ℤ-базисе `obasis`
(c = c5, cZ = c5; неразветвлённая арифметика 1 − 4·c5 = −5p из k5p_ground). -/
theorem discr_K5P : NumberField.discr (K5P p) = -(((5 * p : ℕ)) : ℤ) := by
  have h := QuadGeneric.discr_field_of_obasis (c := (c5 p : ℚ)) (cZ := (c5 p : ℤ))
    (by push_cast; rfl) (obasis (p := p)) (coe_obasis_zero (p := p))
    (coe_obasis_one (p := p))
  rw [show (1 : ℤ) - 4 * (c5 p : ℤ) = -(((5 * p : ℕ)) : ℤ) from
    neg_discr_int (Fact.out : p % 4 = 3)] at h
  exact h

/-- ЗАКРЫТИЕ `K5pKD.basis_close_goal_discr` (цель §6′ файла k5p_kd) -/
theorem basis_close_goal_discr_closed : K5pKD.basis_close_goal_discr (p := p) := by
  unfold K5pKD.basis_close_goal_discr K5pGround.ground_goal_discr
  exact discr_K5P

end discr

-- =====================================================================
-- §3. finrank = 2 И |𝓞/q𝓞| = q² (через ℤ-базис: absNorm (q) = q^{finrank})
-- =====================================================================

section cardinality

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- СЛЕДСТВИЕ БАЗИСА: finrank ℤ (𝓞(K5p)) = 2 -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 (K5P p)) = 2 := by
  rw [Module.finrank_eq_card_basis (obasis (p := p))]
  simp

/-- главный идеал (q) в 𝓞(K5p) (intCast-форма, как в def-целях k5p_kd) -/
def qIdeal (q : ℕ) : Ideal (𝓞 (K5P p)) :=
  Ideal.span ({((q : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))

/-- ((q : ℤ) : 𝓞) = (q : 𝓞) -/
lemma intCastElem_eq (q : ℕ) : ((q : ℤ) : 𝓞 (K5P p)) = (q : 𝓞 (K5P p)) := by simp

/-- qIdeal q = span {(q : ℕ)-каст} -/
lemma qIdeal_eq_natCast_span (q : ℕ) :
    qIdeal q = Ideal.span ({(q : 𝓞 (K5P p))} : Set (𝓞 (K5P p))) := by
  unfold qIdeal
  apply congrArg Ideal.span
  ext x
  constructor <;> intro hx <;> simpa [intCastElem_eq q] using hx

/-- |𝓞/q𝓞| = q² для ЛЮБОГО q: absNorm = кардинальность фактор-кольца
(`Ideal.absNorm_apply`: absNorm I = Submodule.cardQuot I = Nat.card (S ⧸ I));
через `Ideal.absNorm_span_natCast` = q^{finrank} и finrank = 2. -/
theorem absNorm_span_intCast (q : ℕ) :
    Ideal.absNorm (qIdeal (p := p) q) = q ^ 2 := by
  rw [qIdeal_eq_natCast_span (p := p) q]
  rw [Ideal.absNorm_span_natCast]
  rw [finrank_ringOfIntegers (p := p)]

end cardinality

-- =====================================================================
-- §4. ЗАГОТОВКА ЦЕЛЕЙ СЛЕДУЮЩЕГО ФАЙЛА (k5p_identity): χ_{−5p} = chi5p
-- =====================================================================

section next_file_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k5p_identity №1: χ_{−5p} ПОЛНОСТЬЮ мультипликативен:
χ_{−5p}(a·b) = χ_{−5p}(a)·χ_{−5p}(b) для ЛЮБЫХ a, b ∈ ℤ (χ_{−5p} = (a/5)·(a/p) —
гомоморфизм моноидов; вход `divisorSumChi_mul` в порте `ParamIdentity`). -/
def identity_chi_mul_goal : Prop :=
  ∀ a b : ℤ, chi5p p (a * b) = chi5p p a * chi5p p b

/-- ЦЕЛЬ k5p_identity №2: χ_{−5p} периодичен по модулю 5p:
χ_{−5p}(a + 5p) = χ_{−5p}(a) (следствие периодов Лежандра (·/5) и (·/p)). -/
def identity_chi_period_goal : Prop :=
  ∀ a : ℤ, chi5p p (a + ((5 * p : ℕ) : ℤ)) = chi5p p a

/-- ПАКЕТ ЦЕЛЕЙ k5p_identity (заготовка; коэффициентные цели G4/G5 уровня
zetaCoeff/aK — `local_power_goal → aK_mul_goal → identity_goal` порта `ParamIdentity` —
формулируются в самом k5p_identity после импорта `analytic_factor`). -/
def next_file_goals : Prop :=
  identity_chi_mul_goal (p := p) ∧ identity_chi_period_goal (p := p)

end next_file_goals

-- =====================================================================
-- §5. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 3, 7, 19)
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина p = 3: c5 = 4, 1 − 4·c5 = −15. -/
example : c5 3 = 4 := by norm_num [c5]
example : (1 : ℤ) - 4 * (c5 3 : ℤ) = -15 := by
  rw [neg_discr_int (p := 3) (by norm_num)]
  norm_num

/-- Витрина p = 7: c5 = 9, 1 − 4·c5 = −35. -/
example : c5 7 = 9 := by norm_num [c5]
example : (1 : ℤ) - 4 * (c5 7 : ℤ) = -35 := by
  rw [neg_discr_int (p := 7) (by norm_num)]
  norm_num

/-- Витрина p = 19: c5 = 24, 1 − 4·c5 = −95. -/
example : c5 19 = 24 := by norm_num [c5]
example : (1 : ℤ) - 4 * (c5 19 : ℤ) = -95 := by
  rw [neg_discr_int (p := 19) (by norm_num)]
  norm_num

/-- Витрина obasis p = 7: b 0 = 1. -/
example : ((obasis (p := 7) 0 : 𝓞 (K5P 7)) : K5P 7) = 1 := coe_obasis_zero (p := 7)

/-- Витрина obasis p = 7: b 1 = ω. -/
example : ((obasis (p := 7) 1 : 𝓞 (K5P 7)) : K5P 7) = omegaK5 7 := coe_obasis_one (p := 7)

/-- Витрина finrank: ℤ-ранг 𝓞(K5p) равен 2 (p = 3, 7, 19). -/
example : Module.finrank ℤ (𝓞 (K5P 3)) = 2 := finrank_ringOfIntegers (p := 3)
example : Module.finrank ℤ (𝓞 (K5P 7)) = 2 := finrank_ringOfIntegers (p := 7)
example : Module.finrank ℤ (𝓞 (K5P 19)) = 2 := finrank_ringOfIntegers (p := 19)

/-- Витрина discr: discr K5p = −5p численно (p = 3, 7, 19). -/
example : NumberField.discr (K5P 3) = -15 := by
  rw [discr_K5P (p := 3)]
  norm_num
example : NumberField.discr (K5P 7) = -35 := by
  rw [discr_K5P (p := 7)]
  norm_num
example : NumberField.discr (K5P 19) = -95 := by
  rw [discr_K5P (p := 19)]
  norm_num

/-- Витрина |𝓞/q𝓞| = q²: p = 7, q = 3 и q = 10 («любое q»). -/
example : Ideal.absNorm (qIdeal (p := 7) 3) = 9 := by
  rw [absNorm_span_intCast (p := 7) 3]
  norm_num
example : Ideal.absNorm (qIdeal (p := 7) 10) = 100 := by
  rw [absNorm_span_intCast (p := 7) 10]
  norm_num

/-- Витрина заземления: цели обазия и дискриминанта (§6′ k5p_kd) закрыты при p = 7. -/
example : K5pKD.basis_close_goal_obasis (p := 7) := basis_close_goal_obasis_closed (p := 7)
example : K5pKD.basis_close_goal_discr (p := 7) := basis_close_goal_discr_closed (p := 7)

/-- Витрина: ВЕСЬ пакет `K5pKD.next_file_goals` (§6′ k5p_kd) закрыт при p = 7. -/
example : K5pKD.next_file_goals (p := 7) :=
  ⟨basis_close_goal_obasis_closed (p := 7), basis_close_goal_discr_closed (p := 7)⟩

/-- Витрина χ_{−5p} (p = 7): мультипликативность численно: χ(15) = χ(3)·χ(5). -/
example : chi5p 7 ((3 : ℤ) * 5) = chi5p 7 3 * chi5p 7 5 := by norm_num [chi5p]

/-- Витрина χ_{−5p} (p = 7): периодичность mod 35 численно: χ(38) = χ(3). -/
example : chi5p 7 ((3 : ℤ) + ((5 * 7 : ℕ) : ℤ)) = chi5p 7 3 := by norm_num [chi5p]

/-- Витрина целей следующего файла: next_file_goals(7) разворачивается в конъюнкцию. -/
example : next_file_goals (p := 7) ↔
    (identity_chi_mul_goal (p := 7) ∧ identity_chi_period_goal (p := 7)) :=
  Iff.rfl

end Showcases

end K5pBasisClose
