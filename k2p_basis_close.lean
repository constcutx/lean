import k2p_qr
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# k2p_basis_close.lean — ЗАКРЫТИЕ ℤ-БАЗИСА (1, ω), ДИСКРИМИНАНТА И |𝓞/q𝓞| ДЛЯ K2p
(namespace `K2pBasisClose`; импорты: k2p_qr (→ k2p_ground → quad_generic);
 mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

Четвёртый файл K2p-конвейера (OCTAL_CONDUIT_PLAN.md §2.4): закрывает цели заземления
файла `k2p_ground` (аналог закрытия §6' `k5p_kd` файлом `k5p_basis_close`):
  * `K2pGround.ground_goal_obasis`        — (1, ω) ℤ-базис 𝓞(K2p);
  * `K2pGround.ground_goal_ringOfIntegers`— 𝓞(K2p) = ℤ[ω] (exponent(ω) = 1: вход KD);
  * `K2pGround.ground_goal_discr`         — discr K2p = −8p.
Образец: `k5p_basis_close.lean` (те же доказательства для K5p = ℚ(√−5p)); отличие —
шаблон T2 (ω² = −2p, БЕЗ члена −X; базис (1, ω) с tr(ω) = 0, «чистый» дискриминант
−8p из матрицы следов [[2,0],[0,−4p]]).

ВНИМАНИЕ (учёт грабли «QuadGeneric-версия дискриминанта»): `QuadGeneric.discr_field_of_obasis`
работает для T1-шаблона (ω² = ω − c, дискриминант 1 − 4c) и здесь НЕ применим напрямую.
Прямой расчёт для K2p УЖЕ заземлён в `k2p_ground.discr_of_basis` (матрица следов:
tr(1) = 2, tr(ω) = 0, tr(ω²) = −4p ⟹ discr = 2·(−4p) − 0² = −8p) и обёрнут в
`K2pGround.discr_field_of_obasis` (ℤ-базис ⟹ discr K2p = −8p); здесь он применяется
к НОВОМУ ℤ-базису `obasis`.

ЗАКРЫВАЕТСЯ (0 sorry/axiom/admit/unsafe):
  §1. ℤ-БАЗИС (1, ω) кольца 𝓞(K2p): семейство `bvec` = (Oe0, omegaK2_int);
      * ℤ-линейная независимость: спуск в K2p + ℚ-базис `AdjoinRoot.powerBasis`
        (переиндексированный на Fin 2) — `linIndep_Q_one_omega`, `z_coord_eq_zero`,
        `linIndep_bvec`;
      * порождение: покоординатный спуск `K2pGround.integral_basis_coord` —
        `span_bvec_top`; итоговый `obasis : Module.Basis (Fin 2) ℤ (𝓞 (K2P p))`
        с `coe_obasis_zero : (obasis 0 : K2P p) = 1`, `coe_obasis_one : … = ω`;
      * `ground_obasis_closed`.
  §1b. 𝓞(K2p) = ℤ[ω]: `adjoin_top_theta`, `exponent_omegaK2_one`,
      `exponent_theta_not_dvd` (вход KD-биекции для k2p_power),
      `ground_ringOfIntegers_closed`.
  §2. ДИСКРИМИНАНТ: `discr_K2P : NumberField.discr (K2P p) = −8p` через
      `K2pGround.discr_field_of_obasis` (ℚ-матрица следов (1, ω)); `ground_discr_closed`.
  §3. `finrank ℤ (𝓞 K2p) = 2` (через `obasis`) и |𝓞/q𝓞| = q² для любого q:
      `absNorm (qIdeal q) = q ^ 2` (`absNorm_span_intCast`).
  §4. `next_file_goals` — заготовка целей `k2p_identity`: полная мультипликативность
      и периодичность χ_{−8p} = `K2pGround.chi2p`.

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k2p_basis_close.lean
-/

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial K2pGround

namespace K2pBasisClose

-- =====================================================================
-- §1. ℤ-БАЗИС (1, ω) КОЛЬЦА ЦЕЛЫХ 𝓞(K2p)
-- =====================================================================

section obasis

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℤ-скаляр на 𝓞-элементе при вложении в K2p: n•x ↦ alg(n)·x -/
lemma coe_zsmul (n : ℤ) (x : 𝓞 (K2P p)) :
    (((n : ℤ) • x : 𝓞 (K2P p)) : K2P p) = algebraMap ℚ (K2P p) (n : ℚ) * (x : K2P p) := by
  have hx : IsIntegral ℤ (x : K2P p) := x.2
  change (((n : ℤ) • (x : 𝓞 (K2P p)) : 𝓞 (K2P p)) : K2P p) =
    algebraMap ℚ (K2P p) (n : ℚ) * (x : K2P p)
  rw [Algebra.smul_def]
  change ((algebraMap ℤ (𝓞 (K2P p)) n * x : 𝓞 (K2P p)) : K2P p) =
    algebraMap ℚ (K2P p) (n : ℚ) * (x : K2P p)
  rw [show (algebraMap ℤ (𝓞 (K2P p)) n * x : 𝓞 (K2P p)) =
      ⟨algebraMap ℤ (K2P p) n * (x : K2P p), by
        exact IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := K2P p) (x := n)) hx⟩ by
    rfl]
  change algebraMap ℤ (K2P p) n * (x : K2P p) =
    algebraMap ℚ (K2P p) (n : ℚ) * (x : K2P p)
  congr 1

/-- ℤ-скаляр на 1 при вложении -/
lemma coe_zsmul_one (n : ℤ) :
    (((n : ℤ) • Oe0 p : 𝓞 (K2P p)) : K2P p) =
      algebraMap ℚ (K2P p) (n : ℚ) := by
  rw [coe_zsmul, coe_Oe0, mul_one]

/-- ℤ-скаляр на ω при вложении -/
lemma coe_zsmul_omega (n : ℤ) :
    (((n : ℤ) • omegaK2_int p : 𝓞 (K2P p)) : K2P p) =
      algebraMap ℚ (K2P p) (n : ℚ) * omegaK2 p := by
  rw [coe_zsmul, coe_omegaK2_int]

/-- ℤ- и ℚ-действия на K2p согласованы -/
lemma zsmul_eq_rat (n : ℤ) (x : K2P p) : (n : ℤ) • x = (n : ℚ) • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- семейство векторов ℤ-базиса (1, ω) в 𝓞(K2p) -/
def bvec (i : Fin 2) : 𝓞 (K2P p) := ![Oe0 p, omegaK2_int p] i

@[simp] lemma bvec_zero : bvec 0 = Oe0 p := by simp [bvec]
@[simp] lemma bvec_one : bvec 1 = omegaK2_int p := by simp [bvec]

/-- ℚ-линейная независимость (1, ω) в K2p (PowerBasis AdjoinRoot (f2 p)) -/
lemma linIndep_Q_one_omega :
    LinearIndependent ℚ (fun i : Fin 2 => ![((1 : K2P p)), omegaK2 p] i) := by
  let pb : PowerBasis ℚ (K2P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := f2 p) (f2_ne_zero p)
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f2 p) (f2_ne_zero p)).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact f2_natDegree p
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K2P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K2P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK2 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (f2 p) = omegaK2 p
    rfl
  have hfun : (fun i : Fin 2 => ![((1 : K2P p)), omegaK2 p] i) =
      (fun i : Fin 2 => b i) := by
    funext i
    fin_cases i <;> simp [hb0, hb1]
  rw [hfun]
  exact b.linearIndependent

/-- ℚ-соотношение между 1 и ω тривиально -/
lemma q_coord_eq_zero {u v : ℚ} (h : u • (1 : K2P p) + v • omegaK2 p = 0) :
    u = 0 ∧ v = 0 := by
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : K2P p)), omegaK2 p] i) i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa using h
  have hLI : ∀ (s : Finset (Fin 2)) (g : Fin 2 → ℚ),
      (∑ i ∈ s, g i • (fun i : Fin 2 => ![((1 : K2P p)), omegaK2 p] i) i) = 0 →
        ∀ i ∈ s, g i = 0 :=
    (linearIndependent_iff'.1 linIndep_Q_one_omega)
  let g : Fin 2 → ℚ := fun i => ![u, v] i
  have hg0 : g 0 = 0 := hLI Finset.univ g hsum 0 (by simp)
  have hg1 : g 1 = 0 := hLI Finset.univ g hsum 1 (by simp)
  exact ⟨by simpa [g] using hg0, by simpa [g] using hg1⟩

/-- ℤ-соотношение между 1 и ω тривиально -/
lemma z_coord_eq_zero {a b : ℤ} (h : (a : ℤ) • (1 : K2P p) + (b : ℤ) • omegaK2 p = 0) :
    a = 0 ∧ b = 0 := by
  have hQ : (a : ℚ) • (1 : K2P p) + (b : ℚ) • omegaK2 p = 0 := by
    rw [← zsmul_eq_rat a (1 : K2P p), ← zsmul_eq_rat b (omegaK2 p)]
    exact h
  rcases q_coord_eq_zero hQ with ⟨ha, hb⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- ℤ-линейная независимость семейства (1,ω), смотрящего в K2p -/
lemma linIndep_Z_coe :
    LinearIndependent ℤ (fun i : Fin 2 => (bvec (p := p) i : K2P p)) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro f g hfg
  have hz : (∑ i : Fin 2, (f - g) i • (bvec (p := p) i : K2P p)) = 0 := by
    have hL : Fintype.linearCombination ℤ (fun i : Fin 2 => (bvec (p := p) i : K2P p)) (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    rw [Fintype.linearCombination_apply] at hL
    exact hL
  rw [Fin.sum_univ_two] at hz
  have hz' : ((f - g) 0 : ℤ) • (1 : K2P p) + ((f - g) 1 : ℤ) • omegaK2 p = 0 := by
    simpa [bvec] using hz
  rcases z_coord_eq_zero hz' with ⟨h0, h1⟩
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h0)
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h1)

/-- (Oe0, omegaK2_int) ℤ-линейно независимы в 𝓞(K2p) -/
lemma linIndep_bvec : LinearIndependent ℤ (bvec (p := p)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzK : ((g 0 : ℤ) • (1 : K2P p) + (g 1 : ℤ) • omegaK2 p) = 0 := by
    have hco := congrArg (fun t : 𝓞 (K2P p) => (t : K2P p)) hg
    simpa [bvec, coe_Oe0, coe_omegaK2_int] using hco
  rcases z_coord_eq_zero hzK with ⟨h0, h1⟩
  fin_cases i <;> assumption

/-- 𝓞(K2p) порождается (Oe0, omegaK2_int) как ℤ-модуль -/
lemma span_bvec_top : ⊤ ≤ Submodule.span ℤ (Set.range (bvec (p := p))) := by
  intro x hx
  rcases K2pGround.integral_basis_coord (p := p) x with ⟨a, b, hz⟩
  have hspan0 : (a : ℤ) • Oe0 p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (a : ℤ) (Submodule.subset_span ⟨0, by simp [bvec]⟩)
  have hspan1 : (b : ℤ) • omegaK2_int p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (b : ℤ) (Submodule.subset_span ⟨1, by simp [bvec]⟩)
  have hsum : (a : ℤ) • Oe0 p + (b : ℤ) • omegaK2_int p ∈
      Submodule.span ℤ (Set.range (bvec (p := p))) :=
    Submodule.add_mem _ hspan0 hspan1
  have hxeq : x = (a : ℤ) • Oe0 p + (b : ℤ) • omegaK2_int p := by
    apply Subtype.ext
    calc
      (x : K2P p) = algebraMap ℚ (K2P p) (a : ℚ) + algebraMap ℚ (K2P p) (b : ℚ) * omegaK2 p := hz
      _ = (((a : ℤ) • Oe0 p : 𝓞 (K2P p)) : K2P p) +
          (((b : ℤ) • omegaK2_int p : 𝓞 (K2P p)) : K2P p) := by
        rw [coe_zsmul_one, coe_zsmul_omega]
      _ = (((a : ℤ) • Oe0 p + (b : ℤ) • omegaK2_int p : 𝓞 (K2P p)) : K2P p) := by
        simp
  exact hxeq ▸ hsum

/-- (1, ω) — ℤ-базис 𝓞(K2p): b 0 = 1, b 1 = ω (коэффициенты-проекции в K2p).
ЗАКРЫВАЕТ `K2pGround.ground_goal_obasis`. -/
noncomputable def obasis : Module.Basis (Fin 2) ℤ (𝓞 (K2P p)) :=
  Module.Basis.mk linIndep_bvec span_bvec_top

@[simp] lemma coe_obasis_zero : ((obasis (p := p) 0 : 𝓞 (K2P p)) : K2P p) = 1 := by
  simp [obasis, Module.Basis.mk_apply, bvec]

@[simp] lemma coe_obasis_one : ((obasis (p := p) 1 : 𝓞 (K2P p)) : K2P p) = omegaK2 p := by
  simp [obasis, Module.Basis.mk_apply, bvec]

/-- ЗАКРЫТИЕ `K2pGround.ground_goal_obasis`: ∃ ℤ-базис (1, ω) -/
theorem ground_obasis_closed : ground_goal_obasis (p := p) := by
  unfold ground_goal_obasis
  refine ⟨obasis (p := p), ?_, ?_⟩
  · simpa using (coe_obasis_zero (p := p))
  · simpa using (coe_obasis_one (p := p))

end obasis

-- =====================================================================
-- §1b. 𝓞(K2p) = ℤ[ω] (exponent(ω) = 1 — вход KD-биекции для k2p_power)
-- =====================================================================

section ground_base

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ((k : 𝓞 K2p) : K2p) = (k : K2p). -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 (K2P p)) : K2P p) = (k : K2P p) := rfl

/-- alg_rat(k) = (k : K2p): ℚ-вложение целого k. -/
lemma alg_rat_int (k : ℤ) : algebraMap ℚ (K2P p) (k : ℚ) = (k : K2P p) := by
  norm_num

/-- int_elem k = (k : 𝓞 K2p). -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem (p := p) k = (k : 𝓞 (K2P p)) := by
  apply Subtype.ext
  change algebraMap ℚ (K2P p) (k : ℚ) = ((k : 𝓞 (K2P p)) : K2P p)
  rw [coe_intCast_ringOfIntegers (p := p)]
  exact alg_rat_int (p := p) k

/-- представление целого элемента: x0 = (a : 𝓞) + (b : 𝓞)·omegaK2_int. -/
lemma integral_basis_internal (x0 : 𝓞 (K2P p)) : ∃ a b : ℤ,
    x0 = int_elem (p := p) a + int_elem (p := p) b * omegaK2_int p := by
  rcases integral_basis_coord (p := p) x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K2P p) = (int_elem (p := p) a : K2P p) +
    (int_elem (p := p) b : K2P p) * omegaK2 p
  rw [hx]
  simp

/-- ℤ[omegaK2_int p] = ⊤ (𝓞 K2p = ℤ[ω]); закрывает ground_goal_ringOfIntegers. -/
lemma adjoin_top_theta : Algebra.adjoin ℤ ({omegaK2_int p} : Set (𝓞 (K2P p))) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 (K2P p)) := Algebra.adjoin ℤ ({omegaK2_int p} : Set (𝓞 (K2P p)))
  have hSt : omegaK2_int p ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omegaK2_int p)
  have hScalar (k : ℤ) : (k : 𝓞 (K2P p)) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- ground_goal_ringOfIntegers закрыт: 𝓞 K2p = ℤ[ω]. -/
theorem ground_ringOfIntegers_closed : ground_goal_ringOfIntegers (p := p) :=
  adjoin_top_theta

/-- exponent(ω) = 1. -/
lemma exponent_omegaK2_one : RingOfIntegers.exponent (omegaK2_int p) = 1 :=
  (RingOfIntegers.exponent_eq_one_iff (θ := omegaK2_int p)).mpr adjoin_top_theta

/-- q ∤ exponent(ω) для любого простого q (применимость KD-биекции). -/
lemma exponent_theta_not_dvd {q : ℕ} [Fact q.Prime] :
    ¬ q ∣ RingOfIntegers.exponent (omegaK2_int p) := by
  rw [exponent_omegaK2_one]
  intro h
  have hq1 : q = 1 := Nat.dvd_one.mp h
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  omega

end ground_base

-- =====================================================================
-- §2. ДИСКРИМИНАНТ: discr K2p = −8p (прямой ℚ-расчёт базиса (1, ω) из k2p_ground)
-- =====================================================================

section discr

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- discr K2p = −8p: `K2pGround.discr_field_of_obasis` (прямой расчёт матрицы следов
ℚ-базиса (1, ω): tr(1)·tr(ω²) − tr(ω)² = 2·(−4p) − 0² = −8p) на НОВОМ ℤ-базисе
`obasis`; QuadGeneric T1-версия (для ω² = ω − c) здесь НЕ используется. -/
theorem discr_K2P : NumberField.discr (K2P p) = -(((8 * p : ℕ)) : ℤ) :=
  K2pGround.discr_field_of_obasis (p := p) (obasis (p := p))
    (coe_obasis_zero (p := p)) (coe_obasis_one (p := p))

/-- ЗАКРЫТИЕ `K2pGround.ground_goal_discr`: discr K2p = −8p. -/
theorem ground_discr_closed : ground_goal_discr (p := p) := by
  unfold ground_goal_discr
  exact discr_K2P

end discr

-- =====================================================================
-- §3. finrank = 2 И |𝓞/q𝓞| = q² (через ℤ-базис: absNorm (q) = q^{finrank})
-- =====================================================================

section cardinality

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- СЛЕДСТВИЕ БАЗИСА: finrank ℤ (𝓞(K2p)) = 2 -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 (K2P p)) = 2 := by
  rw [Module.finrank_eq_card_basis (obasis (p := p))]
  simp

/-- главный идеал (q) в 𝓞(K2p) (intCast-форма) -/
def qIdeal (q : ℕ) : Ideal (𝓞 (K2P p)) :=
  Ideal.span ({((q : ℤ) : 𝓞 (K2P p))} : Set (𝓞 (K2P p)))

/-- ((q : ℤ) : 𝓞) = (q : 𝓞) -/
lemma intCastElem_eq (q : ℕ) : ((q : ℤ) : 𝓞 (K2P p)) = (q : 𝓞 (K2P p)) := by simp

/-- qIdeal q = span {(q : ℕ)-каст} -/
lemma qIdeal_eq_natCast_span (q : ℕ) :
    qIdeal q = Ideal.span ({(q : 𝓞 (K2P p))} : Set (𝓞 (K2P p))) := by
  unfold qIdeal
  apply congrArg Ideal.span
  ext x
  constructor <;> intro hx <;> simpa [intCastElem_eq q] using hx

/-- |𝓞/q𝓞| = q² для ЛЮБОГО q: absNorm = кардинальность фактор-кольца;
через `Ideal.absNorm_span_natCast` = q^{finrank} и finrank = 2. -/
theorem absNorm_span_intCast (q : ℕ) :
    Ideal.absNorm (qIdeal (p := p) q) = q ^ 2 := by
  rw [qIdeal_eq_natCast_span (p := p) q]
  rw [Ideal.absNorm_span_natCast]
  rw [finrank_ringOfIntegers (p := p)]

end cardinality

-- =====================================================================
-- §4. ЗАГОТОВКА ЦЕЛЕЙ СЛЕДУЮЩЕГО ФАЙЛА (k2p_identity): χ_{−8p} = chi2p
-- =====================================================================

section next_file_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k2p_identity №1: χ_{−8p} ПОЛНОСТЬЮ мультипликативен:
χ_{−8p}(a·b) = χ_{−8p}(a)·χ_{−8p}(b) для ЛЮБЫХ a, b ∈ ℤ (χ_{−8p} = χ₈·(·/p) —
гомоморфизм моноидов). -/
def identity_chi_mul_goal : Prop :=
  ∀ a b : ℤ, chi2p p (a * b) = chi2p p a * chi2p p b

/-- ЦЕЛЬ k2p_identity №2: χ_{−8p} периодичен по модулю 8p:
χ_{−8p}(a + 8p) = χ_{−8p}(a) (следствие периодов χ₈ (mod 8) и (·/p) (mod p)). -/
def identity_chi_period_goal : Prop :=
  ∀ a : ℤ, chi2p p (a + ((8 * p : ℕ) : ℤ)) = chi2p p a

/-- ПАКЕТ ЦЕЛЕЙ k2p_identity (заготовка; коэффициентные цели уровня zetaCoeff/aK
формулируются в самом k2p_identity; см. также `K2pPower.local_power_goal_K2p`,
закрытую в k2p_power). -/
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

/-- Витрина p = 3: f2 = X² + 6, дискриминант 0 − 4·6 = −24. -/
example : f2 3 = X ^ 2 + C (6 : ℚ) := by norm_num [f2]

/-- Витрина p = 7: f2 = X² + 14, дискриминант −56. -/
example : f2 7 = X ^ 2 + C (14 : ℚ) := by norm_num [f2]

/-- Витрина p = 19: f2 = X² + 38, дискриминант −152. -/
example : f2 19 = X ^ 2 + C (38 : ℚ) := by norm_num [f2]

/-- Витрина обазия p = 7: b 0 = 1. -/
example : ((obasis (p := 7) 0 : 𝓞 (K2P 7)) : K2P 7) = 1 := coe_obasis_zero (p := 7)

/-- Витрина обазия p = 7: b 1 = ω. -/
example : ((obasis (p := 7) 1 : 𝓞 (K2P 7)) : K2P 7) = omegaK2 7 := coe_obasis_one (p := 7)

/-- Витрина finrank: ℤ-ранг 𝓞(K2p) равен 2 (p = 3, 7, 19). -/
example : Module.finrank ℤ (𝓞 (K2P 3)) = 2 := finrank_ringOfIntegers (p := 3)
example : Module.finrank ℤ (𝓞 (K2P 7)) = 2 := finrank_ringOfIntegers (p := 7)
example : Module.finrank ℤ (𝓞 (K2P 19)) = 2 := finrank_ringOfIntegers (p := 19)

/-- Витрина discr: discr K2p = −8p численно (p = 3, 7, 19). -/
example : NumberField.discr (K2P 3) = -24 := by
  rw [discr_K2P (p := 3)]
  norm_num
example : NumberField.discr (K2P 7) = -56 := by
  rw [discr_K2P (p := 7)]
  norm_num
example : NumberField.discr (K2P 19) = -152 := by
  rw [discr_K2P (p := 19)]
  norm_num

/-- Витрина |𝓞/q𝓞| = q²: p = 7, q = 3 и q = 10 («любое q»). -/
example : Ideal.absNorm (qIdeal (p := 7) 3) = 9 := by
  rw [absNorm_span_intCast (p := 7) 3]
  norm_num
example : Ideal.absNorm (qIdeal (p := 7) 10) = 100 := by
  rw [absNorm_span_intCast (p := 7) 10]
  norm_num

/-- Витрина заземления: цели обазия, кольца целых и дискриминанта закрыты при p = 7. -/
example : ground_goal_obasis (p := 7) := ground_obasis_closed (p := 7)
example : ground_goal_ringOfIntegers (p := 7) := ground_ringOfIntegers_closed (p := 7)
example : ground_goal_discr (p := 7) := ground_discr_closed (p := 7)

/-- Витрина: exponent(ω) = 1 (вход KD). -/
example : RingOfIntegers.exponent (omegaK2_int 7) = 1 := exponent_omegaK2_one

/-- Витрина χ_{−8p} (p = 7): χ_{−56}(3) = χ₈(3)·(3/7) = (−1)·(−1) = 1. -/
example : chi2p 7 (3 : ℤ) = 1 := by norm_num [chi2p]

/-- Витрина χ_{−8p} (p = 7): чётный аргумент: χ_{−56}(2) = 0 (разветвление 2). -/
example : chi2p 7 (2 : ℤ) = 0 := by norm_num [chi2p]

/-- Витрина χ_{−8p} (p = 7): χ_{−56}(7) = 0 (разветвление p). -/
example : chi2p 7 (7 : ℤ) = 0 := by norm_num [chi2p]

/-- Витрина целей следующего файла: next_file_goals(7) разворачивается в конъюнкцию. -/
example : next_file_goals (p := 7) ↔
    (identity_chi_mul_goal (p := 7) ∧ identity_chi_period_goal (p := 7)) :=
  Iff.rfl

end Showcases

end K2pBasisClose
