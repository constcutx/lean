import k6p_kd
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# k6p_basis_close.lean — ЗАКРЫТИЕ ℤ-БАЗИСА (1, ω), ДИСКРИМИНАНТА, НОРМЫ/СЛЕДА K6p
(namespace `K6pBasisClose`; импорты: k6p_kd (→ k6p_qr → k6p_ground → quad_generic);
 mathlib @5aedf732)

Четвёртый файл K6p-конвейера: закрывает §6 файла `k6p_kd` (его `next_file_goals`):
  * `K6pKD.basis_close_goal_obasis` (= `ground_goal_obasis`) — (1, ω) ℤ-базис 𝓞(K6p);
  * `K6pKD.basis_close_goal_discr`  (= `ground_goal_discr`)  — discr K6p = −24p = 4·(−6p).
Образцы: `k2p_basis_close.lean` (тот же шаблон T2: ω² = −6p, tr ω = 0, «чистый»
дискриминант −24p из матрицы следов [[2, 0], [0, −12p]]) и `k5p_basis_close.lean`
(та же схема ℤ-базиса: независимость через ℚ-базис AdjoinRoot + порождение спуском).
ОТЛИЧИЕ K6p: спуск координат `K6pGround.integral_basis_coord` требует p ≠ 3
(6p бесквадратно лишь при p ≠ 3; p = 3 конвейер исключает: ℤ[√−18] ≠ 𝓞(ℚ(√−2))),
поэтому `obasis` и всё, что через него, несёт `hp3' : p ≠ 3`; публичные обёртки
принимают `hp3'` явным аргументом (как в `k6p_kd`).

ЗАКРЫВАЕТСЯ (0 sorry/axiom/admit/unsafe):
  §1. ℤ-БАЗИС (1, ω) кольца 𝓞(K6p): семейство `bvec` = (Oe0, omegaK6_int);
      * ℤ-линейная независимость: спуск в K6p + ℚ-базис `AdjoinRoot.powerBasis`
        (переиндексированный на Fin 2) — `linIndep_Q_one_omega`, `z_coord_eq_zero`,
        `linIndep_bvec`;
      * порождение: покоординатный спуск `K6pGround.integral_basis_coord` (p ≠ 3) —
        `span_bvec_top`; итоговый `obasis : Module.Basis (Fin 2) ℤ (𝓞 (K6P p))`
        с `coe_obasis_zero : (obasis 0 : K6P p) = 1`, `coe_obasis_one : … = ω`;
      * `ground_obasis_closed` + `basis_close_goal_obasis_closed` (обе — при hp3').
  §2. ДИСКРИМИНАНТ: `discr_obasis` (discr ℤ-базиса = −24p; локализация ℤ→ℚ +
      ℚ-матрица следов `K6pGround.discr_of_basis`), `discr_K6P` = −24p через
      `NumberField.discr_eq_discr` (связь ℤ-базиса с дискриминантом поля);
      `basis_close_goal_discr_closed`.
  §2b. НОРМА/СЛЕД в базисе (1, ω): `trace_obasis_zero` (tr 1 = 2),
      `trace_obasis_one` (tr ω = 0), `trace_obasis_one_sq` (tr ω² = −12p),
      `norm_omega` (N ω = ω·σ(ω) = 6p).
  §3. `finrank ℤ (𝓞 K6p) = 2` (через `obasis`) и |𝓞/q𝓞| = q² для любого q:
      `absNorm (qIdeal q) = q ^ 2` (`absNorm_span_intCast`).
  §4. КЛЮЧЕВЫЕ ТОЖДЕСТВА БАЗИСА (для k6p_power / k6p_identity): `obasis_zero_eq_one`,
      `obasis_one_eq_omega`, `obasis_zero_sq`, `obasis_one_sq`, `omega_int_sq`
      (ω² = −6p как вектор (−6p)·b₀), `omega_int_mul_obasis_zero/one`
      (столбцы матрицы умножения на ω), `sum_repr_obasis`, `sigmaK6_int_Oe0`,
      `sigmaK6_int_omega`.
  §5. `next_file_goals` — заготовка целей `k6p_identity`: полная мультипликативность
      и периодичность χ_{−24p} = `K6pGround.chi6p` (mod 24p); `kd_next_file_goals_closed`
      (весь пакет §6 `k6p_kd` закрыт при p ≠ 3).

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k6p_basis_close.lean
-/

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial K6pGround

namespace K6pBasisClose

-- =====================================================================
-- §1. ℤ-БАЗИС (1, ω) КОЛЬЦА ЦЕЛЫХ 𝓞(K6p)
-- =====================================================================

section obasis

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℤ-скаляр на 𝓞-элементе при вложении в K6p: n•x ↦ alg(n)·x -/
lemma coe_zsmul (n : ℤ) (x : 𝓞 (K6P p)) :
    (((n : ℤ) • x : 𝓞 (K6P p)) : K6P p) = algebraMap ℚ (K6P p) (n : ℚ) * (x : K6P p) := by
  have hx : IsIntegral ℤ (x : K6P p) := x.2
  change (((n : ℤ) • (x : 𝓞 (K6P p)) : 𝓞 (K6P p)) : K6P p) =
    algebraMap ℚ (K6P p) (n : ℚ) * (x : K6P p)
  rw [Algebra.smul_def]
  change ((algebraMap ℤ (𝓞 (K6P p)) n * x : 𝓞 (K6P p)) : K6P p) =
    algebraMap ℚ (K6P p) (n : ℚ) * (x : K6P p)
  rw [show (algebraMap ℤ (𝓞 (K6P p)) n * x : 𝓞 (K6P p)) =
      ⟨algebraMap ℤ (K6P p) n * (x : K6P p), by
        exact IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := K6P p) (x := n)) hx⟩ by
    rfl]
  change algebraMap ℤ (K6P p) n * (x : K6P p) =
    algebraMap ℚ (K6P p) (n : ℚ) * (x : K6P p)
  congr 1

/-- ℤ-скаляр на 1 при вложении -/
lemma coe_zsmul_one (n : ℤ) :
    (((n : ℤ) • Oe0 p : 𝓞 (K6P p)) : K6P p) =
      algebraMap ℚ (K6P p) (n : ℚ) := by
  rw [coe_zsmul, coe_Oe0, mul_one]

/-- ℤ-скаляр на ω при вложении -/
lemma coe_zsmul_omega (n : ℤ) :
    (((n : ℤ) • omegaK6_int p : 𝓞 (K6P p)) : K6P p) =
      algebraMap ℚ (K6P p) (n : ℚ) * omegaK6 p := by
  rw [coe_zsmul, coe_omegaK6_int]

/-- ℤ- и ℚ-действия на K6p согласованы -/
lemma zsmul_eq_rat (n : ℤ) (x : K6P p) : (n : ℤ) • x = (n : ℚ) • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- семейство векторов ℤ-базиса (1, ω) в 𝓞(K6p) -/
def bvec (i : Fin 2) : 𝓞 (K6P p) := ![Oe0 p, omegaK6_int p] i

@[simp] lemma bvec_zero : bvec 0 = Oe0 p := by simp [bvec]
@[simp] lemma bvec_one : bvec 1 = omegaK6_int p := by simp [bvec]

/-- ℚ-линейная независимость (1, ω) в K6p (PowerBasis AdjoinRoot (f6 p)) -/
lemma linIndep_Q_one_omega :
    LinearIndependent ℚ (fun i : Fin 2 => ![((1 : K6P p)), omegaK6 p] i) := by
  let pb : PowerBasis ℚ (K6P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := f6 p) (f6_ne_zero p)
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f6 p) (f6_ne_zero p)).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact f6_natDegree p
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K6P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K6P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK6 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (f6 p) = omegaK6 p
    rfl
  have hfun : (fun i : Fin 2 => ![((1 : K6P p)), omegaK6 p] i) =
      (fun i : Fin 2 => b i) := by
    funext i
    fin_cases i <;> simp [hb0, hb1]
  rw [hfun]
  exact b.linearIndependent

/-- ℚ-соотношение между 1 и ω тривиально -/
lemma q_coord_eq_zero {u v : ℚ} (h : u • (1 : K6P p) + v • omegaK6 p = 0) :
    u = 0 ∧ v = 0 := by
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : K6P p)), omegaK6 p] i) i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa using h
  have hLI : ∀ (s : Finset (Fin 2)) (g : Fin 2 → ℚ),
      (∑ i ∈ s, g i • (fun i : Fin 2 => ![((1 : K6P p)), omegaK6 p] i) i) = 0 →
        ∀ i ∈ s, g i = 0 :=
    (linearIndependent_iff'.1 linIndep_Q_one_omega)
  let g : Fin 2 → ℚ := fun i => ![u, v] i
  have hg0 : g 0 = 0 := hLI Finset.univ g hsum 0 (by simp)
  have hg1 : g 1 = 0 := hLI Finset.univ g hsum 1 (by simp)
  exact ⟨by simpa [g] using hg0, by simpa [g] using hg1⟩

/-- ℤ-соотношение между 1 и ω тривиально -/
lemma z_coord_eq_zero {a b : ℤ} (h : (a : ℤ) • (1 : K6P p) + (b : ℤ) • omegaK6 p = 0) :
    a = 0 ∧ b = 0 := by
  have hQ : (a : ℚ) • (1 : K6P p) + (b : ℚ) • omegaK6 p = 0 := by
    rw [← zsmul_eq_rat a (1 : K6P p), ← zsmul_eq_rat b (omegaK6 p)]
    exact h
  rcases q_coord_eq_zero hQ with ⟨ha, hb⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- ℤ-линейная независимость семейства (1,ω), смотрящего в K6p -/
lemma linIndep_Z_coe :
    LinearIndependent ℤ (fun i : Fin 2 => (bvec (p := p) i : K6P p)) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro f g hfg
  have hz : (∑ i : Fin 2, (f - g) i • (bvec (p := p) i : K6P p)) = 0 := by
    have hL : Fintype.linearCombination ℤ (fun i : Fin 2 => (bvec (p := p) i : K6P p)) (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    rw [Fintype.linearCombination_apply] at hL
    exact hL
  rw [Fin.sum_univ_two] at hz
  have hz' : ((f - g) 0 : ℤ) • (1 : K6P p) + ((f - g) 1 : ℤ) • omegaK6 p = 0 := by
    simpa [bvec] using hz
  rcases z_coord_eq_zero hz' with ⟨h0, h1⟩
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h0)
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h1)

/-- (Oe0, omegaK6_int) ℤ-линейно независимы в 𝓞(K6p) -/
lemma linIndep_bvec : LinearIndependent ℤ (bvec (p := p)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzK : ((g 0 : ℤ) • (1 : K6P p) + (g 1 : ℤ) • omegaK6 p) = 0 := by
    have hco := congrArg (fun t : 𝓞 (K6P p) => (t : K6P p)) hg
    simpa [bvec, coe_Oe0, coe_omegaK6_int] using hco
  rcases z_coord_eq_zero hzK with ⟨h0, h1⟩
  fin_cases i <;> assumption

section span

variable [hp3' : Fact (p ≠ 3)]

/-- 𝓞(K6p) порождается (Oe0, omegaK6_int) как ℤ-модуль (спуск: p ≠ 3) -/
lemma span_bvec_top : ⊤ ≤ Submodule.span ℤ (Set.range (bvec (p := p))) := by
  intro x hx
  rcases K6pGround.integral_basis_coord (p := p) x hp3'.out with ⟨a, b, hz⟩
  have hspan0 : (a : ℤ) • Oe0 p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (a : ℤ) (Submodule.subset_span ⟨0, by simp [bvec]⟩)
  have hspan1 : (b : ℤ) • omegaK6_int p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (b : ℤ) (Submodule.subset_span ⟨1, by simp [bvec]⟩)
  have hsum : (a : ℤ) • Oe0 p + (b : ℤ) • omegaK6_int p ∈
      Submodule.span ℤ (Set.range (bvec (p := p))) :=
    Submodule.add_mem _ hspan0 hspan1
  have hxeq : x = (a : ℤ) • Oe0 p + (b : ℤ) • omegaK6_int p := by
    apply Subtype.ext
    calc
      (x : K6P p) = algebraMap ℚ (K6P p) (a : ℚ) + algebraMap ℚ (K6P p) (b : ℚ) * omegaK6 p := hz
      _ = (((a : ℤ) • Oe0 p : 𝓞 (K6P p)) : K6P p) +
          (((b : ℤ) • omegaK6_int p : 𝓞 (K6P p)) : K6P p) := by
        rw [coe_zsmul_one, coe_zsmul_omega]
      _ = (((a : ℤ) • Oe0 p + (b : ℤ) • omegaK6_int p : 𝓞 (K6P p)) : K6P p) := by
        simp
  exact hxeq ▸ hsum

/-- (1, ω) — ℤ-базис 𝓞(K6p): b 0 = 1, b 1 = ω (коэффициенты-проекции в K6p).
ЗАКРЫВАЕТ `K6pKD.basis_close_goal_obasis` / `K6pGround.ground_goal_obasis`. -/
noncomputable def obasis : Module.Basis (Fin 2) ℤ (𝓞 (K6P p)) :=
  Module.Basis.mk linIndep_bvec span_bvec_top

@[simp] lemma coe_obasis_zero : ((obasis (p := p) 0 : 𝓞 (K6P p)) : K6P p) = 1 := by
  simp [obasis, Module.Basis.mk_apply, bvec]

@[simp] lemma coe_obasis_one : ((obasis (p := p) 1 : 𝓞 (K6P p)) : K6P p) = omegaK6 p := by
  simp [obasis, Module.Basis.mk_apply, bvec]

end span

end obasis

-- =====================================================================
-- §2. ДИСКРИМИНАНТ: discr ℤ-базиса = −24p = 4·(−6p), discr поля = −24p
-- =====================================================================

section discr

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЗАКРЫТИЕ `K6pGround.ground_goal_obasis`: ∃ ℤ-базис (1, ω) (при p ≠ 3) -/
theorem ground_obasis_closed (hp3' : p ≠ 3) : ground_goal_obasis (p := p) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  unfold ground_goal_obasis
  refine ⟨obasis (p := p), ?_, ?_⟩
  · simpa using (coe_obasis_zero (p := p))
  · simpa using (coe_obasis_one (p := p))

/-- ЗАКРЫТИЕ `K6pKD.basis_close_goal_obasis` (цель §6 `k6p_kd`; hp3' — спуск) -/
theorem basis_close_goal_obasis_closed (hp3' : p ≠ 3) :
    K6pKD.basis_close_goal_obasis (p := p) := by
  unfold K6pKD.basis_close_goal_obasis
  exact ground_obasis_closed (p := p) hp3'

section discr_basis

variable [hp3' : Fact (p ≠ 3)]

/-- ДИСКРИМИНАНТ ℤ-БАЗИСА (close-лемма «ℤ-базис ↔ дискриминант поля»):
discr ℤ-базиса (1, ω) = −24p. Доказательство: локализация ℤ-базиса в ℚ-базис
(`Basis.localizationLocalization`) + ℚ-матрица следов
(`K6pGround.discr_of_basis`: tr 1 = 2, tr ω = 0, tr ω² = −12p ⟹ det = 2·(−12p) = −24p),
затем сравнение по вложению ℤ ↪ ℚ (`Algebra.discr_localizationLocalization`). -/
theorem discr_obasis :
    Algebra.discr ℤ (obasis (p := p)) = -(((24 * p : ℕ)) : ℤ) := by
  let bQ : Module.Basis (Fin 2) ℚ (K6P p) :=
    (obasis (p := p)).localizationLocalization ℚ (nonZeroDivisors ℤ) (K6P p)
  have hbQ0 : bQ 0 = (1 : K6P p) := by simpa [bQ] using (coe_obasis_zero (p := p))
  have hbQ1 : bQ 1 = omegaK6 p := by simpa [bQ] using (coe_obasis_one (p := p))
  have hdiscrQ : Algebra.discr ℚ bQ = -(((24 * p : ℕ)) : ℚ) :=
    discr_of_basis (p := p) bQ hbQ0 hbQ1
  have hloc : (Algebra.discr ℤ (obasis (p := p)) : ℚ) = Algebra.discr ℚ bQ := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ)
      (Sₘ := K6P p) (M := nonZeroDivisors ℤ) (obasis (p := p))
    simpa [bQ] using h.symm
  have hd : (Algebra.discr ℤ (obasis (p := p)) : ℚ) = ((-(((24 * p : ℕ)) : ℤ)) : ℚ) := by
    rw [hloc, hdiscrQ]
    push_cast
    ring
  exact Rat.intCast_injective hd

end discr_basis

/-- ДИСКРИМИНАНТ ПОЛЯ: discr K6p = −24p = 4·(−6p) (фундаментальный: −6p ≡ 2 mod 4);
связь ℤ-базиса и поля — `NumberField.discr_eq_discr`. -/
theorem discr_K6P (hp3' : p ≠ 3) :
    NumberField.discr (K6P p) = -(((24 * p : ℕ)) : ℤ) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  rw [← NumberField.discr_eq_discr (K6P p) (obasis (p := p))]
  exact discr_obasis (p := p)

/-- ЗАКРЫТИЕ `K6pKD.basis_close_goal_discr` (цель §6 `k6p_kd`) -/
theorem basis_close_goal_discr_closed (hp3' : p ≠ 3) :
    K6pKD.basis_close_goal_discr (p := p) := by
  unfold K6pKD.basis_close_goal_discr
  exact discr_K6P (p := p) hp3'

end discr

-- =====================================================================
-- §2b. НОРМА/СЛЕД БАЗИСА (1, ω): tr 1 = 2, tr ω = 0, tr ω² = −12p, N ω = 6p
-- =====================================================================

section trace_norm

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)]

/-- tr(b₀) = 2: след 1 в ℚ-модели (close-лемма «след»). -/
theorem trace_obasis_zero :
    Algebra.trace ℚ (K6P p) ((obasis (p := p) 0 : 𝓞 (K6P p)) : K6P p) = 2 := by
  rw [coe_obasis_zero]
  exact trace_one_K6 (p := p)

/-- tr(b₁) = 0: tr ω = 0 (nextCoeff f6 = 0; T2-шаблон без среднего члена). -/
theorem trace_obasis_one :
    Algebra.trace ℚ (K6P p) ((obasis (p := p) 1 : 𝓞 (K6P p)) : K6P p) = 0 := by
  rw [coe_obasis_one]
  exact trace_omegaK6 (p := p)

/-- tr(ω²) = −12p: след квадрата ω (вход ℚ-матрицы следов, det = −24p). -/
theorem trace_obasis_one_sq :
    Algebra.trace ℚ (K6P p) (((obasis (p := p) 1 : 𝓞 (K6P p)) : K6P p) ^ 2) =
      -(((12 * p : ℕ)) : ℚ) := by
  rw [coe_obasis_one]
  exact trace_omegaK6_sq (p := p)

/-- N ω = 6p: ω·σ(ω) = ω·(−ω) = −ω² = 6p (close-лемма «норма»). -/
theorem norm_omega :
    omegaK6 p * sigmaK6 p (omegaK6 p) = algebraMap ℚ (K6P p) (6 * (p : ℚ)) := by
  rw [sigmaK6_omega]
  rw [show omegaK6 p * (-omegaK6 p) = -(omegaK6 p ^ 2) by ring]
  rw [omegaK6_sq]
  simp

end trace_norm

-- =====================================================================
-- §3. finrank = 2 И |𝓞/q𝓞| = q² (через ℤ-базис: absNorm (q) = q^{finrank})
-- =====================================================================

section cardinality

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)]

/-- СЛЕДСТВИЕ БАЗИСА: finrank ℤ (𝓞(K6p)) = 2 -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 (K6P p)) = 2 := by
  rw [Module.finrank_eq_card_basis (obasis (p := p))]
  simp

/-- главный идеал (q) в 𝓞(K6p) (intCast-форма, как в def-целях k6p_kd) -/
def qIdeal (q : ℕ) : Ideal (𝓞 (K6P p)) :=
  Ideal.span ({((q : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))

/-- ((q : ℤ) : 𝓞) = (q : 𝓞) -/
lemma intCastElem_eq (q : ℕ) : ((q : ℤ) : 𝓞 (K6P p)) = (q : 𝓞 (K6P p)) := by simp

/-- qIdeal q = span {(q : ℕ)-каст} -/
lemma qIdeal_eq_natCast_span (q : ℕ) :
    qIdeal q = Ideal.span ({(q : 𝓞 (K6P p))} : Set (𝓞 (K6P p))) := by
  unfold qIdeal
  apply congrArg Ideal.span
  ext x
  constructor <;> intro hx <;> simpa [intCastElem_eq q] using hx

/-- |𝓞/q𝓞| = q² для ЛЮБОГО q: absNorm = кардинальность фактор-кольца
(`Ideal.absNorm_apply`); через `Ideal.absNorm_span_natCast` = q^{finrank} и
finrank = 2 (из ℤ-базиса `obasis`); ср. `K6pKD.absNorm_span_intCast` (через
`NumberField.RingOfIntegers.rank`). -/
theorem absNorm_span_intCast (q : ℕ) :
    Ideal.absNorm (qIdeal (p := p) q) = q ^ 2 := by
  rw [qIdeal_eq_natCast_span (p := p) q]
  rw [Ideal.absNorm_span_natCast]
  rw [finrank_ringOfIntegers (p := p)]

end cardinality

-- =====================================================================
-- §4. КЛЮЧЕВЫЕ ТОЖДЕСТВА БАЗИСА (для k6p_power / k6p_identity)
-- =====================================================================

section basis_identities

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)]

/-- b₀ = 1 как элемент 𝓞 (вложение инъективно). -/
lemma obasis_zero_eq_one : obasis (p := p) 0 = Oe0 p := by
  have h : ((obasis (p := p) 0 : 𝓞 (K6P p)) : K6P p) =
      ((Oe0 p : 𝓞 (K6P p)) : K6P p) := by
    simp
  exact Subtype.ext h

/-- b₁ = ω как элемент 𝓞. -/
lemma obasis_one_eq_omega : obasis (p := p) 1 = omegaK6_int p := by
  have h : ((obasis (p := p) 1 : 𝓞 (K6P p)) : K6P p) =
      ((omegaK6_int p : 𝓞 (K6P p)) : K6P p) := by
    simp
  exact Subtype.ext h

/-- Таблица умножения, (0,0): b₀² = b₀. -/
lemma obasis_zero_sq : obasis (p := p) 0 * obasis (p := p) 0 = obasis (p := p) 0 := by
  have h : ((obasis (p := p) 0 * obasis (p := p) 0 : 𝓞 (K6P p)) : K6P p) =
      ((obasis (p := p) 0 : 𝓞 (K6P p)) : K6P p) := by
    simp
  exact Subtype.ext h

/-- Первый столбец умножения на ω: ω·b₀ = b₁. -/
lemma omega_int_mul_obasis_zero :
    omegaK6_int p * obasis (p := p) 0 = obasis (p := p) 1 := by
  have h : ((omegaK6_int p * obasis (p := p) 0 : 𝓞 (K6P p)) : K6P p) =
      ((obasis (p := p) 1 : 𝓞 (K6P p)) : K6P p) := by
    simp
  exact Subtype.ext h

/-- Второй столбец умножения на ω: ω·b₁ = (−6p)·b₀; ω² = −6p. -/
lemma omega_int_sq :
    (omegaK6_int p) ^ 2 = (-(((6 * p : ℕ)) : ℤ)) • obasis (p := p) 0 := by
  have h : (((omegaK6_int p) ^ 2 : 𝓞 (K6P p)) : K6P p) =
      (((-(((6 * p : ℕ)) : ℤ)) • obasis (p := p) 0 : 𝓞 (K6P p)) : K6P p) := by
    have h1 : (((omegaK6_int p) ^ 2 : 𝓞 (K6P p)) : K6P p) = (omegaK6 p) ^ 2 := by
      simp
    rw [h1, coe_zsmul, coe_obasis_zero, mul_one, omegaK6_sq]
    congr 1
    push_cast
    ring
  exact Subtype.ext h

/-- ω·b₁ = (−6p)·b₀. -/
lemma omega_int_mul_obasis_one :
    omegaK6_int p * obasis (p := p) 1 = (-(((6 * p : ℕ)) : ℤ)) • obasis (p := p) 0 := by
  rw [obasis_one_eq_omega, ← pow_two]
  exact omega_int_sq (p := p)

/-- Таблица умножения, (1,1): b₁² = (−6p)·b₀ (ω² = −6p в базисе (1, ω)). -/
lemma obasis_one_sq :
    obasis (p := p) 1 * obasis (p := p) 1 = (-(((6 * p : ℕ)) : ℤ)) • obasis (p := p) 0 := by
  rw [obasis_one_eq_omega, ← pow_two]
  exact omega_int_sq (p := p)

/-- Разложение любого x ∈ 𝓞(K6p) по ℤ-базису (1, ω). -/
lemma sum_repr_obasis (x : 𝓞 (K6P p)) :
    (∑ i : Fin 2, (obasis (p := p)).repr x i • obasis (p := p) i) = x :=
  (obasis (p := p)).sum_repr x

/-- σ фиксирует b₀ = 1 (σ — автоморфизм комплексного сопряжения). -/
lemma sigmaK6_int_Oe0 : sigmaK6_int (p := p) (Oe0 p) = Oe0 p := by
  apply Subtype.ext
  change sigmaK6 p (1 : K6P p) = (1 : K6P p)
  exact map_one (sigmaK6 p)

/-- σ(b₁) = −b₁: σ(ω) = −ω. -/
lemma sigmaK6_int_omega : sigmaK6_int (p := p) (omegaK6_int p) = -omegaK6_int p := by
  apply Subtype.ext
  change sigmaK6 p (omegaK6 p) = -(omegaK6 p)
  exact sigmaK6_omega (p := p)

end basis_identities

-- =====================================================================
-- §5. ЗАГОТОВКА ЦЕЛЕЙ СЛЕДУЮЩЕГО ФАЙЛА (k6p_identity): χ_{−24p} = chi6p
-- =====================================================================

section next_file_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k6p_identity №1: χ_{−24p} ПОЛНОСТЬЮ мультипликативен:
χ_{−24p}(a·b) = χ_{−24p}(a)·χ_{−24p}(b) для ЛЮБЫХ a, b ∈ ℤ
(χ_{−24p} = χ₄·χ₈·(·/3)·(·/p) — гомоморфизм моноидов). -/
def identity_chi_mul_goal : Prop :=
  ∀ a b : ℤ, chi6p p (a * b) = chi6p p a * chi6p p b

/-- ЦЕЛЬ k6p_identity №2: χ_{−24p} периодичен по модулю 24p:
χ_{−24p}(a + 24p) = χ_{−24p}(a) (следствие периодов χ₄, χ₈, (·/3), (·/p)). -/
def identity_chi_period_goal : Prop :=
  ∀ a : ℤ, chi6p p (a + ((24 * p : ℕ) : ℤ)) = chi6p p a

/-- ПАКЕТ ЦЕЛЕЙ k6p_identity (заготовка; коэффициентные цели G4/G5 уровня
zetaCoeff/aK — порт `ParamIdentity.local_power_goal`/`aK_mul_goal`/`identity_goal` —
формулируются в самом k6p_identity после импорта `analytic_factor`). -/
def next_file_goals : Prop :=
  identity_chi_mul_goal (p := p) ∧ identity_chi_period_goal (p := p)

end next_file_goals

section kd_closures

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ПАКЕТ `K6pKD.next_file_goals` (§6 `k6p_kd`) закрыт ЦЕЛИКОМ при p ≠ 3:
ℤ-базис (1, ω) + дискриминант −24p. -/
theorem kd_next_file_goals_closed (hp3' : p ≠ 3) : K6pKD.next_file_goals (p := p) := by
  unfold K6pKD.next_file_goals
  exact ⟨basis_close_goal_obasis_closed (p := p) hp3',
    basis_close_goal_discr_closed (p := p) hp3'⟩

end kd_closures

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 23)
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (7 ≠ 3) := ⟨by norm_num⟩
local instance : Fact (11 ≠ 3) := ⟨by norm_num⟩
local instance : Fact (23 ≠ 3) := ⟨by norm_num⟩

/-- Витрина p = 7: f6 = X² + 42, дискриминант 0 − 4·42 = −168 = −24·7. -/
example : f6 7 = X ^ 2 + C (42 : ℚ) := by norm_num [f6]

/-- Витрина p = 11: f6 = X² + 66, дискриминант −264 = −24·11. -/
example : f6 11 = X ^ 2 + C (66 : ℚ) := by norm_num [f6]

/-- Ключевое равенство дискриминанта: −24p = 4·(−6p) (p = 7, 11, 23). -/
example : (4 : ℤ) * (-(((6 * 7 : ℕ)) : ℤ)) = -168 := by norm_num
example : (4 : ℤ) * (-(((6 * 11 : ℕ)) : ℤ)) = -264 := by norm_num
example : (4 : ℤ) * (-(((6 * 23 : ℕ)) : ℤ)) = -552 := by norm_num

/-- Витрина obasis p = 7: b 0 = 1. -/
example : ((obasis (p := 7) 0 : 𝓞 (K6P 7)) : K6P 7) = 1 := coe_obasis_zero (p := 7)

/-- Витрина obasis p = 7: b 1 = ω. -/
example : ((obasis (p := 7) 1 : 𝓞 (K6P 7)) : K6P 7) = omegaK6 7 := coe_obasis_one (p := 7)

/-- Витрина discr ℤ-базиса (1, ω): −168 при p = 7. -/
example : Algebra.discr ℤ (obasis (p := 7)) = -168 := by
  rw [discr_obasis (p := 7)]
  norm_num

/-- Витрина discr поля: discr K6p = −24p численно (p = 7, 11, 23). -/
example : NumberField.discr (K6P 7) = -168 := by
  rw [discr_K6P (p := 7) (by norm_num)]
  norm_num
example : NumberField.discr (K6P 11) = -264 := by
  rw [discr_K6P (p := 11) (by norm_num)]
  norm_num
example : NumberField.discr (K6P 23) = -552 := by
  rw [discr_K6P (p := 23) (by norm_num)]
  norm_num

/-- Витрина следов/нормы базиса при p = 7: tr 1 = 2, tr ω = 0, tr ω² = −84, N ω = 42. -/
example : Algebra.trace ℚ (K6P 7) ((obasis (p := 7) 0 : 𝓞 (K6P 7)) : K6P 7) = 2 :=
  trace_obasis_zero (p := 7)
example : Algebra.trace ℚ (K6P 7) ((obasis (p := 7) 1 : 𝓞 (K6P 7)) : K6P 7) = 0 :=
  trace_obasis_one (p := 7)
example : Algebra.trace ℚ (K6P 7) (((obasis (p := 7) 1 : 𝓞 (K6P 7)) : K6P 7) ^ 2) = -84 := by
  rw [trace_obasis_one_sq (p := 7)]
  norm_num
example : omegaK6 7 * sigmaK6 7 (omegaK6 7) = algebraMap ℚ (K6P 7) (6 * (7 : ℚ)) :=
  norm_omega (p := 7)

/-- Витрина таблицы умножения (p = 7): b₁² = (−42)·b₀. -/
example : obasis (p := 7) 1 * obasis (p := 7) 1 =
    (-(((6 * 7 : ℕ)) : ℤ)) • obasis (p := 7) 0 :=
  obasis_one_sq (p := 7)

/-- Витрина второго столбца умножения на ω (p = 7): ω² = (−42)·b₀. -/
example : (omegaK6_int 7) ^ 2 = (-(((6 * 7 : ℕ)) : ℤ)) • obasis (p := 7) 0 :=
  omega_int_sq (p := 7)

/-- Витрина первого столбца умножения на ω (p = 7): ω·b₀ = b₁. -/
example : omegaK6_int 7 * obasis (p := 7) 0 = obasis (p := 7) 1 :=
  omega_int_mul_obasis_zero (p := 7)

/-- Витрина σ (p = 7): σ(b₁) = −b₁. -/
example : sigmaK6_int (p := 7) (omegaK6_int 7) = -omegaK6_int 7 :=
  sigmaK6_int_omega (p := 7)

/-- Витрина finrank: ℤ-ранг 𝓞(K6p) равен 2 (p = 7, 11, 23). -/
example : Module.finrank ℤ (𝓞 (K6P 7)) = 2 := finrank_ringOfIntegers (p := 7)
example : Module.finrank ℤ (𝓞 (K6P 11)) = 2 := finrank_ringOfIntegers (p := 11)
example : Module.finrank ℤ (𝓞 (K6P 23)) = 2 := finrank_ringOfIntegers (p := 23)

/-- Витрина |𝓞/q𝓞| = q²: p = 7, q = 3 и q = 10 («любое q»). -/
example : Ideal.absNorm (qIdeal (p := 7) 3) = 9 := by
  rw [absNorm_span_intCast (p := 7) 3]
  norm_num
example : Ideal.absNorm (qIdeal (p := 7) 10) = 100 := by
  rw [absNorm_span_intCast (p := 7) 10]
  norm_num

/-- Витрина заземления: цели обазия и дискриминанта (§6 k6p_kd) закрыты при p = 7. -/
example : ground_goal_obasis (p := 7) := ground_obasis_closed (p := 7) (by norm_num)
example : K6pKD.basis_close_goal_obasis (p := 7) :=
  basis_close_goal_obasis_closed (p := 7) (by norm_num)
example : K6pKD.basis_close_goal_discr (p := 7) :=
  basis_close_goal_discr_closed (p := 7) (by norm_num)

/-- Витрина: ВЕСЬ пакет `K6pKD.next_file_goals` (§6 k6p_kd) закрыт при p = 7. -/
example : K6pKD.next_file_goals (p := 7) := kd_next_file_goals_closed (p := 7) (by norm_num)

/-- Витрина χ_{−24p} (p = 7): χ_{−168}(13) = (+1)(−1)(+1)(−1) = 1 — расщепление. -/
example : chi6p 7 (13 : ℤ) = 1 := by norm_num [chi6p]

/-- Витрина χ_{−24p} (p = 7): χ_{−168}(3) = 0 (разветвление 3). -/
example : chi6p 7 (3 : ℤ) = 0 := by norm_num [chi6p]

/-- Витрина χ_{−24p} (p = 7): χ_{−168}(5) = −1 — инерция. -/
example : chi6p 7 (5 : ℤ) = -1 := by norm_num [chi6p]

/-- Витрина целей следующего файла: next_file_goals(7) разворачивается в конъюнкцию. -/
example : next_file_goals (p := 7) ↔
    (identity_chi_mul_goal (p := 7) ∧ identity_chi_period_goal (p := 7)) :=
  Iff.rfl

end Showcases

end K6pBasisClose
