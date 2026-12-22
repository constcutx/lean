import k3p_kd
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# k3p_basis_close.lean — ЗАКРЫТИЕ ℤ-БАЗИСА (1, ω), ДИСКРИМИНАНТА, НОРМЫ/СЛЕДА K3p
(namespace `K3pBasisClose`; импорты: k3p_kd (→ k3p_qr → k3p_ground → quad_generic);
 mathlib @5aedf732)

Четвёртый файл K3p-конвейера: закрывает §6 файла `k3p_kd` (его `next_file_goals`):
  * `K3pKD.basis_close_goal_obasis` (= `ground_goal_obasis`) — (1, ω) ℤ-базис 𝓞(K3p);
  * `K3pKD.basis_close_goal_discr`  (= `ground_goal_discr`)  — discr K3p = −12p.
Образцы: `k6p_basis_close.lean` (тот же шаблон T2: ω² = −3p, tr ω = 0, «чистый»
дискриминант −12p из матрицы следов [[2, 0], [0, −6p]]) и `k5p_basis_close.lean`
(та же схема ℤ-базиса: независимость через ℚ-базис AdjoinRoot + порождение спуском).

ВНИМАНИЕ (сверка с разведкой/заданием): D = −12p, НЕ −3p. Вариант 𝓞 = ℤ[(1+√−3p)/2]
(T1, f = X² − X + (3p+1)/4) — это случай p ≡ 1 (mod 4), в K3p-конвейере НЕ возникает:
p ≡ 3 (mod 4) ⟹ 3p ≡ 1 (mod 4) ⟹ −3p ≡ 3 (mod 4) — «чистый» T2-случай без сдвига:
𝓞(K3p) = ℤ[ω], ω = √−3p, дискриминант базиса (1, ω) = −12p = 4·(−3p) —
фундаментальный (−3p ≡ 3 mod 4 бесквадратно при p ≠ 3; −12p ≡ 12 mod 16).

ОТЛИЧИЕ K3p: спуск координат `K3pGround.integral_basis_coord` требует p ≠ 3
(3p бесквадратно лишь при p ≠ 3; p = 3 конвейер исключает: ℤ[√−27] ≠ 𝓞(ℚ(√−3))),
поэтому `obasis` и всё, что через него, несёт `hp3' : p ≠ 3`; публичные обёртки
принимают `hp3'` явным аргументом (как в `k3p_kd`).

ЗАКРЫВАЕТСЯ (0 sorry/axiom/admit/unsafe):
  §1. ℤ-БАЗИС (1, ω) кольца 𝓞(K3p): семейство `bvec` = (Oe0, omegaK3_int);
      * ℤ-линейная независимость: спуск в K3p + ℚ-базис `AdjoinRoot.powerBasis`
        (переиндексированный на Fin 2) — `linIndep_Q_one_omega`, `z_coord_eq_zero`,
        `linIndep_bvec`;
      * порождение: покоординатный спуск `K3pGround.integral_basis_coord` (p ≠ 3) —
        `span_bvec_top`; итоговый `obasis : Module.Basis (Fin 2) ℤ (𝓞 (K3P p))`
        с `coe_obasis_zero : (obasis 0 : K3P p) = 1`, `coe_obasis_one : … = ω`;
      * `ground_obasis_closed` + `basis_close_goal_obasis_closed` (обе — при hp3').
  §2. ДИСКРИМИНАНТ: `discr_obasis` (discr ℤ-базиса = −12p; локализация ℤ→ℚ +
      ℚ-матрица следов `K3pGround.discr_of_basis`), `discr_K3P` = −12p через
      `NumberField.discr_eq_discr` (связь ℤ-базиса с дискриминантом поля; запасной
      вход — готовая `K3pGround.discr_field_of_obasis`); `basis_close_goal_discr_closed`.
  §2b. НОРМА/СЛЕД в базисе (1, ω): `trace_obasis_zero` (tr 1 = 2),
      `trace_obasis_one` (tr ω = 0), `trace_obasis_one_sq` (tr ω² = −6p),
      `norm_omega` (N ω = ω·σ(ω) = 3p).
  §3. `finrank ℤ (𝓞 K3p) = 2` (через `obasis`) и |𝓞/q𝓞| = q² для любого q:
      `absNorm (qIdeal q) = q ^ 2` (`absNorm_span_intCast`).
  §4. КЛЮЧЕВЫЕ ТОЖДЕСТВА БАЗИСА (для k3p_power / k3p_identity): `obasis_zero_eq_one`,
      `obasis_one_eq_omega`, `obasis_zero_sq`, `obasis_one_sq`, `omega_int_sq`
      (ω² = −3p как вектор (−3p)·b₀), `omega_int_mul_obasis_zero/one`
      (столбцы матрицы умножения на ω), `sum_repr_obasis`, `sigmaK3_int_Oe0`,
      `sigmaK3_int_omega`.
  §5. `next_file_goals` — заготовка целей `k3p_identity`: полная мультипликативность
      и периодичность χ_{−12p} = `K3pGround.chi3p` (mod 12p); `kd_next_file_goals_closed`
      (весь пакет §6 `k3p_kd` закрыт при p ≠ 3).

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k3p_basis_close --olean
-/

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial K3pGround

namespace K3pBasisClose

-- =====================================================================
-- §1. ℤ-БАЗИС (1, ω) КОЛЬЦА ЦЕЛЫХ 𝓞(K3p)
-- =====================================================================

section obasis

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℤ-скаляр на 𝓞-элементе при вложении в K3p: n•x ↦ alg(n)·x -/
lemma coe_zsmul (n : ℤ) (x : 𝓞 (K3P p)) :
    (((n : ℤ) • x : 𝓞 (K3P p)) : K3P p) = algebraMap ℚ (K3P p) (n : ℚ) * (x : K3P p) := by
  have hx : IsIntegral ℤ (x : K3P p) := x.2
  change (((n : ℤ) • (x : 𝓞 (K3P p)) : 𝓞 (K3P p)) : K3P p) =
    algebraMap ℚ (K3P p) (n : ℚ) * (x : K3P p)
  rw [Algebra.smul_def]
  change ((algebraMap ℤ (𝓞 (K3P p)) n * x : 𝓞 (K3P p)) : K3P p) =
    algebraMap ℚ (K3P p) (n : ℚ) * (x : K3P p)
  rw [show (algebraMap ℤ (𝓞 (K3P p)) n * x : 𝓞 (K3P p)) =
      ⟨algebraMap ℤ (K3P p) n * (x : K3P p), by
        exact IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := K3P p) (x := n)) hx⟩ by
    rfl]
  change algebraMap ℤ (K3P p) n * (x : K3P p) =
    algebraMap ℚ (K3P p) (n : ℚ) * (x : K3P p)
  congr 1

/-- ℤ-скаляр на 1 при вложении -/
lemma coe_zsmul_one (n : ℤ) :
    (((n : ℤ) • Oe0 p : 𝓞 (K3P p)) : K3P p) =
      algebraMap ℚ (K3P p) (n : ℚ) := by
  rw [coe_zsmul, coe_Oe0, mul_one]

/-- ℤ-скаляр на ω при вложении -/
lemma coe_zsmul_omega (n : ℤ) :
    (((n : ℤ) • omegaK3_int p : 𝓞 (K3P p)) : K3P p) =
      algebraMap ℚ (K3P p) (n : ℚ) * omegaK3 p := by
  rw [coe_zsmul, coe_omegaK3_int]

/-- ℤ- и ℚ-действия на K3p согласованы -/
lemma zsmul_eq_rat (n : ℤ) (x : K3P p) : (n : ℤ) • x = (n : ℚ) • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- семейство векторов ℤ-базиса (1, ω) в 𝓞(K3p) -/
def bvec (i : Fin 2) : 𝓞 (K3P p) := ![Oe0 p, omegaK3_int p] i

@[simp] lemma bvec_zero : bvec 0 = Oe0 p := by simp [bvec]
@[simp] lemma bvec_one : bvec 1 = omegaK3_int p := by simp [bvec]

/-- ℚ-линейная независимость (1, ω) в K3p (PowerBasis AdjoinRoot (f3 p)) -/
lemma linIndep_Q_one_omega :
    LinearIndependent ℚ (fun i : Fin 2 => ![((1 : K3P p)), omegaK3 p] i) := by
  let pb : PowerBasis ℚ (K3P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := f3 p) (f3_ne_zero p)
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f3 p) (f3_ne_zero p)).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact f3_natDegree p
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K3P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K3P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK3 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (f3 p) = omegaK3 p
    rfl
  have hfun : (fun i : Fin 2 => ![((1 : K3P p)), omegaK3 p] i) =
      (fun i : Fin 2 => b i) := by
    funext i
    fin_cases i <;> simp [hb0, hb1]
  rw [hfun]
  exact b.linearIndependent

/-- ℚ-соотношение между 1 и ω тривиально -/
lemma q_coord_eq_zero {u v : ℚ} (h : u • (1 : K3P p) + v • omegaK3 p = 0) :
    u = 0 ∧ v = 0 := by
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : K3P p)), omegaK3 p] i) i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa using h
  have hLI : ∀ (s : Finset (Fin 2)) (g : Fin 2 → ℚ),
      (∑ i ∈ s, g i • (fun i : Fin 2 => ![((1 : K3P p)), omegaK3 p] i) i) = 0 →
        ∀ i ∈ s, g i = 0 :=
    (linearIndependent_iff'.1 linIndep_Q_one_omega)
  let g : Fin 2 → ℚ := fun i => ![u, v] i
  have hg0 : g 0 = 0 := hLI Finset.univ g hsum 0 (by simp)
  have hg1 : g 1 = 0 := hLI Finset.univ g hsum 1 (by simp)
  exact ⟨by simpa [g] using hg0, by simpa [g] using hg1⟩

/-- ℤ-соотношение между 1 и ω тривиально -/
lemma z_coord_eq_zero {a b : ℤ} (h : (a : ℤ) • (1 : K3P p) + (b : ℤ) • omegaK3 p = 0) :
    a = 0 ∧ b = 0 := by
  have hQ : (a : ℚ) • (1 : K3P p) + (b : ℚ) • omegaK3 p = 0 := by
    rw [← zsmul_eq_rat a (1 : K3P p), ← zsmul_eq_rat b (omegaK3 p)]
    exact h
  rcases q_coord_eq_zero hQ with ⟨ha, hb⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- ℤ-линейная независимость семейства (1,ω), смотрящего в K3p -/
lemma linIndep_Z_coe :
    LinearIndependent ℤ (fun i : Fin 2 => (bvec (p := p) i : K3P p)) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro f g hfg
  have hz : (∑ i : Fin 2, (f - g) i • (bvec (p := p) i : K3P p)) = 0 := by
    have hL : Fintype.linearCombination ℤ (fun i : Fin 2 => (bvec (p := p) i : K3P p)) (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    rw [Fintype.linearCombination_apply] at hL
    exact hL
  rw [Fin.sum_univ_two] at hz
  have hz' : ((f - g) 0 : ℤ) • (1 : K3P p) + ((f - g) 1 : ℤ) • omegaK3 p = 0 := by
    simpa [bvec] using hz
  rcases z_coord_eq_zero hz' with ⟨h0, h1⟩
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h0)
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h1)

/-- (Oe0, omegaK3_int) ℤ-линейно независимы в 𝓞(K3p) -/
lemma linIndep_bvec : LinearIndependent ℤ (bvec (p := p)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzK : ((g 0 : ℤ) • (1 : K3P p) + (g 1 : ℤ) • omegaK3 p) = 0 := by
    have hco := congrArg (fun t : 𝓞 (K3P p) => (t : K3P p)) hg
    simpa [bvec, coe_Oe0, coe_omegaK3_int] using hco
  rcases z_coord_eq_zero hzK with ⟨h0, h1⟩
  fin_cases i <;> assumption

section span

variable [hp3' : Fact (p ≠ 3)]

/-- 𝓞(K3p) порождается (Oe0, omegaK3_int) как ℤ-модуль (спуск: p ≠ 3) -/
lemma span_bvec_top : ⊤ ≤ Submodule.span ℤ (Set.range (bvec (p := p))) := by
  intro x hx
  rcases K3pGround.integral_basis_coord (p := p) x hp3'.out with ⟨a, b, hz⟩
  have hspan0 : (a : ℤ) • Oe0 p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (a : ℤ) (Submodule.subset_span ⟨0, by simp [bvec]⟩)
  have hspan1 : (b : ℤ) • omegaK3_int p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (b : ℤ) (Submodule.subset_span ⟨1, by simp [bvec]⟩)
  have hsum : (a : ℤ) • Oe0 p + (b : ℤ) • omegaK3_int p ∈
      Submodule.span ℤ (Set.range (bvec (p := p))) :=
    Submodule.add_mem _ hspan0 hspan1
  have hxeq : x = (a : ℤ) • Oe0 p + (b : ℤ) • omegaK3_int p := by
    apply Subtype.ext
    calc
      (x : K3P p) = algebraMap ℚ (K3P p) (a : ℚ) + algebraMap ℚ (K3P p) (b : ℚ) * omegaK3 p := hz
      _ = (((a : ℤ) • Oe0 p : 𝓞 (K3P p)) : K3P p) +
          (((b : ℤ) • omegaK3_int p : 𝓞 (K3P p)) : K3P p) := by
        rw [coe_zsmul_one, coe_zsmul_omega]
      _ = (((a : ℤ) • Oe0 p + (b : ℤ) • omegaK3_int p : 𝓞 (K3P p)) : K3P p) := by
        simp
  exact hxeq ▸ hsum

/-- (1, ω) — ℤ-базис 𝓞(K3p): b 0 = 1, b 1 = ω (коэффициенты-проекции в K3p).
ЗАКРЫВАЕТ `K3pKD.basis_close_goal_obasis` / `K3pGround.ground_goal_obasis`. -/
noncomputable def obasis : Module.Basis (Fin 2) ℤ (𝓞 (K3P p)) :=
  Module.Basis.mk linIndep_bvec span_bvec_top

@[simp] lemma coe_obasis_zero : ((obasis (p := p) 0 : 𝓞 (K3P p)) : K3P p) = 1 := by
  simp [obasis, Module.Basis.mk_apply, bvec]

@[simp] lemma coe_obasis_one : ((obasis (p := p) 1 : 𝓞 (K3P p)) : K3P p) = omegaK3 p := by
  simp [obasis, Module.Basis.mk_apply, bvec]

end span

end obasis

-- =====================================================================
-- §2. ДИСКРИМИНАНТ: discr ℤ-базиса = −12p = 4·(−3p), discr поля = −12p
-- =====================================================================

section discr

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЗАКРЫТИЕ `K3pGround.ground_goal_obasis`: ∃ ℤ-базис (1, ω) (при p ≠ 3) -/
theorem ground_obasis_closed (hp3' : p ≠ 3) : ground_goal_obasis (p := p) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  unfold ground_goal_obasis
  refine ⟨obasis (p := p), ?_, ?_⟩
  · simpa using (coe_obasis_zero (p := p))
  · simpa using (coe_obasis_one (p := p))

/-- ЗАКРЫТИЕ `K3pKD.basis_close_goal_obasis` (цель §6 `k3p_kd`; hp3' — спуск) -/
theorem basis_close_goal_obasis_closed (hp3' : p ≠ 3) :
    K3pKD.basis_close_goal_obasis (p := p) := by
  unfold K3pKD.basis_close_goal_obasis
  exact ground_obasis_closed (p := p) hp3'

section discr_basis

variable [hp3' : Fact (p ≠ 3)]

/-- ДИСКРИМИНАНТ ℤ-БАЗИСА (close-лемма «ℤ-базис ↔ дискриминант поля»):
discr ℤ-базиса (1, ω) = −12p. Доказательство: локализация ℤ-базиса в ℚ-базис
(`Basis.localizationLocalization`) + ℚ-матрица следов
(`K3pGround.discr_of_basis`: tr 1 = 2, tr ω = 0, tr ω² = −6p ⟹ det = 2·(−6p) = −12p),
затем сравнение по вложению ℤ ↪ ℚ (`Algebra.discr_localizationLocalization`). -/
theorem discr_obasis :
    Algebra.discr ℤ (obasis (p := p)) = -(((12 * p : ℕ)) : ℤ) := by
  let bQ : Module.Basis (Fin 2) ℚ (K3P p) :=
    (obasis (p := p)).localizationLocalization ℚ (nonZeroDivisors ℤ) (K3P p)
  have hbQ0 : bQ 0 = (1 : K3P p) := by simpa [bQ] using (coe_obasis_zero (p := p))
  have hbQ1 : bQ 1 = omegaK3 p := by simpa [bQ] using (coe_obasis_one (p := p))
  have hdiscrQ : Algebra.discr ℚ bQ = -(((12 * p : ℕ)) : ℚ) :=
    discr_of_basis (p := p) bQ hbQ0 hbQ1
  have hloc : (Algebra.discr ℤ (obasis (p := p)) : ℚ) = Algebra.discr ℚ bQ := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ)
      (Sₘ := K3P p) (M := nonZeroDivisors ℤ) (obasis (p := p))
    simpa [bQ] using h.symm
  have hd : (Algebra.discr ℤ (obasis (p := p)) : ℚ) = ((-(((12 * p : ℕ)) : ℤ)) : ℚ) := by
    rw [hloc, hdiscrQ]
    push_cast
    ring
  exact Rat.intCast_injective hd

end discr_basis

/-- ДИСКРИМИНАНТ ПОЛЯ: discr K3p = −12p = 4·(−3p) (фундаментальный: −3p ≡ 3 mod 4);
связь ℤ-базиса и поля — `NumberField.discr_eq_discr` (альтернативный вход —
готовая `K3pGround.discr_field_of_obasis`). -/
theorem discr_K3P (hp3' : p ≠ 3) :
    NumberField.discr (K3P p) = -(((12 * p : ℕ)) : ℤ) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  rw [← NumberField.discr_eq_discr (K3P p) (obasis (p := p))]
  exact discr_obasis (p := p)

/-- ЗАКРЫТИЕ `K3pKD.basis_close_goal_discr` (цель §6 `k3p_kd`) -/
theorem basis_close_goal_discr_closed (hp3' : p ≠ 3) :
    K3pKD.basis_close_goal_discr (p := p) := by
  unfold K3pKD.basis_close_goal_discr
  exact discr_K3P (p := p) hp3'

end discr

-- =====================================================================
-- §2b. НОРМА/СЛЕД БАЗИСА (1, ω): tr 1 = 2, tr ω = 0, tr ω² = −6p, N ω = 3p
-- =====================================================================

section trace_norm

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)]

/-- tr(b₀) = 2: след 1 в ℚ-модели (close-лемма «след»). -/
theorem trace_obasis_zero :
    Algebra.trace ℚ (K3P p) ((obasis (p := p) 0 : 𝓞 (K3P p)) : K3P p) = 2 := by
  rw [coe_obasis_zero]
  exact trace_one_K3 (p := p)

/-- tr(b₁) = 0: tr ω = 0 (nextCoeff f3 = 0; T2-шаблон без среднего члена). -/
theorem trace_obasis_one :
    Algebra.trace ℚ (K3P p) ((obasis (p := p) 1 : 𝓞 (K3P p)) : K3P p) = 0 := by
  rw [coe_obasis_one]
  exact trace_omegaK3 (p := p)

/-- tr(ω²) = −6p: след квадрата ω (вход ℚ-матрицы следов, det = −12p). -/
theorem trace_obasis_one_sq :
    Algebra.trace ℚ (K3P p) (((obasis (p := p) 1 : 𝓞 (K3P p)) : K3P p) ^ 2) =
      -(((6 * p : ℕ)) : ℚ) := by
  rw [coe_obasis_one]
  exact trace_omegaK3_sq (p := p)

/-- N ω = 3p: ω·σ(ω) = ω·(−ω) = −ω² = 3p (close-лемма «норма»). -/
theorem norm_omega :
    omegaK3 p * sigmaK3 p (omegaK3 p) = algebraMap ℚ (K3P p) (3 * (p : ℚ)) := by
  rw [sigmaK3_omega]
  rw [show omegaK3 p * (-omegaK3 p) = -(omegaK3 p ^ 2) by ring]
  rw [omegaK3_sq, map_neg, neg_neg]
  rfl

end trace_norm

-- =====================================================================
-- §3. finrank = 2 И |𝓞/q𝓞| = q² (через ℤ-базис: absNorm (q) = q^{finrank})
-- =====================================================================

section cardinality

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)]

/-- СЛЕДСТВИЕ БАЗИСА: finrank ℤ (𝓞(K3p)) = 2 -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 (K3P p)) = 2 := by
  rw [Module.finrank_eq_card_basis (obasis (p := p))]
  simp

/-- главный идеал (q) в 𝓞(K3p) (intCast-форма, как в def-целях k3p_kd) -/
def qIdeal (q : ℕ) : Ideal (𝓞 (K3P p)) :=
  Ideal.span ({((q : ℤ) : 𝓞 (K3P p))} : Set (𝓞 (K3P p)))

/-- ((q : ℤ) : 𝓞) = (q : 𝓞) -/
lemma intCastElem_eq (q : ℕ) : ((q : ℤ) : 𝓞 (K3P p)) = (q : 𝓞 (K3P p)) := by simp

/-- qIdeal q = span {(q : ℕ)-каст} -/
lemma qIdeal_eq_natCast_span (q : ℕ) :
    qIdeal q = Ideal.span ({(q : 𝓞 (K3P p))} : Set (𝓞 (K3P p))) := by
  unfold qIdeal
  apply congrArg Ideal.span
  ext x
  constructor <;> intro hx <;> simpa [intCastElem_eq q] using hx

/-- |𝓞/q𝓞| = q² для ЛЮБОГО q: absNorm = кардинальность фактор-кольца
(`Ideal.absNorm_apply`); через `Ideal.absNorm_span_natCast` = q^{finrank} и
finrank = 2 (из ℤ-базиса `obasis`); ср. `K3pKD.absNorm_span_intCast` (через
`NumberField.RingOfIntegers.rank`). -/
theorem absNorm_span_intCast (q : ℕ) :
    Ideal.absNorm (qIdeal (p := p) q) = q ^ 2 := by
  rw [qIdeal_eq_natCast_span (p := p) q]
  rw [Ideal.absNorm_span_natCast]
  rw [finrank_ringOfIntegers (p := p)]

end cardinality

-- =====================================================================
-- §4. КЛЮЧЕВЫЕ ТОЖДЕСТВА БАЗИСА (для k3p_power / k3p_identity)
-- =====================================================================

section basis_identities

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)]

/-- b₀ = 1 как элемент 𝓞 (вложение инъективно). -/
lemma obasis_zero_eq_one : obasis (p := p) 0 = Oe0 p := by
  have h : ((obasis (p := p) 0 : 𝓞 (K3P p)) : K3P p) =
      ((Oe0 p : 𝓞 (K3P p)) : K3P p) := by
    simp
  exact Subtype.ext h

/-- b₁ = ω как элемент 𝓞. -/
lemma obasis_one_eq_omega : obasis (p := p) 1 = omegaK3_int p := by
  have h : ((obasis (p := p) 1 : 𝓞 (K3P p)) : K3P p) =
      ((omegaK3_int p : 𝓞 (K3P p)) : K3P p) := by
    simp
  exact Subtype.ext h

/-- Таблица умножения, (0,0): b₀² = b₀. -/
lemma obasis_zero_sq : obasis (p := p) 0 * obasis (p := p) 0 = obasis (p := p) 0 := by
  have h : ((obasis (p := p) 0 * obasis (p := p) 0 : 𝓞 (K3P p)) : K3P p) =
      ((obasis (p := p) 0 : 𝓞 (K3P p)) : K3P p) := by
    simp
  exact Subtype.ext h

/-- Первый столбец умножения на ω: ω·b₀ = b₁. -/
lemma omega_int_mul_obasis_zero :
    omegaK3_int p * obasis (p := p) 0 = obasis (p := p) 1 := by
  have h : ((omegaK3_int p * obasis (p := p) 0 : 𝓞 (K3P p)) : K3P p) =
      ((obasis (p := p) 1 : 𝓞 (K3P p)) : K3P p) := by
    simp
  exact Subtype.ext h

/-- Второй столбец умножения на ω: ω·b₁ = (−3p)·b₀; ω² = −3p. -/
lemma omega_int_sq :
    (omegaK3_int p) ^ 2 = (-(((3 * p : ℕ)) : ℤ)) • obasis (p := p) 0 := by
  have h : (((omegaK3_int p) ^ 2 : 𝓞 (K3P p)) : K3P p) =
      (((-(((3 * p : ℕ)) : ℤ)) • obasis (p := p) 0 : 𝓞 (K3P p)) : K3P p) := by
    have h1 : (((omegaK3_int p) ^ 2 : 𝓞 (K3P p)) : K3P p) = (omegaK3 p) ^ 2 := by
      simp
    rw [h1, coe_zsmul, coe_obasis_zero, mul_one, omegaK3_sq]
    congr 1
    push_cast
    ring
  exact Subtype.ext h

/-- ω·b₁ = (−3p)·b₀. -/
lemma omega_int_mul_obasis_one :
    omegaK3_int p * obasis (p := p) 1 = (-(((3 * p : ℕ)) : ℤ)) • obasis (p := p) 0 := by
  rw [obasis_one_eq_omega, ← pow_two]
  exact omega_int_sq (p := p)

/-- Таблица умножения, (1,1): b₁² = (−3p)·b₀ (ω² = −3p в базисе (1, ω)). -/
lemma obasis_one_sq :
    obasis (p := p) 1 * obasis (p := p) 1 = (-(((3 * p : ℕ)) : ℤ)) • obasis (p := p) 0 := by
  rw [obasis_one_eq_omega, ← pow_two]
  exact omega_int_sq (p := p)

/-- Разложение любого x ∈ 𝓞(K3p) по ℤ-базису (1, ω). -/
lemma sum_repr_obasis (x : 𝓞 (K3P p)) :
    (∑ i : Fin 2, (obasis (p := p)).repr x i • obasis (p := p) i) = x :=
  (obasis (p := p)).sum_repr x

/-- σ фиксирует b₀ = 1 (σ — автоморфизм комплексного сопряжения). -/
lemma sigmaK3_int_Oe0 : sigmaK3_int (p := p) (Oe0 p) = Oe0 p := by
  apply Subtype.ext
  change sigmaK3 p (1 : K3P p) = (1 : K3P p)
  exact map_one (sigmaK3 p)

/-- σ(b₁) = −b₁: σ(ω) = −ω. -/
lemma sigmaK3_int_omega : sigmaK3_int (p := p) (omegaK3_int p) = -omegaK3_int p := by
  apply Subtype.ext
  change sigmaK3 p (omegaK3 p) = -(omegaK3 p)
  exact sigmaK3_omega (p := p)

end basis_identities

-- =====================================================================
-- §5. ЗАГОТОВКА ЦЕЛЕЙ СЛЕДУЮЩЕГО ФАЙЛА (k3p_identity): χ_{−12p} = chi3p
-- =====================================================================

section next_file_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k3p_identity №1: χ_{−12p} ПОЛНОСТЬЮ мультипликативен:
χ_{−12p}(a·b) = χ_{−12p}(a)·χ_{−12p}(b) для ЛЮБЫХ a, b ∈ ℤ
(χ_{−12p} = χ₄·(·/3)·(·/p) — гомоморфизм моноидов). -/
def identity_chi_mul_goal : Prop :=
  ∀ a b : ℤ, chi3p p (a * b) = chi3p p a * chi3p p b

/-- ЦЕЛЬ k3p_identity №2: χ_{−12p} периодичен по модулю 12p:
χ_{−12p}(a + 12p) = χ_{−12p}(a) (следствие периодов χ₄, (·/3), (·/p);
период 12p — вдвое короче k6p-периода 24p). -/
def identity_chi_period_goal : Prop :=
  ∀ a : ℤ, chi3p p (a + ((12 * p : ℕ) : ℤ)) = chi3p p a

/-- ПАКЕТ ЦЕЛЕЙ k3p_identity (заготовка; коэффициентные цели G4/G5 уровня
zetaCoeff/aK — порт `K6pIdentity.local_power_goal`/`aK_mul_goal`/`identity_goal` —
формулируются в самом k3p_identity после импорта `analytic_factor`). -/
def next_file_goals : Prop :=
  identity_chi_mul_goal (p := p) ∧ identity_chi_period_goal (p := p)

end next_file_goals

section kd_closures

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ПАКЕТ `K3pKD.next_file_goals` (§6 `k3p_kd`) закрыт ЦЕЛИКОМ при p ≠ 3:
ℤ-базис (1, ω) + дискриминант −12p. -/
theorem kd_next_file_goals_closed (hp3' : p ≠ 3) : K3pKD.next_file_goals (p := p) := by
  unfold K3pKD.next_file_goals
  exact ⟨basis_close_goal_obasis_closed (p := p) hp3',
    basis_close_goal_discr_closed (p := p) hp3'⟩

end kd_closures

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 19)
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (7 ≠ 3) := ⟨by norm_num⟩
local instance : Fact (11 ≠ 3) := ⟨by norm_num⟩
local instance : Fact (19 ≠ 3) := ⟨by norm_num⟩

/-- Витрина p = 7: f3 = X² + 21, дискриминант 0 − 4·21 = −84 = −12·7. -/
example : f3 7 = X ^ 2 + C (21 : ℚ) := by norm_num [f3]

/-- Витрина p = 11: f3 = X² + 33, дискриминант −132 = −12·11. -/
example : f3 11 = X ^ 2 + C (33 : ℚ) := by norm_num [f3]

/-- Ключевое равенство дискриминанта: −12p = 4·(−3p) (p = 7, 11, 19). -/
example : (4 : ℤ) * (-(((3 * 7 : ℕ)) : ℤ)) = -84 := by norm_num
example : (4 : ℤ) * (-(((3 * 11 : ℕ)) : ℤ)) = -132 := by norm_num
example : (4 : ℤ) * (-(((3 * 19 : ℕ)) : ℤ)) = -228 := by norm_num

/-- Витрина obasis p = 7: b 0 = 1. -/
example : ((obasis (p := 7) 0 : 𝓞 (K3P 7)) : K3P 7) = 1 := coe_obasis_zero (p := 7)

/-- Витрина obasis p = 7: b 1 = ω. -/
example : ((obasis (p := 7) 1 : 𝓞 (K3P 7)) : K3P 7) = omegaK3 7 := coe_obasis_one (p := 7)

/-- Витрина discr ℤ-базиса (1, ω): −84 при p = 7. -/
example : Algebra.discr ℤ (obasis (p := 7)) = -84 := by
  rw [discr_obasis (p := 7)]
  norm_num

/-- Витрина discr поля: discr K3p = −12p численно (p = 7, 11, 19). -/
example : NumberField.discr (K3P 7) = -84 := by
  rw [discr_K3P (p := 7) (by norm_num)]
  norm_num
example : NumberField.discr (K3P 11) = -132 := by
  rw [discr_K3P (p := 11) (by norm_num)]
  norm_num
example : NumberField.discr (K3P 19) = -228 := by
  rw [discr_K3P (p := 19) (by norm_num)]
  norm_num

/-- Витрина следов/нормы базиса при p = 7: tr 1 = 2, tr ω = 0, tr ω² = −42, N ω = 21. -/
example : Algebra.trace ℚ (K3P 7) ((obasis (p := 7) 0 : 𝓞 (K3P 7)) : K3P 7) = 2 :=
  trace_obasis_zero (p := 7)
example : Algebra.trace ℚ (K3P 7) ((obasis (p := 7) 1 : 𝓞 (K3P 7)) : K3P 7) = 0 :=
  trace_obasis_one (p := 7)
example : Algebra.trace ℚ (K3P 7) (((obasis (p := 7) 1 : 𝓞 (K3P 7)) : K3P 7) ^ 2) = -42 := by
  rw [trace_obasis_one_sq (p := 7)]
  norm_num
example : omegaK3 7 * sigmaK3 7 (omegaK3 7) = algebraMap ℚ (K3P 7) (3 * (7 : ℚ)) :=
  norm_omega (p := 7)

/-- Витрина таблицы умножения (p = 7): b₁² = (−21)·b₀. -/
example : obasis (p := 7) 1 * obasis (p := 7) 1 =
    (-(((3 * 7 : ℕ)) : ℤ)) • obasis (p := 7) 0 :=
  obasis_one_sq (p := 7)

/-- Витрина второго столбца умножения на ω (p = 7): ω² = (−21)·b₀. -/
example : (omegaK3_int 7) ^ 2 = (-(((3 * 7 : ℕ)) : ℤ)) • obasis (p := 7) 0 :=
  omega_int_sq (p := 7)

/-- Витрина первого столбца умножения на ω (p = 7): ω·b₀ = b₁. -/
example : omegaK3_int 7 * obasis (p := 7) 0 = obasis (p := 7) 1 :=
  omega_int_mul_obasis_zero (p := 7)

/-- Витрина σ (p = 7): σ(b₁) = −b₁. -/
example : sigmaK3_int (p := 7) (omegaK3_int 7) = -omegaK3_int 7 :=
  sigmaK3_int_omega (p := 7)

/-- Витрина finrank: ℤ-ранг 𝓞(K3p) равен 2 (p = 7, 11, 19). -/
example : Module.finrank ℤ (𝓞 (K3P 7)) = 2 := finrank_ringOfIntegers (p := 7)
example : Module.finrank ℤ (𝓞 (K3P 11)) = 2 := finrank_ringOfIntegers (p := 11)
example : Module.finrank ℤ (𝓞 (K3P 19)) = 2 := finrank_ringOfIntegers (p := 19)

/-- Витрина |𝓞/q𝓞| = q²: p = 7, q = 3 и q = 10 («любое q»). -/
example : Ideal.absNorm (qIdeal (p := 7) 3) = 9 := by
  rw [absNorm_span_intCast (p := 7) 3]
  norm_num
example : Ideal.absNorm (qIdeal (p := 7) 10) = 100 := by
  rw [absNorm_span_intCast (p := 7) 10]
  norm_num

/-- Витрина заземления: цели обазия и дискриминанта (§6 k3p_kd) закрыты при p = 7. -/
example : ground_goal_obasis (p := 7) := ground_obasis_closed (p := 7) (by norm_num)
example : K3pKD.basis_close_goal_obasis (p := 7) :=
  basis_close_goal_obasis_closed (p := 7) (by norm_num)
example : K3pKD.basis_close_goal_discr (p := 7) :=
  basis_close_goal_discr_closed (p := 7) (by norm_num)

/-- Витрина: ВЕСЬ пакет `K3pKD.next_file_goals` (§6 k3p_kd) закрыт при p = 7. -/
example : K3pKD.next_file_goals (p := 7) := kd_next_file_goals_closed (p := 7) (by norm_num)

/-- Витрина χ_{−12p} (p = 7): χ_{−84}(5) = (+1)(−1)(−1) = 1 — расщепление. -/
example : chi3p 7 (5 : ℤ) = 1 := by norm_num [chi3p]

/-- Витрина χ_{−12p} (p = 7): χ_{−84}(13) = (+1)(+1)(−1) = −1 — инерция. -/
example : chi3p 7 (13 : ℤ) = -1 := by norm_num [chi3p]

/-- Витрина χ_{−12p} (p = 7): χ_{−84}(3) = 0 (разветвление 3, «слой тройки»). -/
example : chi3p 7 (3 : ℤ) = 0 := by norm_num [chi3p]

/-- Витрина χ_{−12p} (p = 7): χ_{−84}(7) = 0 (разветвление p). -/
example : chi3p 7 (7 : ℤ) = 0 := by norm_num [chi3p]

/-- Витрина целей следующего файла: next_file_goals(7) разворачивается в конъюнкцию. -/
example : next_file_goals (p := 7) ↔
    (identity_chi_mul_goal (p := 7) ∧ identity_chi_period_goal (p := 7)) :=
  Iff.rfl

end Showcases

end K3pBasisClose
