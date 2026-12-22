import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import h2e_assembly

/-!
# h2b_psi.lean — H2b: digamma series ψ(z) = −γ − 1/z + Σ_{n≥0} (1/(n+1) − 1/(n+1+z))

Доказательство (mathlib @5aedf732; 0 sorry/axiom/admit/unsafe; namespace H2BPsi).

Метод (путь 2б, образец — Cotangent.lean):
  * Γ-Вейерштрасс-члены `psiProdTerm z n := (1 + z/(n+1))⁻¹ · e^{z/(n+1)}`;
  * локально-равномерная сходимость произведения на правой полуплоскости
    `U := {z | 0 < z.re}` (механика `MultipliableUniformlyOn`/`hasProdUniformlyOn_nat_one_add`,
    член `psiProdTerm z n − 1 = O(‖z‖²/(n+1)²)` через `Complex.norm_exp_sub_one_sub_id_le`);
  * отождествление предела частичных произведений с `z · e^{γz} · Γ(z)` из
    `Complex.GammaSeq_tendsto_Gamma` + `Real.tendsto_harmonic_sub_log` (алгебра конечных
    произведений: `GammaSeq z N = N^z/(z·∏(1+z/n))`, `H_N → ln N + γ`);
  * `logDeriv_tendsto` (locally uniform) — лог-производная частичных произведений
    (= частичные суммы `Σ (1/(n+1) − 1/(n+1+z))`) сходится к лог-производной предела
    `z·e^{γz}·Γ(z)`, т.е. к `1/z + γ + ψ(z)`;
  * итог: `Complex.digamma z = −γ − 1/z + Σ' (1/(n+1) − 1/(n+1+z))` на `U`.
-/

noncomputable section

set_option maxHeartbeats 1200000

open scoped Topology BigOperators
open Filter
open Complex

namespace H2BPsi

/-- `γ` как комплексное число (вложение `Real.eulerMascheroniConstant`). -/
def gammaC : ℂ := (Real.eulerMascheroniConstant : ℂ)

/-- правая полуплоскость `{z | 0 < z.re}` — область, где всё сходится и нет полюсов. -/
def U : Set ℂ := {z : ℂ | 0 < z.re}

lemma isOpen_U : IsOpen U := by
  unfold U
  exact (IsOpen.preimage continuous_re (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))))

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at hz

lemma denom_shift_ne_zero {z : ℂ} (hz : z ∈ U) (n : ℕ) : ((n : ℂ) + 1) + z ≠ 0 := by
  change 0 < z.re at hz
  apply ne_zero_of_re_pos
  rw [add_re, add_re, Complex.natCast_re]
  norm_num
  have hn : 0 ≤ (n : ℝ) := by positivity
  nlinarith [hz]

lemma prodTerm_denom_ne_zero {z : ℂ} (hz : z ∈ U) (n : ℕ) : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
  have hc : ((n : ℂ) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnum := denom_shift_ne_zero hz n
  intro h1
  apply hnum
  have h2 : ((n : ℂ) + 1) * (1 + z / ((n : ℂ) + 1)) = ((n : ℂ) + 1) + z := by
    field_simp [hc]
  rw [← h2, h1]
  ring

/-- член Γ-Вейерштрасс-произведения (n ≥ 0; знаменатель `n+1`). -/
def psiProdTerm (z : ℂ) (n : ℕ) : ℂ :=
  (1 + z / ((n : ℂ) + 1))⁻¹ * cexp (z / ((n : ℂ) + 1))

/-- член ψ-ряда: `1/(n+1) − 1/(n+1+z)`. -/
def psiSeriesTerm (z : ℂ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) + 1) - 1 / (((n : ℂ) + 1) + z)

/-- `psiSeriesTerm` в «свёрнутой» форме `z / ((n+1)·(n+1+z))`. -/
lemma psiSeriesTerm_eq_div (hz : z ∈ U) (n : ℕ) :
    psiSeriesTerm z n = z / (((n : ℂ) + 1) * (((n : ℂ) + 1) + z)) := by
  have hc : ((n : ℂ) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hcz := denom_shift_ne_zero hz n
  unfold psiSeriesTerm
  field_simp [hc, hcz]
  ring

/-- комплексные числа Гармони: `chHarmonic n = ∑_{j<n} 1/(j+1)`. -/
def chHarmonic (n : ℕ) : ℂ := ∑ j ∈ Finset.range n, (((j : ℂ) + 1)⁻¹)

lemma chHarmonic_eq_cast (n : ℕ) : chHarmonic n = (harmonic n : ℂ) := by
  unfold chHarmonic
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]

lemma chHarmonic_eq_harmonic_real (n : ℕ) : chHarmonic n = ((harmonic n : ℝ) : ℂ) := by
  rw [chHarmonic_eq_cast]
  norm_num

/-- лог-производная члена произведения: `logDeriv (psiProdTerm · n) z = psiSeriesTerm z n`. -/
lemma logDeriv_psiProdTerm (hz : z ∈ U) (n : ℕ) :
    logDeriv (fun w : ℂ ↦ psiProdTerm w n) z = psiSeriesTerm z n := by
  let c : ℂ := (n : ℂ) + 1
  have hc : c ≠ 0 := by
    dsimp [c]
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hden : 1 + z / c ≠ 0 := by
    simpa [c] using (prodTerm_denom_ne_zero hz n)
  change logDeriv ((fun w : ℂ ↦ (1 + w / c)⁻¹) * (fun w : ℂ ↦ cexp (w / c))) z =
    psiSeriesTerm z n
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w / c)⁻¹) z := by
    refine DifferentiableAt.inv ?_ hden
    fun_prop
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (w / c)) z := by
    exact (hasDerivAt_exp (z / c)).differentiableAt.comp z (by fun_prop)
  have hne1 : (1 + z / c)⁻¹ ≠ 0 := inv_ne_zero hden
  have hne2 : cexp (z / c) ≠ 0 := Complex.exp_ne_zero _
  have hmul := logDeriv_mul (x := z) (f := fun w : ℂ ↦ (1 + w / c)⁻¹)
    (g := fun w : ℂ ↦ cexp (w / c)) hne1 hne2 hd1 hd2
  -- logDeriv (cexp (·/c)) z = 1 / c
  have hB : logDeriv (fun w : ℂ ↦ cexp (w / c)) z = 1 / c := by
    change logDeriv (cexp ∘ fun w : ℂ ↦ w / c) z = 1 / c
    rw [logDeriv_comp (f := cexp) (g := fun w : ℂ ↦ w / c)
      ((hasDerivAt_exp (z / c)).differentiableAt) (by fun_prop)]
    rw [logDeriv_exp]
    rw [deriv_div_const]
    simp
  -- logDeriv ((1 + ·/c)⁻¹) z = -(1 / (c + z))
  have hA : logDeriv (fun w : ℂ ↦ (1 + w / c)⁻¹) z = -(1 / (c + z)) := by
    change logDeriv ((fun x : ℂ => x⁻¹) ∘ fun w : ℂ ↦ 1 + w / c) z = -(1 / (c + z))
    rw [logDeriv_comp (f := fun x : ℂ => x⁻¹) (g := fun w : ℂ ↦ 1 + w / c)
      (DifferentiableAt.inv (by fun_prop) hden) (by fun_prop)]
    rw [logDeriv_inv]
    have hder : deriv (fun w : ℂ ↦ 1 + w / c) z = 1 / c := by
      rw [deriv_const_add']
      rw [deriv_div_const]
      simp
    rw [hder]
    field_simp [hc, hden]
  rw [hmul, hB, hA]
  unfold psiSeriesTerm
  ring

/-- члены произведения не равны нулю на `U`. -/
lemma psiProdTerm_ne_zero (hz : z ∈ U) (n : ℕ) : psiProdTerm z n ≠ 0 := by
  unfold psiProdTerm
  exact mul_ne_zero (inv_ne_zero (prodTerm_denom_ne_zero hz n)) (Complex.exp_ne_zero _)

/-- дифференцируемость одного члена в точке из `U`. -/
lemma differentiableAt_psiProdTerm {w : ℂ} (hw : w ∈ U) (n : ℕ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ psiProdTerm z n) w := by
  unfold psiProdTerm
  apply DifferentiableAt.mul
  · refine DifferentiableAt.inv ?_ (prodTerm_denom_ne_zero hw n)
    fun_prop
  · exact (hasDerivAt_exp (w / ((n : ℂ) + 1))).differentiableAt.comp w (by fun_prop)

/-- лог-производная частичного произведения = частичная сумма членов ряда. -/
lemma logDeriv_prod_range_psiProdTerm (hz : z ∈ U) (N : ℕ) :
    logDeriv (fun w : ℂ ↦ ∏ j ∈ Finset.range N, psiProdTerm w j) z =
      ∑ j ∈ Finset.range N, psiSeriesTerm z j := by
  rw [logDeriv_fun_prod]
  · simp_rw [logDeriv_psiProdTerm hz]
  · intro i hi
    exact psiProdTerm_ne_zero hz i
  · intro i hi
    exact differentiableAt_psiProdTerm hz i

/-- дифференцируемость частичного произведения на всей `U`. -/
lemma differentiableOn_prod_range_psiProdTerm (N : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range N, psiProdTerm w j) U := by
  intro w hw
  have hfun : ∀ j : ℕ, DifferentiableAt ℂ (fun z : ℂ ↦ psiProdTerm z j) w :=
    fun j => differentiableAt_psiProdTerm hw j
  exact (by fun_prop : DifferentiableAt ℂ
    (fun z : ℂ ↦ ∏ j ∈ Finset.range N, psiProdTerm z j) w).differentiableWithinAt

/-- локальная оценка: `‖psiProdTerm z n − 1‖ ≤ 2‖z/(n+1)‖²`, если `‖z/(n+1)‖ ≤ 1/2`. -/
lemma psiProdTerm_sub_one_bound_of_small (hz : z ∈ U) (n : ℕ)
    (ha : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2) :
    ‖psiProdTerm z n - 1‖ ≤ 2 * ‖z / ((n : ℂ) + 1)‖ ^ 2 := by
  let a : ℂ := z / ((n : ℂ) + 1)
  have hden : 1 + a ≠ 0 := by
    simpa [a] using prodTerm_denom_ne_zero hz n
  have hsub : ‖a‖ ≤ 1 := by linarith
  have hval : psiProdTerm z n - 1 = (cexp a - 1 - a) * (1 + a)⁻¹ := by
    dsimp [a, psiProdTerm]
    have hc : ((n : ℂ) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hy : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
      simpa using hden
    have hnz : ((n : ℂ) + 1) + z ≠ 0 := denom_shift_ne_zero hz n
    field_simp [hc, hy, hnz]
    ring
  have hinv : ‖(1 + a)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    rw [← one_div]
    have htri : 1 ≤ ‖1 + a‖ + ‖a‖ := by
      have := norm_add_le (1 + a) (-a)
      simpa [norm_neg] using this
    have hbig : (1 / 2 : ℝ) ≤ ‖1 + a‖ := by nlinarith [ha]
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    calc
      1 / ‖1 + a‖ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le hpos hbig
      _ = 2 := by norm_num
  calc
    ‖psiProdTerm z n - 1‖ = ‖(cexp a - 1 - a) * (1 + a)⁻¹‖ := by rw [hval]
    _ ≤ ‖a‖ ^ 2 * ‖(1 + a)⁻¹‖ := by
      rw [norm_mul]
      gcongr
      exact norm_exp_sub_one_sub_id_le hsub
    _ ≤ ‖a‖ ^ 2 * 2 := by
      gcongr
    _ = 2 * ‖a‖ ^ 2 := by ring
    _ = 2 * ‖z / ((n : ℂ) + 1)‖ ^ 2 := by dsimp [a]

/-- непрерывность члена (минус 1) на подмножестве `U`. -/
lemma continuousOn_psiProdTerm_sub_one (hK : K ⊆ U) (n : ℕ) :
    ContinuousOn (fun w : ℂ => psiProdTerm w n - 1) K := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => psiProdTerm w n - 1) K := by
    intro w hw
    exact ((differentiableAt_psiProdTerm (hK hw) n).sub
      (differentiableAt_const (c := (1 : ℂ)))).differentiableWithinAt
  exact hd.continuousOn

/-- равномерная суммируемая оценка `‖psiProdTerm w n − 1‖ ≤ u n` на компакте из `U`. -/
lemma psiProdTerm_bound_on_compact (hKc : IsCompact K) (hK : K ⊆ U) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in atTop, ∀ w ∈ K, ‖psiProdTerm w n - 1‖ ≤ u n := by
  have hnormCont : ContinuousOn (fun w : ℂ => ‖w‖) K := by fun_prop
  obtain ⟨R0, hR0⟩ := bddAbove_def.mp (IsCompact.bddAbove_image hKc hnormCont)
  let R : ℝ := max R0 0
  have hR : ∀ w ∈ K, ‖w‖ ≤ R := by
    intro w hw
    exact le_trans (hR0 ‖w‖ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hRn : 0 ≤ R := le_max_right R0 0
  obtain ⟨n0, hn0⟩ := exists_nat_ge (2 * R)
  let u : ℕ → ℝ := fun n => (2 * R ^ 2) / ((n : ℝ) + 1) ^ 2
  refine ⟨u, ?_, ?_⟩
  · have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      ((Real.summable_nat_pow_inv (p := 2)).2 (by norm_num : 1 < (2 : ℕ))).congr
        (fun n => by rw [one_div])
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2) := by
      exact (summable_nat_add_iff (k := 1) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).2 hbase
    have hc : Summable (fun n : ℕ => (2 * R ^ 2) * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2)) :=
      hshift.mul_left (2 * R ^ 2)
    refine hc.congr (fun n => ?_)
    dsimp [u]
    rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]
  · filter_upwards [eventually_ge_atTop n0] with n hn
    intro w hw
    have hdpos : 0 < (n : ℝ) + 1 := by positivity
    have hle : ‖w / ((n : ℂ) + 1)‖ ≤ R / ((n : ℝ) + 1) := by
      rw [norm_div]
      have hcge : (n : ℝ) + 1 ≤ ‖((n : ℂ) + 1)‖ := by
        have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by
          rw [add_re, Complex.natCast_re]
          norm_num
        calc
          (n : ℝ) + 1 = ((n : ℂ) + 1).re := hre.symm
          _ ≤ |((n : ℂ) + 1).re| := le_abs_self _
          _ ≤ ‖((n : ℂ) + 1)‖ := abs_re_le_norm _
      have hwRd : ‖w‖ / ((n : ℝ) + 1) ≤ R / ((n : ℝ) + 1) := by
        rw [div_le_iff₀ hdpos]
        rw [div_mul_cancel₀ _ (ne_of_gt hdpos)]
        exact hR w hw
      exact le_trans (div_le_div_of_nonneg_left (norm_nonneg w) hdpos hcge) hwRd
    have hsmall : ‖w / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
      calc
        ‖w / ((n : ℂ) + 1)‖ ≤ R / ((n : ℝ) + 1) := hle
        _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hdpos]
          have hn0R : 2 * R ≤ (n0 : ℝ) := by exact_mod_cast hn0
          have hnn0 : (n0 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
    have hb := psiProdTerm_sub_one_bound_of_small (hK hw) n hsmall
    have hRd : 0 ≤ R / ((n : ℝ) + 1) := div_nonneg hRn (by positivity)
    have hs2 : ‖w / ((n : ℂ) + 1)‖ ^ 2 ≤ (R / ((n : ℝ) + 1)) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) hRd).2 hle
    refine le_trans hb ?_
    dsimp [u]
    rw [div_pow] at hs2
    rw [mul_div_assoc]
    nlinarith [hs2]

/-- произведение сходится равномерно на компактах из `U`. -/
lemma multipliableUniformlyOn_psiProdTerm (hKc : IsCompact K) (hK : K ⊆ U) :
    MultipliableUniformlyOn (fun n : ℕ => fun w : ℂ => psiProdTerm w n) K := by
  obtain ⟨u, hu, hb⟩ := psiProdTerm_bound_on_compact hKc hK
  have hf : MultipliableUniformlyOn
      (fun n : ℕ => fun w : ℂ => 1 + (psiProdTerm w n - 1)) K := by
    exact Summable.multipliableUniformlyOn_nat_one_add hKc hu hb
      (fun n => continuousOn_psiProdTerm_sub_one hK n)
  -- члены совпадают: 1 + (psiProdTerm w n − 1) = psiProdTerm w n
  refine (HasProdUniformlyOn.congr hf.hasProdUniformlyOn (Eventually.of_forall
    (fun (n : Finset ℕ) => ?_))).multipliableUniformlyOn
  intro w hw
  exact Finset.prod_congr rfl (fun i hi => by ring)

/-- произведение локально равномерно сходится на `U` (к своему `tprod`). -/
lemma hasProdLocallyUniformlyOn_psiProdTerm :
    HasProdLocallyUniformlyOn (fun n : ℕ => fun w : ℂ => psiProdTerm w n)
      (fun w => ∏' n : ℕ, psiProdTerm w n) U := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_U ?_
  intro K hKU hKc
  exact (multipliableUniformlyOn_psiProdTerm hKc hKU).hasProdUniformlyOn

-- ============================================================
-- §2. отождествление предела частичных произведений с z·e^{γz}·Γ(z)
-- ============================================================

/-- `∏_{j<N} ((j:ℂ)+1) = N!`. -/
lemma prod_range_succ_cast_factorial (N : ℕ) :
    (∏ j ∈ Finset.range N, (((j : ℂ) + 1))) = (Nat.factorial N : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring

/-- `∏_{j≤N}(z+j) = z·N!·∏_{j<N}(1+z/(j+1))`. -/
lemma prod_range_succ_z_add_one (z : ℂ) (N : ℕ) :
    (∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))) =
      z * (Nat.factorial N : ℂ) * ∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero]
  rw [show (∏ k ∈ Finset.range N, (z + ((k + 1 : ℕ) : ℂ))) =
      ∏ k ∈ Finset.range N, (((k : ℂ) + 1) * (1 + z / ((k : ℂ) + 1))) by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    rw [Nat.cast_add, Nat.cast_one]
    have hc : ((k : ℂ) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hc]
    ring]
  rw [Finset.prod_mul_distrib]
  rw [prod_range_succ_cast_factorial]
  ring

/-- формула Эйлера: `GammaSeq z N = N^z/(z·∏(1+z/(j+1)))`. -/
lemma GammaSeq_eq_pow_div_Q (hz : z ∈ U) {N : ℕ} (_hN : N ≠ 0) :
    GammaSeq z N = (N : ℂ) ^ z / (z * ∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1))) := by
  unfold GammaSeq
  rw [prod_range_succ_z_add_one]
  have hfac : (Nat.factorial N : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero N)
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hQ0 : (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => prodTerm_denom_ne_zero hz j)
  field_simp [hfac, hz0, hQ0]

/-- произведение Вейерштрасс-членов (частичное) = exp-часть · (∏(1+…))⁻¹. -/
lemma prod_range_psiProdTerm_eq_cexp (z : ℂ) (N : ℕ) :
    (∏ j ∈ Finset.range N, psiProdTerm z j) =
      cexp (z * chHarmonic N) * (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ := by
  calc
    (∏ j ∈ Finset.range N, psiProdTerm z j) =
        (∏ j ∈ Finset.range N, cexp (z / ((j : ℂ) + 1))) *
          (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1))⁻¹) := by
      change (∏ j ∈ Finset.range N,
          ((1 + z / ((j : ℂ) + 1))⁻¹ * cexp (z / ((j : ℂ) + 1)))) =
        (∏ j ∈ Finset.range N, cexp (z / ((j : ℂ) + 1))) *
          (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1))⁻¹)
      rw [Finset.prod_mul_distrib]
      ring
    _ = cexp (∑ j ∈ Finset.range N, z / ((j : ℂ) + 1)) *
          (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1))⁻¹) := by
      rw [← Complex.exp_sum]
    _ = cexp (z * chHarmonic N) *
          (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      congr 1
      unfold chHarmonic
      rw [Finset.mul_sum]
      congr 1
/-- частичное произведение = `z·e^{z(H_N − log N)}·GammaSeq z N`. -/
lemma prod_range_psiProdTerm_eq_gammaSeq (hz : z ∈ U) {N : ℕ} (hN : N ≠ 0) :
    (∏ j ∈ Finset.range N, psiProdTerm z j) =
      z * cexp (z * (chHarmonic N - Complex.log (N : ℂ))) * GammaSeq z N := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hQ0 : (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => prodTerm_denom_ne_zero hz j)
  have hQinv : (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ =
      z * GammaSeq z N * (N : ℂ) ^ (-z) := by
    have hgz : (N : ℂ) ^ z * (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ =
        z * GammaSeq z N := by
      rw [GammaSeq_eq_pow_div_Q hz hN]
      field_simp [hz0, hQ0]
    have hM : (N : ℂ) ^ z * (N : ℂ) ^ (-z) = 1 := by
      rw [← cpow_add (x := (N : ℂ)) (y := z) (z := -z) hN0, add_neg_cancel, cpow_zero]
    calc
      (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ =
          (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ *
            ((N : ℂ) ^ z * (N : ℂ) ^ (-z)) := by rw [hM, mul_one]
      _ = (N : ℂ) ^ z * (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ *
            (N : ℂ) ^ (-z) := by ring
      _ = z * GammaSeq z N * (N : ℂ) ^ (-z) := by rw [hgz]
  calc
    (∏ j ∈ Finset.range N, psiProdTerm z j) =
        cexp (z * chHarmonic N) *
          (∏ j ∈ Finset.range N, (1 + z / ((j : ℂ) + 1)))⁻¹ :=
      prod_range_psiProdTerm_eq_cexp z N
    _ = cexp (z * chHarmonic N) * (z * GammaSeq z N * (N : ℂ) ^ (-z)) := by
      rw [hQinv]
    _ = z * cexp (z * (chHarmonic N - Complex.log (N : ℂ))) * GammaSeq z N := by
      rw [Complex.cpow_def_of_ne_zero hN0]
      have hstep : cexp (z * chHarmonic N) * cexp (log (N : ℂ) * -z) =
          cexp (z * (chHarmonic N - Complex.log (N : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      have hre : cexp (z * chHarmonic N) * (z * GammaSeq z N * cexp (log (N : ℂ) * -z)) =
          z * (cexp (z * chHarmonic N) * cexp (log (N : ℂ) * -z)) * GammaSeq z N := by
        ring
      rw [hre, hstep]

/-- лог от натурального: `Complex.log (N:ℂ) = (Real.log (N:ℝ) : ℂ)`. -/
lemma complex_log_natCast (N : ℕ) : Complex.log (N : ℂ) = (Real.log (N : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast N]
  exact (Complex.ofReal_log (by positivity : 0 ≤ (N : ℝ))).symm

/-- основной предел: частичные произведения → `z·e^{zγ}·Γ(z)`. -/
lemma tendsto_prod_range_psiProdTerm (hz : z ∈ U) :
    Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, psiProdTerm z j) atTop
      (𝓝 (z * cexp (z * gammaC) * Gamma z)) := by
  let c : ℕ → ℝ := fun N => (harmonic N : ℝ) - Real.log (N : ℝ)
  have hc : Tendsto c atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [c] using Real.tendsto_harmonic_sub_log
  have h1c : Tendsto (fun N : ℕ => (c N : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (continuous_ofReal.tendsto _).comp hc
  have h2 : Tendsto (fun N : ℕ => z * (c N : ℂ)) atTop
      (𝓝 (z * (Real.eulerMascheroniConstant : ℂ))) :=
    h1c.const_mul z
  have h3 : Tendsto (fun N : ℕ => cexp (z * (c N : ℂ)))
      atTop (𝓝 (cexp (z * gammaC))) := by
    simpa [gammaC, Function.comp_def] using (continuous_exp.tendsto _).comp h2
  have hGamma : Tendsto (fun N : ℕ => GammaSeq z N) atTop (𝓝 (Gamma z)) :=
    Complex.GammaSeq_tendsto_Gamma z
  have hmain : Tendsto (fun N : ℕ =>
      z * cexp (z * (c N : ℂ)) * GammaSeq z N) atTop
      (𝓝 (z * cexp (z * gammaC) * Gamma z)) := by
    simpa [mul_assoc] using (h3.mul hGamma).const_mul z
  -- переходим к форме с chHarmonic (совпадает на N ≥ 1)
  refine hmain.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  -- z·cexp(z·(c N : ℂ))·Γ_N = ∏_j psiProdTerm z j:
  have harg : z * (c N : ℂ) = z * (chHarmonic N - Complex.log (N : ℂ)) := by
    congr 1
    dsimp [c]
    rw [Complex.ofReal_sub, ← chHarmonic_eq_harmonic_real, ← complex_log_natCast]
  rw [harg, prod_range_psiProdTerm_eq_gammaSeq hz hN]

-- ============================================================
-- §3. лог-производная предела и ряд дигаммы
-- ============================================================

/-- точечное значение `tprod`: `∏' psiProdTerm · z = z·e^{zγ}·Γ(z)` на `U`. -/
lemma psiProdTerm_tprod_eq (hz : z ∈ U) :
    (∏' n : ℕ, psiProdTerm z n) = z * cexp (z * gammaC) * Gamma z := by
  have hhp := hasProdLocallyUniformlyOn_psiProdTerm.hasProd hz
  have hm : Multipliable (fun n : ℕ => psiProdTerm z n) := hhp.multipliable
  have h1 : Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, psiProdTerm z j) atTop
      (𝓝 (∏' n : ℕ, psiProdTerm z n)) := by
    exact (Multipliable.hasProd_iff_tendsto_nat hm).mp (hm.hasProd)
  have h2 := tendsto_prod_range_psiProdTerm hz
  exact tendsto_nhds_unique h1 h2

/-- произведение локально равномерно сходится к `w ↦ w·e^{wγ}·Γ(w)` на `U`. -/
lemma hasProdLocallyUniformlyOn_psiProdTerm_gamma :
    HasProdLocallyUniformlyOn (fun n : ℕ => fun w : ℂ => psiProdTerm w n)
      (fun w => w * cexp (w * gammaC) * Gamma w) U := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_U ?_
  intro K hKU hKc
  refine (multipliableUniformlyOn_psiProdTerm hKc hKU).hasProdUniformlyOn.congr_right ?_
  intro w hw
  exact psiProdTerm_tprod_eq (hKU hw)

/-- на `U` нет полюсов Γ: `z ≠ −m` для всех `m`. -/
lemma pole_free_of_U {z : ℂ} (hz : z ∈ U) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro hm
  have hzr : 0 < z.re := hz
  rw [hm] at hzr
  have hne : (-(m : ℂ)).re = -((m : ℕ) : ℝ) := by simp
  rw [hne] at hzr
  have hle : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (by exact_mod_cast (Nat.zero_le m))
  exact (not_lt_of_ge hle) hzr

/-- Γ не обращается в нуль на `U`. -/
lemma Gamma_ne_zero_of_U {z : ℂ} (hz : z ∈ U) : Gamma z ≠ 0 := by
  exact Complex.Gamma_ne_zero (pole_free_of_U hz)

/-- лог-производная частичных произведений стремится к лог-производной предела. -/
lemma tendsto_logDeriv_prod_range_psiProdTerm (hz : z ∈ U) :
    Tendsto (fun N : ℕ => logDeriv (fun w : ℂ ↦ ∏ j ∈ Finset.range N, psiProdTerm w j) z)
      atTop (𝓝 (logDeriv (fun w : ℂ ↦ w * cexp (w * gammaC) * Gamma w) z)) := by
  refine logDeriv_tendsto isOpen_U hz ?_ ?_ ?_
  · exact hasProdLocallyUniformlyOn_psiProdTerm_gamma.tendstoLocallyUniformlyOn_finsetRange
  · filter_upwards with N using differentiableOn_prod_range_psiProdTerm N
  · apply mul_ne_zero
    · apply mul_ne_zero
      · exact ne_zero_of_re_pos hz
      · exact Complex.exp_ne_zero _
    · exact Gamma_ne_zero_of_U hz
/-- лог-производная `w ↦ w·e^{wγ}·Γ(w)` равна `1/z + γ + ψ(z)`. -/
lemma logDeriv_gammaProduct (hz : z ∈ U) :
    logDeriv (fun w : ℂ ↦ w * cexp (w * gammaC) * Gamma w) z =
      1 / z + gammaC + digamma z := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hΓ0 : Gamma z ≠ 0 := Gamma_ne_zero_of_U hz
  -- Гамма-дифференцируемость: pole-free:
  have hdΓ' : DifferentiableAt ℂ (fun w : ℂ ↦ Gamma w) z := by
    exact Complex.differentiableAt_Gamma z (pole_free_of_U hz)
  -- разложение: g = (w ↦ w·e^{wγ}) * Γ:
  have hf0 : (fun w : ℂ ↦ w * cexp (w * gammaC)) z ≠ 0 := by
    exact mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hdf : DifferentiableAt ℂ (fun w : ℂ ↦ w * cexp (w * gammaC)) z := by
    apply DifferentiableAt.mul
    · fun_prop
    · change DifferentiableAt ℂ (cexp ∘ fun w : ℂ ↦ w * gammaC) z
      exact ((hasDerivAt_exp (z * gammaC)).differentiableAt).comp z (by fun_prop)
  have hmul1 := logDeriv_mul (x := z) (f := fun w : ℂ ↦ w * cexp (w * gammaC))
    (g := fun w : ℂ ↦ Gamma w) hf0 hΓ0 hdf hdΓ'
  -- лог-производная внутренней части:
  have hE : logDeriv (fun w : ℂ ↦ cexp (w * gammaC)) z = gammaC := by
    change logDeriv (cexp ∘ fun w : ℂ ↦ w * gammaC) z = gammaC
    rw [logDeriv_comp (f := cexp) (g := fun w : ℂ ↦ w * gammaC)
      ((hasDerivAt_exp (z * gammaC)).differentiableAt) (by fun_prop)]
    rw [logDeriv_exp]
    have hder : deriv (fun w : ℂ ↦ w * gammaC) z = gammaC := by
      rw [deriv_mul_const_field]
      simp
    rw [hder]
    simp
  have hfpart : logDeriv (fun w : ℂ ↦ w * cexp (w * gammaC)) z = 1 / z + gammaC := by
    change logDeriv ((fun w : ℂ ↦ w) * (fun w : ℂ ↦ cexp (w * gammaC))) z = 1 / z + gammaC
    have h0 : z ≠ 0 := hz0
    have h1 : cexp (z * gammaC) ≠ 0 := Complex.exp_ne_zero _
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w) z := by fun_prop
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (w * gammaC)) z := by
      change DifferentiableAt ℂ (cexp ∘ fun w : ℂ ↦ w * gammaC) z
      exact ((hasDerivAt_exp (z * gammaC)).differentiableAt).comp z (by fun_prop)
    rw [logDeriv_mul (x := z) (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ cexp (w * gammaC))
      h0 h1 hd1 hd2, hE]
    simp
  rw [show (fun w : ℂ ↦ w * cexp (w * gammaC) * Gamma w) =
      (fun w : ℂ ↦ w * cexp (w * gammaC)) * (fun w : ℂ ↦ Gamma w) by rfl, hmul1,
    hfpart]
  simp [digamma_def]

/-- частичные суммы членов ряда стремятся к `logDeriv` предела. -/
lemma tendsto_sum_psiSeriesTerm (hz : z ∈ U) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, psiSeriesTerm z j) atTop
      (𝓝 (logDeriv (fun w : ℂ ↦ w * cexp (w * gammaC) * Gamma w) z)) := by
  exact (tendsto_logDeriv_prod_range_psiProdTerm hz).congr' (Eventually.of_forall
    (fun N => logDeriv_prod_range_psiProdTerm hz N))

/-- суммируемость `c/(n+1)²`. -/
lemma summable_const_div_sq (c : ℝ) : Summable (fun n : ℕ => c / ((n : ℝ) + 1) ^ 2) := by
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    ((Real.summable_nat_pow_inv (p := 2)).2 (by norm_num : 1 < (2 : ℕ))).congr
      (fun n => by rw [one_div])
  have hshift : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2) := by
    exact (summable_nat_add_iff (k := 1) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).2 hbase
  have hc : Summable (fun n : ℕ => c * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2)) :=
    hshift.mul_left c
  have hc : Summable (fun n : ℕ => c * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2)) :=
    hshift.mul_left c
  refine hc.congr (fun n => ?_)
  rw [show (((n + 1 : ℕ) : ℝ)) = ((n : ℝ) + 1) by norm_num]
  rw [one_div]
  rfl

/-- абсолютная суммируемость членов ψ-ряда на `U`. -/
lemma summable_psiSeriesTerm (hz : z ∈ U) : Summable (psiSeriesTerm z) := by
  have hbd : ∀ n : ℕ, ‖psiSeriesTerm z n‖ ≤ ‖z‖ / ((n : ℝ) + 1) ^ 2 := by
    intro n
    rw [psiSeriesTerm_eq_div hz n]
    rw [norm_div, norm_mul]
    have hA : (n : ℝ) + 1 ≤ ‖((n : ℂ) + 1)‖ := by
      have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by
        rw [add_re, Complex.natCast_re]
        norm_num
      calc
        (n : ℝ) + 1 = ((n : ℂ) + 1).re := hre.symm
        _ ≤ |((n : ℂ) + 1).re| := le_abs_self _
        _ ≤ ‖((n : ℂ) + 1)‖ := abs_re_le_norm _
    have hAz : (n : ℝ) + 1 ≤ ‖((n : ℂ) + 1) + z‖ := by
      have hre : (((n : ℂ) + 1) + z).re = (n : ℝ) + 1 + z.re := by
        rw [add_re, add_re, Complex.natCast_re]
        norm_num
      calc
        (n : ℝ) + 1 ≤ (((n : ℂ) + 1) + z).re := by
          rw [hre]
          have hzr : 0 < z.re := hz
          nlinarith
        _ ≤ |(((n : ℂ) + 1) + z).re| := le_abs_self _
        _ ≤ ‖((n : ℂ) + 1) + z‖ := abs_re_le_norm _
    -- ‖z‖/(‖A‖·‖A+z‖) ≤ ‖z‖/(n+1)²:
    have hden' : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    apply div_le_div_of_nonneg_left (norm_nonneg z) hden'
    have hnpos : 0 ≤ (n : ℝ) + 1 := by positivity
    calc
      ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by ring
      _ ≤ ‖((n : ℂ) + 1)‖ * ((n : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_right hA hnpos
      _ ≤ ‖((n : ℂ) + 1)‖ * ‖((n : ℂ) + 1) + z‖ := by
        exact mul_le_mul_of_nonneg_left hAz (norm_nonneg _)
  have hsum := summable_const_div_sq ‖z‖
  exact hsum.of_nonneg_of_le (fun n => norm_nonneg _) hbd |>.of_norm
theorem digamma_series_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    digamma z = -gammaC - 1 / z + ∑' n : ℕ, psiSeriesTerm z n := by
  have hzU : z ∈ U := hz
  have htsum : (∑' n : ℕ, psiSeriesTerm z n) =
      1 / z + gammaC + digamma z := by
    have hs := summable_psiSeriesTerm hzU
    have ht : HasSum (psiSeriesTerm z)
        (logDeriv (fun w : ℂ ↦ w * cexp (w * gammaC) * Gamma w) z) := by
      exact (hs.hasSum_iff_tendsto_nat).2 (tendsto_sum_psiSeriesTerm hzU)
    have hval := ht.tsum_eq
    rw [logDeriv_gammaProduct hzU] at hval
    exact hval
  calc
    digamma z = (∑' n : ℕ, psiSeriesTerm z n) - gammaC - 1 / z := by rw [htsum]; ring
    _ = -gammaC - 1 / z + ∑' n : ℕ, psiSeriesTerm z n := by ring

/-- H2E-кирпич: `Σ[1/(k+1+a) − 1/(k+1)] = −ψ(a) − γ − 1/a` для `0 < a`. -/
theorem zetaDiffTail_digamma (a : ℝ) (ha0 : 0 < a) :
    (∑' k : ℕ, (1 / (((k : ℂ) + 1) + (a : ℂ)) - 1 / ((k : ℂ) + 1))) =
      -digamma (a : ℂ) - gammaC - 1 / (a : ℂ) := by
  have hz : 0 < ((a : ℂ).re) := by
    rw [Complex.ofReal_re]
    exact ha0
  have hmain := digamma_series_of_re_pos hz
  have hrew : (∑' k : ℕ, (1 / (((k : ℂ) + 1) + (a : ℂ)) - 1 / ((k : ℂ) + 1))) =
      -∑' k : ℕ, psiSeriesTerm (a : ℂ) k := by
    rw [← tsum_neg]
    apply tsum_congr
    intro k
    unfold psiSeriesTerm
    ring
  have hsum : (∑' k : ℕ, psiSeriesTerm (a : ℂ) k) = digamma (a : ℂ) + gammaC + 1 / (a : ℂ) := by
    rw [hmain]
    ring
  rw [hrew, hsum]
  ring

/-- **кирпич H2b закрыт**: `H2E.psiTailValue a` для `0 < a ≤ 1`. -/
theorem h2e_psi_closed {a : ℝ} (ha0 : 0 < a) (_ha1 : a ≤ 1) : H2E.psiTailValue a := by
  dsimp [H2E.psiTailValue, H2E.zetaDiffTail, H2E.gammaComplex]
  simpa [gammaC] using (zetaDiffTail_digamma a ha0)

end H2BPsi
