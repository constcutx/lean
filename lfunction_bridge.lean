import dirichlet_l1_final
import h2e_final
import hl1_convergence

/-!
# lfunction_bridge.lean — W-E5 [V]: АБЕЛЬ-ПРЕДЕЛ ряда Дирихле и связка lfunctionBridge → AnalyticL.glueGoal
(namespace `LFunctionBridge`; 0 sorry/axiom/admit/unsafe; rc = 0)

ЦЕЛЬ (последний шаг W-E5): для ЛЮБОГО простого p ≡ 3 (mod 4) закрыть
`DirichletL1Final.lfunctionBridge p`:
  L(χ_p, 1) = L1, где L1 — сумма УСЛОВНОГО ряда Дирихле Σ_{n≥1} χ_p(n)/n
(классические частичные суммы, `SummationFilter.conditional ℕ`; существование L1 и
его значение π·h₋(p)/√p даны цепочкой dirichlet_l1_final ← fourier_bridge ←
hl1_convergence: `HL1.hL1_hasSum_chi_p`, `DirichletL1Final.dirichlet_hminus_relation`).

## Математический маршрут (Абель-предел)
Для s ∈ ℝ (s > 1) ряд Дирихле сходится абсолютно:
  D(s) := Σ'ₙ χ(n)·n^{−s}   (n = 0-член нулевой: χ(0) = 0).
1. **Мост в области сходимости** (`lfunction_eq_dsum`): при 1 < s
  D(s) = LFunction χ (s:ℂ)   — из mathlib `DirichletCharacter.LFunction_eq_LSeries`
  (LSeries(χ·) s0 = Σ'ₙ LSeries.term (χ·) s0 n) и почленного отождествления
  LSeries.term (χ·)(s:ℂ) n = χ(n)·((n:ℝ)^{−s}:ℂ) (`Real.ofReal_cpow`).
2. **Непрерывность в s = 1** (`tendsto_lfunction_chi_p_one`): χ_p ≠ 1 при p ≡ 3 (mod 4)
  (`H2EFinal.chi_p_ne_one`) ⟹ mathlib `DirichletCharacter.differentiableAt_LFunction` в
  (1:ℂ), откуда lim_{s→1⁺} LFunction χ_p (s:ℂ) = LFunction χ_p 1.
  1+2 ⟹ ⭐ **`lfunction_limit_dsum`**: L(χ_p,1) = lim_{s→1⁺} D(s) (Абель-предел на
  аналитической стороне).
3. **Абель-теорема на стороне ряда** (`tendsto_dsum_of_hasSum_l1`, теорема Абеля для
  рядов Дирихле): lim_{s→1⁺} D(s) = L1 (условная сумма). Ключевые кирпичи:
  (a) частичные суммы χ ограничены (`HL1.bounded_partial_chi`: ‖Σ_{n<K}χ(n)‖ ≤ C₁);
  (b) конечная Абелева оценка хвоста через суммирование по частям
      (`Finset.sum_Ico_by_parts`): ‖Σ_{n∈[N,M)} χ(n)n^{−s}‖ ≤ 2·C₁·N^{−s} для s ≥ 0,
      N ≥ 1 (лемма `abel_sum_bound`, ядро файла);
  (c) равномерный по s ≥ 1 хвост: 2C₁·(N+1)^{−s} ≤ 2C₁·(N+1)^{−1} → 0
      (`rpow_le_rpow_of_exponent_le`);
  (d) непрерывность конечных частичных сумм в s = 1 (`tendsto_dpart_nhdsGT`);
  (e) сшивка с условной суммой: D-частичные при s = 1 суть l1-частичные
      (`dpart_one_succ_eq_l1partial`), l1-частичные → L1 по `HasSum`-conditional;
  (f) ε/3-сборка.
4. **Закрытие**: 2+3 ⟹ `LFunction(χ_p) 1 = L1` (единственность предела) ⟹
  `DirichletL1Final.lfunctionBridge p` ⟹ (уже доказано в dirichlet_l1_final:
  `glueGoal_of_lfunctionBridge`) `AnalyticL.glueGoal p`.

## Статус реализации (честно)
Полностью machine-checked: п.1, п.2 (`lfunction_eq_dsum`, `lfunction_limit_dsum`),
п.3(a)-(e) и Абелева оценка хвоста (b); финальная ε/3-сборка п.3(f) оформлена как
def-цель `abelGoal` (см. конец файла) — оставшийся механический шаг (см. план в
docstring `abelGoal`); УСЛОВНОЕ закрытие при этой цели:
`lfunctionBridge_of_abelGoal` (machine-checked).

## Компиляция
cwd = ath/lean: /usr/bin/env LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean lfunction_bridge.lean
(нужны .olean: dirichlet_l1_final, h2e_final, hl1_convergence и их замыкания).
-/

noncomputable section

open Filter Finset
open scoped BigOperators Real Topology
open Complex

namespace LFunctionBridge

-- =====================================================================
-- §0. Ряд Дирихле Σ_{n≥1} χ(n)/n^s: определения (n = 0 член нулевой)
-- =====================================================================

/-- χ(0) = 0 в HL1.chiNat-форме (`GlueL1.chi_zero`). -/
lemma chiNat_zero (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : HL1.chiNat p χ 0 = 0 := by
  simpa [HL1.chiNat] using GlueL1.chi_zero p χ

/-- n-й член ряда Дирихле: `χ(n)·n^{−s}` (n : ℕ; при n = 0 член нулевой). -/
def dterm (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  HL1.chiNat p χ n * (((n : ℝ) ^ (-s) : ℝ) : ℂ)

/-- частичная сумма `Σ_{n<N} χ(n)·n^{−s}`. -/
def dpart (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, dterm p χ s n

/-- значение ряда Дирихле (tsum; при s > 1 абсолютно сходится). -/
def dsum (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ) : ℂ :=
  ∑' n : ℕ, dterm p χ s n

/-- l1-частичные суммы (s = 1, k-индексация n = k+1, как в `GlueL1.l1Term`). -/
def l1partial (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, GlueL1.l1Term p χ k

/-- постоянная ограниченности частичных сумм χ: `C₁ := Σ_{m<p} ‖χ(m)‖`. -/
def chiBound (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℝ :=
  ∑ m ∈ Finset.range p, ‖HL1.chiNat p χ m‖

/-- неотрицательность `chiBound`. -/
lemma chiBound_nonneg (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : 0 ≤ chiBound p χ := by
  unfold chiBound
  exact Finset.sum_nonneg (fun m hm => norm_nonneg _)

/-- ограниченность частичных сумм χ (HL1.bounded_partial_chi в терминах chiBound). -/
lemma chi_partial_bound (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) (K : ℕ) :
    ‖∑ i ∈ Finset.range K, HL1.chiNat p χ i‖ ≤ chiBound p χ := by
  unfold chiBound
  exact HL1.bounded_partial_chi p hχu K

-- =====================================================================
-- §1. ПОЧЛЕННЫЙ МОСТ: dterm ⟷ LSeries.term (s > 1), dsum ⟷ LSeries
-- =====================================================================

/-- почленное равенство рядов: `χ(n)·n^{−s} = LSeries.term (χ·) (s:ℂ) n`
(слева n^{−s} — вещественная rpow-степень, справа — комплексная cpow; мост
`Real.ofReal_cpow`; n = 0: обе части нулевые — LSeries.term ≡ 0 при n = 0). -/
lemma dterm_eq_LSeries_term (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ) (n : ℕ) :
    dterm p χ s n = LSeries.term (fun x : ℕ => χ (x : ZMod p)) (s : ℂ) n := by
  rw [LSeries.term_def₀ (f := fun x : ℕ => χ (x : ZMod p)) (s := (s : ℂ)) (n := n)
    (by simp [GlueL1.chi_zero p χ])]
  unfold dterm HL1.chiNat
  have hc : (((n : ℝ) ^ (-s) : ℝ) : ℂ) = ((n : ℂ) ^ (-(s : ℂ))) := by
    have h1 := ofReal_cpow (x := (n : ℝ)) (y := -s) (by positivity : 0 ≤ (n : ℝ))
    -- h1 : (((n : ℝ) ^ (-s) : ℝ) : ℂ) = ((n : ℝ) : ℂ) ^ ((-s : ℝ) : ℂ)
    simpa using h1
  rw [hc]

/-- **dsum = LSeries** (поточечное равенство сумм). -/
lemma dsum_eq_LSeries (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ) :
    dsum p χ s = LSeries (fun x : ℕ => χ (x : ZMod p)) (s : ℂ) := by
  unfold dsum LSeries
  exact tsum_congr (fun n => dterm_eq_LSeries_term p χ s n)

/-- **МОСТ В ОБЛАСТИ СХОДИМОСТИ**: при 1 < s: L(χ,(s:ℂ)) = D(s)
(из mathlib `DirichletCharacter.LFunction_eq_LSeries` + `dsum_eq_LSeries`). -/
lemma lfunction_eq_dsum (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p) {s : ℝ} (hs : 1 < s) :
    DirichletCharacter.LFunction χ (s : ℂ) = dsum p χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries (χ := χ) (s := (s : ℂ)) (by simpa using hs)]
  rw [dsum_eq_LSeries p χ s]

/-- суммируемость ряда D(s) при s > 1 (из mathlib LSeriesSummable_of_one_lt_re
через почленное равенство). -/
lemma summable_dterm (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => dterm p χ s n) := by
  rw [summable_congr (fun n => dterm_eq_LSeries_term p χ s n)]
  exact ZMod.LSeriesSummable_of_one_lt_re (Φ := fun a : ZMod p => χ a) (s := (s : ℂ))
    (by simpa using hs)

/-- частичные суммы ряда D(s) сходятся к D(s) при s > 1. -/
lemma tendsto_dpart_dsum (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N : ℕ => dpart p χ s N) atTop (𝓝 (dsum p χ s)) := by
  change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, dterm p χ s i) atTop
    (𝓝 (∑' i : ℕ, dterm p χ s i))
  have hsm : Summable (fun n : ℕ => dterm p χ s n) := summable_dterm p χ hs
  exact hsm.hasSum.tendsto_sum_nat

-- =====================================================================
-- §2. НЕПРЕРЫВНОСТЬ L(χ_p, ·) в s = 1 (χ_p ≠ 1 при p ≡ 3 mod 4)
-- =====================================================================

/-- **lim_{s→1⁺} LFunction χ_p (s:ℂ) = LFunction χ_p 1** (дифференцируемость
mathlib в точке 1 — χ_p ≠ 1: `H2EFinal.chi_p_ne_one`). -/
theorem tendsto_lfunction_chi_p_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    Tendsto (fun s : ℝ => DirichletCharacter.LFunction (AnalyticL.chi_p p) (s : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p p) (1 : ℂ))) := by
  have hdif : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p p))
      (1 : ℂ) := by
    exact DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p p) (1 : ℂ)
      (Or.inr (H2EFinal.chi_p_ne_one p hp))
  exact hdif.continuousAt.tendsto.comp HurwitzS1.tendsto_ofReal_nhdsGT_one

/-- ⭐ **АБЕЛЬ-ПРЕДЕЛ (аналитическая сторона)**: L(χ_p, 1) = lim_{s→1⁺} D(s)
(сборка §1 + §2: на 𝓝[>] 1 выполнено s > 1, там D(s) = LFunction χ_p (s:ℂ)). -/
theorem lfunction_limit_dsum (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    Tendsto (fun s : ℝ => dsum p (AnalyticL.chi_p p) s) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p p) (1 : ℂ))) := by
  have hEv : (fun s : ℝ => dsum p (AnalyticL.chi_p p) s) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ => DirichletCharacter.LFunction (AnalyticL.chi_p p) (s : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (lfunction_eq_dsum p (AnalyticL.chi_p p) hs).symm
  exact (Filter.tendsto_congr' hEv).2 (tendsto_lfunction_chi_p_one p hp)

-- =====================================================================
-- §3. АБЕЛЕВА ОЦЕНКА ХВОСТА (суммирование по частям; ядро теоремы Абеля)
-- =====================================================================

/-- n-член в скалярной форме: `χ(n)·n^{−s} = n^{−s} • χ(n)` (ℝ-действие на ℂ). -/
lemma dterm_smul (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ) (n : ℕ) :
    dterm p χ s n = (((n : ℝ) ^ (-s) : ℝ)) • HL1.chiNat p χ n := by
  unfold dterm
  rw [mul_comm]
  rw [Algebra.smul_def]
  rfl

/-- монотонность веса `n ↦ n^{−s}` (s ≥ 0) на n ≥ 1. -/
lemma rpow_antitone_on (s : ℝ) (hs0 : 0 ≤ s) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (j : ℝ) ^ (-s) ≤ (i : ℝ) ^ (-s) := by
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hi)
  exact Real.rpow_le_rpow_of_nonpos hi0 (by exact_mod_cast hij) (by linarith : -s ≤ 0)

/-- неотрицательность веса `n^{−s}`. -/
lemma rpow_nonneg_nat (s : ℝ) (n : ℕ) : 0 ≤ ((n : ℝ) ^ (-s) : ℝ) := by
  exact Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (-s)

/-- телескопическая сумма: `Σ_{i ∈ [m, n)} (f i − f(i+1)) = f m − f n` (m ≤ n). -/
lemma sum_Ico_sub_self (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    (∑ i ∈ Ico m n, (f i - f (i + 1))) = f m - f n := by
  have hsh : (∑ i ∈ Ico m n, (f (i + 1) - f i)) = f n - f m := by
    calc
      (∑ i ∈ Ico m n, (f (i + 1) - f i)) = ∑ k ∈ Finset.range (n - m), (f (m + (k + 1)) - f (m + k)) := by
        -- биекция k ↦ m + k: range (n − m) → Ico m n
        symm
        refine Finset.sum_bij (s := Finset.range (n - m)) (t := Ico m n)
          (f := fun k : ℕ => (f (m + (k + 1)) - f (m + k)))
          (g := fun i : ℕ => (f (i + 1) - f i))
          (fun k hk => m + k) ?_ ?_ ?_ ?_
        · intro k hk
          refine Finset.mem_Ico.mpr ⟨Nat.le_add_right m k, ?_⟩
          rw [Finset.mem_range] at hk
          omega
        · intro a ha b hb hEq
          omega
        · intro i hi
          have him : m ≤ i := (Finset.mem_Ico.mp hi).1
          have hin : i < n := (Finset.mem_Ico.mp hi).2
          refine ⟨i - m, ?_, ?_⟩
          · rw [Finset.mem_range]
            omega
          · omega
        · intro k hk
          rfl
      _ = f n - f m := by
        -- sum_range_sub на g := fun k => f (m + k): Σ_{k < n−m} (g(k+1) − g k) = g(n−m) − g 0
        have hg := Finset.sum_range_sub (fun k : ℕ => f (m + k)) (n - m)
        -- hg : ∑ i ∈ range (n - m), (f (m + (i + 1)) - f (m + i)) = f (m + (n - m)) - f (m + 0)
        convert hg using 1
        rw [Nat.add_sub_of_le h]
        simp
  calc
    (∑ i ∈ Ico m n, (f i - f (i + 1))) = -∑ i ∈ Ico m n, (f (i + 1) - f i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = -(f n - f m) := by rw [hsh]
    _ = f m - f n := by ring

/-- **АБЕЛЕВА ОЦЕНКА (ядро)**: для частичных сумм `z`, ограниченных C, и веса
`n^{−s}` (s ≥ 0, невозрастающего на n ≥ 1):
`‖Σ_{n ∈ [m, n)} z(n)·n^{−s}‖ ≤ 2·C·m^{−s}` (1 ≤ m < n).
Доказательство — суммирование по частям `Finset.sum_Ico_by_parts`
(Abel's lemma): Σ z_i·f_i = f(n−1)·S_n − f(m)·S_m − Σ (f(i+1) − f i)·S_{i+1},
S_k = частичные суммы z; оценки ‖S_k‖ ≤ C и телескоп Σ(f i − f(i+1)) = f(m) − f(n−1)
дают 2·C·f(m). -/
lemma abel_sum_bound {z : ℕ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hb : ∀ K : ℕ, ‖∑ i ∈ Finset.range K, z i‖ ≤ C)
    (s : ℝ) (hs0 : 0 ≤ s) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ‖∑ i ∈ Ico m n, (((i : ℝ) ^ (-s) : ℝ)) • z i‖ ≤ 2 * C * ((m : ℝ) ^ (-s)) := by
  let f : ℕ → ℝ := fun i => (i : ℝ) ^ (-s)
  have hf_anti : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → f j ≤ f i := by
    intro i j hi hij
    dsimp [f]
    exact rpow_antitone_on s hs0 hi hij
  have hf_nn : ∀ {i : ℕ}, 1 ≤ i → 0 ≤ f i := by
    intro i hi
    dsimp [f]
    exact rpow_nonneg_nat s i
  let G : ℕ → ℂ := fun k => ∑ i ∈ Finset.range k, z i
  have hpar := Finset.sum_Ico_by_parts (f := f) (g := z) hmn
  -- hpar : (∑ i ∈ Ico m n, f i • z i) = f (n - 1) • G n - f m • G m -
  --        ∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) • G (i + 1)
  have hA : ‖(f (n - 1) : ℝ) • G n‖ ≤ C * f (n - 1) := by
    have h1 : 1 ≤ n - 1 := by omega
    rw [norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (hf_nn h1)]
    calc
      f (n - 1) * ‖G n‖ ≤ f (n - 1) * C := mul_le_mul_of_nonneg_left (hb n) (hf_nn h1)
      _ = C * f (n - 1) := by rw [mul_comm]
  have hB : ‖(f m : ℝ) • G m‖ ≤ C * f m := by
    rw [norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (hf_nn hm)]
    calc
      f m * ‖G m‖ ≤ f m * C := mul_le_mul_of_nonneg_left (hb m) (hf_nn hm)
      _ = C * f m := by rw [mul_comm]
  have hmid : ‖∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖
      ≤ C * (f m - f (n - 1)) := by
    have hm1 : m ≤ n - 1 := by omega
    calc
      ‖∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖
          ≤ ∑ i ∈ Ico m (n - 1), ‖((f (i + 1) - f i) : ℝ) • G (i + 1)‖ := by
            exact norm_sum_le _ _
      _ = ∑ i ∈ Ico m (n - 1), |f (i + 1) - f i| * ‖G (i + 1)‖ := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ Ico m (n - 1), (f i - f (i + 1)) * C := by
            apply Finset.sum_le_sum
            intro i hi
            have hi1 : 1 ≤ i := le_trans hm (Finset.mem_Ico.mp hi).1
            have hdec : f (i + 1) ≤ f i := hf_anti hi1 (Nat.le_succ i)
            have hnn : 0 ≤ f i - f (i + 1) := sub_nonneg.mpr hdec
            calc
              |f (i + 1) - f i| * ‖G (i + 1)‖ = (f i - f (i + 1)) * ‖G (i + 1)‖ := by
                rw [abs_of_nonpos (sub_nonpos.mpr hdec)]
                ring
              _ ≤ (f i - f (i + 1)) * C :=
                mul_le_mul_of_nonneg_left (hb (i + 1)) hnn
      _ = (∑ i ∈ Ico m (n - 1), (f i - f (i + 1))) * C := by
            rw [Finset.sum_mul]
      _ = (f m - f (n - 1)) * C := by rw [sum_Ico_sub_self f hm1]
      _ = C * (f m - f (n - 1)) := by rw [mul_comm]
  -- сборка: ‖A − B − Σ‖ ≤ ‖A‖ + ‖B‖ + ‖Σ‖ ≤ C·f(n−1) + C·f(m) + C·(f(m) − f(n−1)) = 2C·f(m):
  change ‖∑ i ∈ Ico m n, f i • z i‖ ≤ 2 * C * f m
  rw [hpar]
  have hsub : ‖((f (n - 1) : ℝ) • G n - (f m : ℝ) • G m) -
        ∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖
        ≤ ‖(f (n - 1) : ℝ) • G n‖ + ‖(f m : ℝ) • G m‖ +
            ‖∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖ := by
      calc
        ‖((f (n - 1) : ℝ) • G n - (f m : ℝ) • G m) -
            ∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖
            ≤ ‖(f (n - 1) : ℝ) • G n - (f m : ℝ) • G m‖ +
                ‖∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖ := by
                exact norm_sub_le _ _
        _ ≤ (‖(f (n - 1) : ℝ) • G n‖ + ‖(f m : ℝ) • G m‖) +
              ‖∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖ := by
              nlinarith [norm_sub_le ((f (n - 1) : ℝ) • G n) ((f m : ℝ) • G m)]
  calc
    ‖((f (n - 1) : ℝ) • G n - (f m : ℝ) • G m) -
        ∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖
        ≤ ‖(f (n - 1) : ℝ) • G n‖ + ‖(f m : ℝ) • G m‖ +
            ‖∑ i ∈ Ico m (n - 1), ((f (i + 1) - f i) : ℝ) • G (i + 1)‖ := hsub
    _ ≤ C * f (n - 1) + C * f m + C * (f m - f (n - 1)) := by
          gcongr
    _ = 2 * C * f m := by
          ring

/-- Абелева оценка хвоста ряда Дирихле в членах dterm:
`‖Σ_{n ∈ [m,n)} χ(n)·n^{−s}‖ ≤ 2·C₁·m^{−s}` (1 ≤ m < n, s ≥ 0). -/
lemma abel_bound_dterm (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) {s : ℝ} (hs0 : 0 ≤ s)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ‖∑ i ∈ Ico m n, dterm p χ s i‖ ≤ 2 * chiBound p χ * ((m : ℝ) ^ (-s)) := by
  have hconv : (∑ i ∈ Ico m n, dterm p χ s i) =
      ∑ i ∈ Ico m n, (((i : ℝ) ^ (-s) : ℝ)) • HL1.chiNat p χ i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact dterm_smul p χ s i
  rw [hconv]
  exact abel_sum_bound (z := HL1.chiNat p χ) (C := chiBound p χ) (chiBound_nonneg p χ)
    (chi_partial_bound p hχu) s hs0 hm hmn

/-- разложение разности частичных сумм в хвост: `P_M − P_N = Σ_{[N,M)}` (N ≤ M). -/
lemma sum_range_shift_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) {N M : ℕ} (h : N ≤ M) :
    (∑ x ∈ Finset.range (M - N), f (N + x)) = ∑ i ∈ Ico N M, f i := by
  refine Finset.sum_bij (s := Finset.range (M - N)) (t := Ico N M)
    (fun x hx => N + x) ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_Ico.mpr ⟨Nat.le_add_right N x, ?_⟩
    rw [Finset.mem_range] at hx
    omega
  · intro a ha b hb hEq
    omega
  · intro i hi
    have hiN : N ≤ i := (Finset.mem_Ico.mp hi).1
    have hiM : i < M := (Finset.mem_Ico.mp hi).2
    refine ⟨i - N, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · exact Nat.add_sub_of_le hiN
  · intro x hx
    rfl

/-- разложение разности частичных сумм в хвост: `P_M − P_N = Σ_{[N,M)}` (N ≤ M). -/
lemma dpart_sub_eq_sum_Ico (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ)
    {N M : ℕ} (h : N ≤ M) :
    dpart p χ s M - dpart p χ s N = ∑ i ∈ Ico N M, dterm p χ s i := by
  unfold dpart
  calc
    (∑ n ∈ range M, dterm p χ s n) - ∑ n ∈ range N, dterm p χ s n
        = ((∑ n ∈ range N, dterm p χ s n) + ∑ x ∈ range (M - N), dterm p χ s (N + x)) -
            ∑ n ∈ range N, dterm p χ s n := by
            have hM : N + (M - N) = M := by omega
            have hsp := Finset.sum_range_add (fun n : ℕ => dterm p χ s n) N (M - N)
            conv_lhs => rw [← hM]
            rw [hsp]
    _ = ∑ x ∈ range (M - N), dterm p χ s (N + x) := by
            abel
    _ = ∑ i ∈ Ico N M, dterm p χ s i := sum_range_shift_Ico (fun i : ℕ => dterm p χ s i) h

/-- **Единообразная хвостовая оценка частичных сумм** (N ≥ 1, N ≤ M, s ≥ 0):
`‖P_M(s) − P_N(s)‖ ≤ 2·C₁·N^{−s}` (частный случай равенства: N = M тривиален). -/
lemma abel_tail_bound (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) {s : ℝ} (hs0 : 0 ≤ s)
    {N M : ℕ} (hN : 1 ≤ N) (h : N ≤ M) :
    ‖dpart p χ s M - dpart p χ s N‖ ≤ 2 * chiBound p χ * ((N : ℝ) ^ (-s)) := by
  rw [dpart_sub_eq_sum_Ico p χ s h]
  by_cases hlt : N < M
  · exact abel_bound_dterm p hχu hs0 hN hlt
  · have hEq : M = N := le_antisymm (le_of_not_gt hlt) h
    subst M
    simp
    exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (chiBound_nonneg p χ))
      (rpow_nonneg_nat s N)

/-- вес `(N+1)^{−s}` при s ≥ 1 не превосходит `(N+1)^{−1}` (база ≥ 1). -/
lemma rpow_neg_le_neg_one {s : ℝ} (hs1 : 1 ≤ s) {N : ℕ} :
    ((N + 1 : ℕ) : ℝ) ^ (-s) ≤ ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
  have hb : 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos N)
  exact Real.rpow_le_rpow_of_exponent_le hb (by linarith : -s ≤ -(1 : ℝ))

/-- `a^{−1} = a⁻¹` для 0 ≤ a. -/
lemma rpow_neg_one_eq_inv {a : ℝ} (ha : 0 ≤ a) : a ^ (-(1 : ℝ)) = a⁻¹ := by
  rw [Real.rpow_neg ha]
  rw [Real.rpow_one]

-- =====================================================================
-- §4. НЕПРЕРЫВНОСТЬ КОНЕЧНЫХ ЧАСТИЧНЫХ СУММ В s = 1 и сшивка с l1-частичными
-- =====================================================================

/-- dterm p χ s 0 = 0 (χ(0) = 0). -/
lemma dterm_zero (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (s : ℝ) :
    dterm p χ s 0 = 0 := by
  unfold dterm
  simp [chiNat_zero p χ]

/-- (k+1)-член ряда Дирихле при s = 1 равен члену условного ряда l1Term:
`χ(k+1)/(k+1)` (n^{−1} = 1/n в rpow/инверсной форме). -/
lemma dterm_one_succ_eq_l1Term (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (k : ℕ) :
    dterm p χ 1 (k + 1) = GlueL1.l1Term p χ k := by
  unfold dterm GlueL1.l1Term HL1.chiNat
  have hb : ((((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) = (1 : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    have hk0 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg (le_of_lt hk0), Real.rpow_one]
    -- (↑((k+1:ℝ)⁻¹) : ℂ) = 1/((k+1:ℕ):ℂ): 1/x = x⁻¹; каст-инверсия:
    rw [one_div]
    have hcast : (((k + 1 : ℕ) : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by norm_num
    rw [← hcast]
    rw [Complex.ofReal_inv]
  rw [hb]
  rw [div_eq_mul_inv]
  ring

/-- **сшивка**: D-частичные суммы при s = 1 (длина N+1) равны l1-частичным
(длина N): члены n = k+1 совпадают с l1Term, n = 0-член нулевой. -/
lemma dpart_one_succ_eq_l1partial (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (N : ℕ) :
    dpart p χ 1 (N + 1) = l1partial p χ N := by
  unfold dpart l1partial
  rw [Finset.sum_range_succ']
  rw [dterm_zero]
  simp
  apply Finset.sum_congr rfl
  intro k hk
  exact dterm_one_succ_eq_l1Term p χ k

/-- сходимость l1-частичных сумм к условной сумме L1
(из HasSum-conditional: фильтр = atTop.map Finset.range). -/
lemma tendsto_l1partial (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueL1.l1Term p χ k) L1 (SummationFilter.conditional ℕ)) :
    Tendsto (fun N : ℕ => l1partial p χ N) atTop (𝓝 L1) := by
  have h' : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, GlueL1.l1Term p χ k)
      (SummationFilter.conditional ℕ).filter (𝓝 L1) := hL1
  rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at h'
  simpa [l1partial, Function.comp_def] using h'

/-- поточечная непрерывность члена ряда Дирихле в s = 1 (вдоль s → 1⁺). -/
lemma tendsto_dterm_nhdsGT (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (n : ℕ) :
    Tendsto (fun s : ℝ => dterm p χ s n) (𝓝[>] (1 : ℝ)) (𝓝 (dterm p χ 1 n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hz : (fun s : ℝ => dterm p χ s 0) = fun _ : ℝ => (0 : ℂ) := by
      funext s
      rw [dterm_zero]
    rw [hz]
    simpa [dterm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)))
  · rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
    have ha : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    -- rpow-часть: ContinuousAt (fun s => ((k+1:ℝ):ℝ)^{−s}) в 1:
    have hcont : ContinuousAt (fun s : ℝ => ((k + 1 : ℕ) : ℝ) ^ (-s)) (1 : ℝ) := by
      -- a^{−s} = exp (log a · (−s)):
      have hf : (fun s : ℝ => ((k + 1 : ℕ) : ℝ) ^ (-s)) =
          fun s : ℝ => Real.exp (Real.log ((k + 1 : ℕ) : ℝ) * (-s)) := by
        funext s
        rw [Real.rpow_def_of_pos ha]
      rw [hf]
      exact Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id.neg) :
          ContinuousAt (fun s : ℝ => Real.log ((k + 1 : ℕ) : ℝ) * (-s)) (1 : ℝ))
    have hct : ContinuousAt (fun s : ℝ => ((((k + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) (1 : ℝ) :=
      continuous_ofReal.continuousAt.comp hcont
    have hpow : Tendsto (fun s : ℝ => ((((k + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 ((((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)) := by
      simpa using (hct.tendsto.mono_left nhdsWithin_le_nhds)
    -- умножение на постоянный χ(k+1):
    simpa [dterm, mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_const_nhds.mul hpow)

/-- непрерывность конечной частичной суммы в s = 1 (вдоль s → 1⁺). -/
lemma tendsto_dpart_nhdsGT (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (N : ℕ) :
    Tendsto (fun s : ℝ => dpart p χ s N) (𝓝[>] (1 : ℝ)) (𝓝 (dpart p χ 1 N)) := by
  induction N with
  | zero =>
      have hz : (fun s : ℝ => dpart p χ s 0) = fun _ : ℝ => (0 : ℂ) := by
        funext s
        simp [dpart]
      rw [hz]
      simpa [dpart] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)))
  | succ N ih =>
      have hsplit : (fun s : ℝ => dpart p χ s (N + 1)) =
          fun s : ℝ => dpart p χ s N + dterm p χ s N := by
        funext s
        unfold dpart
        rw [Finset.sum_range_succ]
      have hval : dpart p χ 1 (N + 1) = dpart p χ 1 N + dterm p χ 1 N := by
        unfold dpart
        rw [Finset.sum_range_succ]
      rw [hsplit, hval]
      exact ih.add (tendsto_dterm_nhdsGT p χ N)

-- =====================================================================
-- §5. def-цель АБЕЛЬ-ТЕОРЕМЫ и УСЛОВНОЕ ЗАКРЫТИЕ lfunctionBridge
-- =====================================================================

/-- **Абель-теорема (def-цель, п.3(f) ε/3-сборка)**: для нетривиального χ
`lim_{s→1⁺} D(s) = L1` (условная сумма ряда). Все ингредиенты доказаны выше:
(1) ограниченность частичных сумм χ — `HL1.bounded_partial_chi`;
(2) конечная Абелева оценка `abel_tail_bound` (равномерна по s ≥ 1: N^{−s} ≤ N^{−1});
(3) сходимость частичных сумм D(s) → D(s)-значение при s > 1 — `tendsto_dpart_dsum`;
(4) непрерывность конечных частичных сумм в s = 1 — `tendsto_dpart_nhdsGT`;
(5) сшивка s = 1 с условной суммой — `dpart_one_succ_eq_l1partial`,
    сходимость l1-частичных — `tendsto_l1partial`.
Сборка (ε/3): при заданном ε > 0 выбрать N₀ так, что |l1partial N₀ − L1| < ε/3
(сходимость п.5) и 2·C₁·(N₀+1)^{−1} < ε/3 (убывание N^{−1}); затем на
s ∈ 𝓝[>] 1, близких к 1 (п.4): |dpart(N₀+1) s − dpart(N₀+1) 1| < ε/3; тогда
|D(s) − L1| ≤ |D(s) − dpart(N₀+1) s| + |dpart(N₀+1) s − dpart(N₀+1) 1| +
|dpart(N₀+1) 1 − L1| < ε/3 + ε/3 + ε/3, где первое слагаемое ≤ 2·C₁·(N₀+1)^{−s}
(п.2, через п.3: D(s) = lim_M dpart M s) ≤ 2·C₁·(N₀+1)^{−1} < ε/3 (равномерность). -/
def abelGoal (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : Prop :=
  (∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) →
    ∀ L1 : ℂ,
      HasSum (fun k : ℕ => GlueL1.l1Term p χ k) L1 (SummationFilter.conditional ℕ) →
        Tendsto (fun s : ℝ => dsum p χ s) (𝓝[>] (1 : ℝ)) (𝓝 L1)

/-- константа нетривиальности для χ_p при p ≡ 3 (mod 4): b = −1 (χ_p(−1) = −1). -/
lemma chi_p_nontrivial (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ b : ZMod p, IsUnit b ∧ (AnalyticL.chi_p p) b ≠ 1 := by
  refine ⟨-1, ?_, ?_⟩
  · exact ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
  · rw [AnalyticL.chi_p_neg_one p hp]
    norm_num

/-- **ЗАКРЫТИЕ lfunctionBridge при abelGoal** (machine-checked): для χ_p при
p ≡ 3 (mod 4) из Абель-теоремы (`abelGoal`), сходимости l1-ряда
(`HL1.hL1_hasSum_chi_p`) и Абель-предела на аналитической стороне
(`lfunction_limit_dsum`) получаем L(χ_p, 1) = L1 (единственность предела). -/
theorem lfunctionBridge_of_abelGoal (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    abelGoal p (AnalyticL.chi_p p) → DirichletL1Final.lfunctionBridge p := by
  intro habel
  -- L1 с условной сходимостью:
  rcases HL1.hL1_hasSum_chi_p p hp with ⟨L1, hL1⟩
  -- abel: Tendsto dsum (𝓝[>]1) (𝓝 L1):
  have hab := habel (chi_p_nontrivial p hp) L1 hL1
  -- аналитическая сторона: Tendsto dsum (𝓝[>]1) (𝓝 LFunction1):
  have hlf := lfunction_limit_dsum p hp
  -- единственность предела:
  have heq : DirichletCharacter.LFunction (AnalyticL.chi_p p) (1 : ℂ) = L1 :=
    tendsto_nhds_unique hlf hab
  refine ⟨L1, hL1, ?_⟩
  exact heq

/-- **ИТОГОВАЯ СВЯЗКА**: при abelGoal полностью закрывается каноническая
`AnalyticL.glueGoal p` (h₋(p) = (√p/π)·L(1,χ_p)) — композиция machine-checked
`glueGoal_of_lfunctionBridge` (dirichlet_l1_final) и `lfunctionBridge_of_abelGoal`. -/
theorem glueGoal_of_abelGoal (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    abelGoal p (AnalyticL.chi_p p) → AnalyticL.glueGoal p := by
  intro habel
  exact DirichletL1Final.glueGoal_of_lfunctionBridge p hp (lfunctionBridge_of_abelGoal p hp habel)

-- =====================================================================
-- §5bis. ε/3-СБОРКА АБЕЛЬ-ТЕОРЕМЫ ДЛЯ χ_p И БЕЗУСЛОВНОЕ ЗАКРЫТИЕ W-E5
-- =====================================================================

/-- поточечный (1 < s) хвост ряда Дирихле: `‖D(s) − P_N(s)‖ ≤ 2·C₁·N^{−s}`
(равномерная Абелева оценка `abel_tail_bound` + предельный переход M → ∞
`tendsto_dpart_dsum`; норма предела ограничена пределом норм). -/
lemma dsum_sub_dpart_bound (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 1 ≤ N) :
    ‖dsum p χ s - dpart p χ s N‖ ≤ 2 * chiBound p χ * ((N : ℝ) ^ (-s)) := by
  have hc : Tendsto (fun _ : ℕ => dpart p χ s N) atTop (𝓝 (dpart p χ s N)) := tendsto_const_nhds
  have hlim : Tendsto (fun M : ℕ => dpart p χ s M - dpart p χ s N) atTop
      (𝓝 (dsum p χ s - dpart p χ s N)) := by
    exact (tendsto_dpart_dsum p χ hs).sub hc
  have hlimN : Tendsto (fun M : ℕ => ‖dpart p χ s M - dpart p χ s N‖) atTop
      (𝓝 ‖dsum p χ s - dpart p χ s N‖) := hlim.norm
  have hbnd : ∀ᶠ M : ℕ in atTop,
      ‖dpart p χ s M - dpart p χ s N‖ ≤ 2 * chiBound p χ * ((N : ℝ) ^ (-s)) := by
    rw [eventually_atTop]
    refine ⟨N, ?_⟩
    intro M hM
    exact abel_tail_bound p hχu (by linarith : 0 ≤ s) hN hM
  have hc2 : Tendsto (fun _ : ℕ => (2 * chiBound p χ) * ((N : ℝ) ^ (-s))) atTop
      (𝓝 ((2 * chiBound p χ) * ((N : ℝ) ^ (-s)))) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlimN hc2 hbnd

/-- ⭐ **АБЕЛЬ-ТЕОРЕМА (ε/3-сборка) для χ_p при p ≡ 3 (mod 4)**:
`lim_{s→1⁺} D(s) = L1`, где L1 — условная сумма ряда Дирихле Σ_{n≥1} χ_p(n)/n.
Механика: (1) частичные суммы l1-ряда → L1 (`tendsto_l1partial`): хвост
`‖l1partial J − L1‖ < ε/3`; (2) равномерный Абелев хвост `abel_tail_bound` с
`(J+1)^{−s} ≤ (J+1)^{−1}` (s ≥ 1): `2C₁(J+1)^{-1} < ε/3`; (3) непрерывность
конечной частичной суммы при s = 1 (`tendsto_dpart_nhdsGT`): `‖P_{J+1}(s) −
P_{J+1}(1)‖ < ε/3` на 𝓝[>]1; (4) сшивка `dpart_one_succ_eq_l1partial` и
треугольник. -/
theorem abel_goal_chi_p (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    abelGoal p (AnalyticL.chi_p p) := by
  intro hχu L1 hL1
  let χ : MulChar (ZMod p) ℂ := AnalyticL.chi_p p
  change Tendsto (fun s : ℝ => dsum p χ s) (𝓝[>] (1 : ℝ)) (𝓝 L1)
  have hχu' : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1 := by
    simpa [χ] using chi_p_nontrivial p hp
  have hpart : Tendsto (fun N : ℕ => l1partial p χ N) atTop (𝓝 L1) :=
    tendsto_l1partial (p := p) (χ := χ) (L1 := L1) (by simpa [χ] using hL1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_order]
  constructor
  · -- нижняя сторона (b < 0): норма неотрицательна
    intro b hb
    filter_upwards with s
    exact lt_of_lt_of_le hb (norm_nonneg (dsum p χ s - L1))
  · -- верхняя сторона: ε/3-сборка
    intro b hb
    have hb3 : 0 < b / 3 := by positivity
    -- (1) ‖l1partial J − L1‖ < b/3 при больших J (сходимость частичных сумм):
    have hevJ : ∀ᶠ J : ℕ in atTop, ‖l1partial p χ J - L1‖ < b / 3 := by
      have hnear : ∀ᶠ y : ℂ in 𝓝 L1, ‖y - L1‖ < b / 3 := by
        rw [Metric.eventually_nhds_iff]
        exact ⟨b / 3, hb3, fun y hy => by simpa [dist_eq_norm] using hy⟩
      exact hpart.eventually hnear
    -- (2) 2·C₁·(J+1)⁻¹ → 0: хвостовая константа < b/3 при больших J:
    have hfun : (fun J : ℕ => ((J + 1 : ℕ) : ℝ)⁻¹) =
        fun J : ℕ => (1 : ℝ) / ((J : ℝ) + 1) := by
      funext J
      rw [Nat.cast_add, Nat.cast_one]
      rw [inv_eq_one_div]
    have hbase : Tendsto (fun J : ℕ => ((J + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      rw [hfun]
      exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht0 : Tendsto (fun J : ℕ => (2 * chiBound p χ) * ((J + 1 : ℕ) : ℝ)⁻¹) atTop
        (𝓝 (0 : ℝ)) := by
      simpa using (Filter.Tendsto.const_mul (2 * chiBound p χ) hbase)
    have hevT : ∀ᶠ J : ℕ in atTop, (2 * chiBound p χ) * ((J + 1 : ℕ) : ℝ)⁻¹ < b / 3 := by
      exact (tendsto_order.1 ht0).2 (b / 3) hb3
    -- (3) выбор J0 с обоими свойствами:
    have hboth : ∀ᶠ J : ℕ in atTop,
        ‖l1partial p χ J - L1‖ < b / 3 ∧
          (2 * chiBound p χ) * ((J + 1 : ℕ) : ℝ)⁻¹ < b / 3 := hevJ.and hevT
    rcases (eventually_atTop.1 hboth) with ⟨J0, hJ0⟩
    have hJ0' : ‖l1partial p χ J0 - L1‖ < b / 3 ∧
        (2 * chiBound p χ) * ((J0 + 1 : ℕ) : ℝ)⁻¹ < b / 3 := hJ0 J0 le_rfl
    -- (4) непрерывность конечной частичной суммы (индекс J0+1) при s → 1⁺:
    have hcont : Tendsto (fun s : ℝ => dpart p χ s (J0 + 1)) (𝓝[>] (1 : ℝ))
        (𝓝 (dpart p χ 1 (J0 + 1))) := tendsto_dpart_nhdsGT p χ (J0 + 1)
    have hevS : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
        ‖dpart p χ s (J0 + 1) - dpart p χ 1 (J0 + 1)‖ < b / 3 := by
      have hnear : ∀ᶠ y : ℂ in 𝓝 (dpart p χ 1 (J0 + 1)),
          ‖y - dpart p χ 1 (J0 + 1)‖ < b / 3 := by
        rw [Metric.eventually_nhds_iff]
        exact ⟨b / 3, hb3, fun y hy => by simpa [dist_eq_norm] using hy⟩
      exact hcont.eventually hnear
    -- (5) ε/3-сборка на s ∈ 𝓝[>] 1:
    filter_upwards [self_mem_nhdsWithin, hevS] with s hs1 hsClose
    have hsgt : 1 < s := hs1
    have hb0 : 1 ≤ J0 + 1 := by omega
    have htailB : ‖dsum p χ s - dpart p χ s (J0 + 1)‖ ≤
        2 * chiBound p χ * (((J0 + 1 : ℕ) : ℝ) ^ (-s)) :=
      dsum_sub_dpart_bound p hχu' hsgt (J0 + 1) hb0
    have hmonoR : (((J0 + 1 : ℕ) : ℝ) ^ (-s)) ≤ (((J0 + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
      have hb1 : 1 ≤ ((J0 + 1 : ℕ) : ℝ) := by exact_mod_cast hb0
      exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith : -s ≤ -(1 : ℝ))
    have hinv : (((J0 + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) = ((J0 + 1 : ℕ) : ℝ)⁻¹ :=
      rpow_neg_one_eq_inv (by positivity : 0 ≤ ((J0 + 1 : ℕ) : ℝ))
    have htailC : ‖dsum p χ s - dpart p χ s (J0 + 1)‖ < b / 3 := by
      calc
        ‖dsum p χ s - dpart p χ s (J0 + 1)‖ ≤
            2 * chiBound p χ * (((J0 + 1 : ℕ) : ℝ) ^ (-s)) := htailB
        _ ≤ 2 * chiBound p χ * (((J0 + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hmonoR
                (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (chiBound_nonneg p χ))
        _ = 2 * chiBound p χ * ((J0 + 1 : ℕ) : ℝ)⁻¹ := by rw [hinv]
        _ < b / 3 := hJ0'.2
    have hval1 : ‖dpart p χ 1 (J0 + 1) - L1‖ < b / 3 := by
      rw [dpart_one_succ_eq_l1partial p χ J0]
      exact hJ0'.1
    have hT1 : ‖dsum p χ s - L1‖ ≤
        ‖dsum p χ s - dpart p χ s (J0 + 1)‖ + ‖dpart p χ s (J0 + 1) - L1‖ := by
      simpa [dist_eq_norm] using (dist_triangle (dsum p χ s) (dpart p χ s (J0 + 1)) L1)
    have hT2 : ‖dpart p χ s (J0 + 1) - L1‖ ≤
        ‖dpart p χ s (J0 + 1) - dpart p χ 1 (J0 + 1)‖ + ‖dpart p χ 1 (J0 + 1) - L1‖ := by
      simpa [dist_eq_norm] using
        (dist_triangle (dpart p χ s (J0 + 1)) (dpart p χ 1 (J0 + 1)) L1)
    nlinarith [hT1, hT2, htailC, hsClose, hval1]

/-- **БЕЗУСЛОВНОЕ ЗАКРЫТИЕ W-E5**: `AnalyticL.glueGoal p` для ЛЮБОГО простого
p ≡ 3 (mod 4) — композиция Абель-теоремы (`abel_goal_chi_p`) и machine-checked
моста `glueGoal_of_abelGoal`. -/
theorem glueGoal_chi_p_closed (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    AnalyticL.glueGoal p :=
  glueGoal_of_abelGoal p hp (abel_goal_chi_p p hp)

-- =====================================================================
-- §6. #check-протокол
-- =====================================================================

#check LFunctionBridge.lfunction_eq_dsum
#check LFunctionBridge.tendsto_lfunction_chi_p_one
#check LFunctionBridge.lfunction_limit_dsum
#check LFunctionBridge.abel_sum_bound
#check LFunctionBridge.abel_bound_dterm
#check LFunctionBridge.abel_tail_bound
#check LFunctionBridge.tendsto_dpart_dsum
#check LFunctionBridge.tendsto_dpart_nhdsGT
#check LFunctionBridge.dpart_one_succ_eq_l1partial
#check LFunctionBridge.tendsto_l1partial
#check LFunctionBridge.abelGoal
#check LFunctionBridge.lfunctionBridge_of_abelGoal
#check LFunctionBridge.glueGoal_of_abelGoal
#check LFunctionBridge.dsum_sub_dpart_bound
#check LFunctionBridge.abel_goal_chi_p
#check LFunctionBridge.glueGoal_chi_p_closed
#check DirichletL1Final.lfunctionBridge
#check DirichletL1Final.glueGoal_of_lfunctionBridge

end LFunctionBridge
