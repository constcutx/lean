import glue_l1_assembly
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# hl1_convergence.lean — СХОДИМОСТЬ ряда L(1,χ) = Σ_{k≥0} χ(k+1)/(k+1) (признак Дирихле)
(namespace `HL1`; 0 sorry/axiom/admit/unsafe; rc = 0)

Закрывает гипотезу **hL1** каркаса `glue_l1_assembly.lean` (`GlueL1.glue_l1_formula`,
`GlueL1.glue_l1_formula_chi_p`): для нетривиального мультипликативного характера
`χ : MulChar (ZMod p) ℂ` (в частности для квадратичного `χ_p = AnalyticL.chi_p p`
при `p ≡ 3 (mod 4)`, где `χ_p(−1) = −1`) ряд

  `Σ_{k≥0} χ(k+1)/(k+1) = Σ_{n≥1} χ(n)/n`

сходится (условно, в смысле классических частичных сумм — фильтр
`SummationFilter.conditional ℕ`).

## Механизм (в точности fourier_series.lean §1, шаги Дирихле)

1. **Ограниченность частичных сумм χ** (`bounded_partial_chi`, `bounded_partial_chi_succ`):
   χ периодичен по mod p: `χ((n+p):ZMod p) = χ(n)`; для нетривиального χ сумма по полному
   периоду нулевая (`GlueL1.sum_chi_zero`; мост «сумма по `range p` = сумма по `ZMod p`»
   — `sum_range_zmod` через `Finset.sum_bij` по `ZMod.val`). Разложение `N = p·(N/p) + N%p`
   (`Nat.div_add_mod`) + блочная индукция (`Finset.sum_range_add`) дают
   `Σ_{n<N} χ(n) = Σ_{n<N%p} χ(n)` (`chi_partial_sum_eq_rem`), откуда
   `‖Σ_{n<N}χ(n)‖ ≤ Σ_{m<p}‖χ(m)‖` (треугольник + `sum_le_sum_of_subset_of_nonneg`).
   Для признака Дирихле нужен сдвинутый вариант `‖Σ_{k<K}χ(k+1)‖ ≤ C` (`χ(0) = 0`).

2. **Признак Дирихле**: `Antitone (fun k ↦ 1/((k:ℝ)+1))` (`→ 0`:
   `tendsto_one_div_add_atTop_nhds_zero_nat`) и ограниченность частичных сумм
   `z k = χ(k+1)` дают (`Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded`)
   сходимость Коши частичных сумм `Σ_{k<N} f k • z k`; поточечно
   `f k • z k = χ(k+1)/(k+1) = GlueL1.l1Term p χ k` (комплексное деление через
   `Complex.ofReal_div`, как в fourier_series). Полнота ℂ
   (`cauchySeq_tendsto_of_complete`) даёт предел частичных сумм, а
   `(SummationFilter.conditional ℕ).filter = atTop.map Finset.range`
   (`SummationFilter.conditional_filter_eq_map_range`) превращает его в
   `HasSum ... (SummationFilter.conditional ℕ)`.

## Результаты
* `hasSum_l1` — существование предела для нетривиального χ
  (гипотеза: `∃ b, IsUnit b ∧ χ b ≠ 1`);
* `hL1_convergence` — то же при `χ(−1) = −1` (χ нетривиален: b = −1);
* `hL1_hasSum_chi_p` — для `χ_p` при `p ≡ 3 (mod 4)`: ровно гипотеза hL1 каркаса
  `GlueL1.glue_l1_formula_chi_p`;
* `l1_formula_closed` — полная форма: h_fourier + h_tau + (автоматическая сходимость)
  дают `∃ L1, HasSum ... ∧ L1 = GlueL1.l1DirichletValue p (chi_p p)`.
-/

noncomputable section

open Filter Finset
open scoped Topology BigOperators Real

namespace HL1

/-! ## §1. χ как функция на ℕ и периодичность -/

/-- χ как функция на ℕ: `chiNat p χ n = χ (n : ZMod p)` (период p). -/
def chiNat (p : ℕ) (χ : MulChar (ZMod p) ℂ) (n : ℕ) : ℂ :=
  χ (((n : ℕ) : ZMod p))

/-- Сумма по представителям `range p` равна сумме по всему `ZMod p`
(при p ≠ 0 отображение `m ↦ (m : ZMod p)` с `m < p` — биекция на `ZMod p`). -/
lemma sum_range_zmod (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    (∑ m ∈ Finset.range p, f (((m : ℕ) : ZMod p))) = ∑ a : ZMod p, f a := by
  classical
  refine Finset.sum_bij (s := Finset.range p) (t := (Finset.univ : Finset (ZMod p)))
    (f := fun m : ℕ => f (((m : ℕ) : ZMod p))) (g := fun a : ZMod p => f a)
    (fun m hm => ((m : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
  · intro m hm
    simp
  · intro a₁ ha₁ a₂ ha₂ h
    have hv : (((a₁ : ℕ) : ZMod p)).val = (((a₂ : ℕ) : ZMod p)).val := congrArg ZMod.val h
    have hm₁ : (((a₁ : ℕ) : ZMod p)).val = a₁ := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha₁)]
    have hm₂ : (((a₂ : ℕ) : ZMod p)).val = a₂ := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha₂)]
    rwa [hm₁, hm₂] at hv
  · intro b hb
    refine ⟨b.val, ?_, ?_⟩
    · exact Finset.mem_range.mpr (ZMod.val_lt b)
    · exact ZMod.natCast_zmod_val b
  · intro m hm
    rfl

/-- Сумма χ по одному полному периоду `range p` равна нулю для нетривиального χ. -/
lemma sum_period_chi_zero (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) :
    (∑ m ∈ Finset.range p, chiNat p χ m) = 0 := by
  unfold chiNat
  rw [sum_range_zmod p χ]
  exact GlueL1.sum_chi_zero p hχu

/-- χ(n + p) = χ(n): сдвиг на период не меняет значения (каст в ZMod p). -/
lemma chiNat_add_period (p : ℕ) (χ : MulChar (ZMod p) ℂ) (n : ℕ) :
    chiNat p χ (n + p) = chiNat p χ n := by
  unfold chiNat
  congr 1
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- χ(n + q·p) = χ(n): сдвиг на кратное периода (индукция по q). -/
lemma chiNat_add_period_mul (p : ℕ) (χ : MulChar (ZMod p) ℂ) (n q : ℕ) :
    chiNat p χ (n + q * p) = chiNat p χ n := by
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        chiNat p χ (n + (q + 1) * p) = chiNat p χ (n + q * p + p) := by
          rw [show n + (q + 1) * p = n + q * p + p by
            rw [Nat.succ_mul, Nat.add_assoc]]
        _ = chiNat p χ (n + q * p) := chiNat_add_period p χ (n + q * p)
        _ = chiNat p χ n := ih

/-- χ(q·p + n) = χ(n) (коммутативная форма). -/
lemma chiNat_period_mul_left (p : ℕ) (χ : MulChar (ZMod p) ℂ) (q n : ℕ) :
    chiNat p χ (q * p + n) = chiNat p χ n := by
  rw [Nat.add_comm]
  exact chiNat_add_period_mul p χ n q

/-! ## §2. Частичные суммы χ: полные периоды сокращаются -/

/-- Сумма по `q` полным периодам (длина q·p) равна нулю для нетривиального χ. -/
lemma chi_sum_blocks_zero (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) (q : ℕ) :
    (∑ n ∈ Finset.range (p * q), chiNat p χ n) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        (∑ n ∈ Finset.range (p * (q + 1)), chiNat p χ n)
            = ∑ n ∈ Finset.range (p * q + p), chiNat p χ n := by
                rw [Nat.mul_succ]
        _ = (∑ n ∈ Finset.range (p * q), chiNat p χ n) +
              ∑ n ∈ Finset.range p, chiNat p χ (p * q + n) := by
                exact Finset.sum_range_add (fun n : ℕ => chiNat p χ n) (p * q) p
        _ = ∑ n ∈ Finset.range p, chiNat p χ (p * q + n) := by rw [ih, zero_add]
        _ = ∑ n ∈ Finset.range p, chiNat p χ n := by
                apply Finset.sum_congr rfl
                intro n hn
                rw [Nat.mul_comm p q]
                exact chiNat_period_mul_left p χ q n
        _ = 0 := sum_period_chi_zero p hχu

/-- Частичная сумма по `range N` равна сумме по остатку `N % p` (полные периоды
сокращаются: N = p·(N/p) + N%p). -/
lemma chi_partial_sum_eq_rem (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, chiNat p χ n) = ∑ n ∈ Finset.range (N % p), chiNat p χ n := by
  calc
    (∑ n ∈ Finset.range N, chiNat p χ n)
        = ∑ n ∈ Finset.range (p * (N / p) + N % p), chiNat p χ n := by
            conv_lhs =>
              rw [show N = p * (N / p) + N % p by exact (Nat.div_add_mod N p).symm]
    _ = (∑ n ∈ Finset.range (p * (N / p)), chiNat p χ n) +
          ∑ n ∈ Finset.range (N % p), chiNat p χ (p * (N / p) + n) := by
            exact Finset.sum_range_add (fun n : ℕ => chiNat p χ n) (p * (N / p)) (N % p)
    _ = ∑ n ∈ Finset.range (N % p), chiNat p χ (p * (N / p) + n) := by
            rw [chi_sum_blocks_zero p hχu (N / p), zero_add]
    _ = ∑ n ∈ Finset.range (N % p), chiNat p χ n := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Nat.mul_comm p (N / p)]
            exact chiNat_period_mul_left p χ (N / p) n

/-! ## §3. ОГРАНИЧЕННОСТЬ частичных сумм (для признака Дирихле) -/

/-- Частичные суммы χ ограничены суммой модулей по одному периоду
(`Σ_{m<p} ‖χ(m)‖` — константа, зависящая только от p и χ). -/
lemma bounded_partial_chi (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) :
    ∀ N : ℕ, ‖∑ n ∈ Finset.range N, chiNat p χ n‖ ≤
      ∑ m ∈ Finset.range p, ‖chiNat p χ m‖ := by
  intro N
  calc
    ‖∑ n ∈ Finset.range N, chiNat p χ n‖
        ≤ ∑ n ∈ Finset.range (N % p), ‖chiNat p χ n‖ := by
            rw [chi_partial_sum_eq_rem p hχu N]
            exact norm_sum_le (Finset.range (N % p)) (fun n : ℕ => chiNat p χ n)
    _ ≤ ∑ m ∈ Finset.range p, ‖chiNat p χ m‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro n hn
              have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
              have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp2
              exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hn) (Nat.mod_lt N hp0))
            · intro m hm hm'
              exact norm_nonneg _

/-- Сдвинутая форма для ряда Дирихле: `Σ_{k<K} χ(k+1)` ограничена той же константой
(χ(0) = 0: сумма по `range (K+1)` без нулевого члена). -/
lemma bounded_partial_chi_succ (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) (K : ℕ) :
    ‖∑ k ∈ Finset.range K, chiNat p χ (k + 1)‖ ≤
      ∑ m ∈ Finset.range p, ‖chiNat p χ m‖ := by
  have hmain : (∑ n ∈ Finset.range (K + 1), chiNat p χ n) =
      ∑ k ∈ Finset.range K, chiNat p χ (k + 1) := by
    induction K with
    | zero =>
        have hχ0 : chiNat p χ 0 = 0 := by
          unfold chiNat
          simp [GlueL1.chi_zero p χ]
        simp [hχ0]
    | succ K ih =>
        calc
          (∑ n ∈ Finset.range (K + 2), chiNat p χ n)
              = (∑ n ∈ Finset.range (K + 1), chiNat p χ n) + chiNat p χ (K + 1) := by
                  rw [Finset.sum_range_succ]
          _ = (∑ k ∈ Finset.range K, chiNat p χ (k + 1)) + chiNat p χ (K + 1) := by rw [ih]
          _ = ∑ k ∈ Finset.range (K + 1), chiNat p χ (k + 1) := by
                  rw [Finset.sum_range_succ]
  have hb := bounded_partial_chi p hχu (K + 1)
  rwa [hmain] at hb

/-! ## §4. СХОДИМОСТЬ ряда L(1,χ) (признак Дирихле) -/

/-- **Ряд L(1,χ) = Σ_{k≥0} χ(k+1)/(k+1) сходится** для нетривиального χ:
существует `L1 : ℂ` со `HasSum ... L1 (SummationFilter.conditional ℕ)`
(классические частичные суммы `Σ_{k<N}`). -/
theorem hasSum_l1 (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p χ k) L1 (SummationFilter.conditional ℕ) := by
  classical
  let f : ℕ → ℝ := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  let z : ℕ → ℂ := fun k : ℕ => chiNat p χ (k + 1)
  let C : ℝ := ∑ m ∈ Finset.range p, ‖chiNat p χ m‖
  have hant : Antitone f := by
    rw [antitone_iff_forall_lt]
    intro i j hij
    dsimp [f]
    gcongr
  have hf0 : Tendsto f atTop (𝓝 (0 : ℝ)) := by
    simpa [f] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, z i‖ ≤ C := by
    intro n
    dsimp [z, C]
    exact bounded_partial_chi_succ p hχu n
  have hcau : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k • z k) :=
    hant.cauchySeq_series_mul_of_tendsto_zero_of_bounded (f := f) (z := z) hf0 hb
  have hsmul : ∀ k : ℕ, f k • z k = GlueL1.l1Term p χ k := by
    intro k
    dsimp [f, z, GlueL1.l1Term]
    rw [Complex.ofReal_div]
    rw [Complex.ofReal_one]
    have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by norm_num
    rw [hcast]
    rw [one_div]
    rw [div_eq_mul_inv]
    exact mul_comm (((k + 1 : ℕ) : ℂ)⁻¹) (χ (((k + 1 : ℕ) : ZMod p)))
  have hps : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k • z k) =
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, GlueL1.l1Term p χ k) := by
    funext N
    apply Finset.sum_congr rfl
    intro k hk
    exact hsmul k
  have hcau' : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, GlueL1.l1Term p χ k) := by
    rwa [hps] at hcau
  obtain ⟨L1, hl⟩ := cauchySeq_tendsto_of_complete hcau'
  refine ⟨L1, ?_⟩
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, GlueL1.l1Term p χ k)
      (SummationFilter.conditional ℕ).filter (𝓝 L1)
  rw [SummationFilter.conditional_filter_eq_map_range]
  rw [Filter.tendsto_map'_iff]
  simpa [Function.comp_def] using hl

/-- Сходимость L(1,χ) при `χ(−1) = −1` (χ нетривиален: единица b = −1 со значением ≠ 1). -/
theorem hL1_convergence (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p χ k) L1 (SummationFilter.conditional ℕ) :=
  hasSum_l1 (p := p) (χ := χ) (GlueL1.exists_unit_ne_one_of_chi_neg_one p hχneg)

/-! ## §5. Закрытие гипотезы hL1 каркаса glue_l1_assembly -/

/-- **hL1 для χ_p**: ряд `Σ_{k≥0} χ_p(k+1)/(k+1)` сходится при `p ≡ 3 (mod 4)`
(χ_p(−1) = −1 — `AnalyticL.chi_p_neg_one`). Это ровно гипотеза `hL1`
теоремы `GlueL1.glue_l1_formula_chi_p`. -/
theorem hL1_hasSum_chi_p (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
      (SummationFilter.conditional ℕ) :=
  hL1_convergence (p := p) (χ := AnalyticL.chi_p p) (AnalyticL.chi_p_neg_one p hp)

/-- **Полная форма каркаса**: сходимость ряда L1 автоматическая (Дирихле), так что из
кирпичей h_fourier (Фурье-значения) и h_tau (знак гауссовой суммы) следует существование
ряда и равенство его суммы формуле Дирихле `GlueL1.l1DirichletValue`. -/
theorem l1_formula_closed (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < p →
      HasSum (fun k : ℕ => GlueL1.fourierTerm p a k) (GlueL1.fourierLimit p a)
        (SummationFilter.conditional ℕ))
    (h_tau : GlueL1.gaussTau p (AnalyticL.chi_p p) =
      Complex.I * (Real.sqrt (p : ℝ) : ℂ)) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
        (SummationFilter.conditional ℕ) ∧ L1 = GlueL1.l1DirichletValue p (AnalyticL.chi_p p) := by
  rcases hL1_hasSum_chi_p p hp with ⟨L1, hL1⟩
  refine ⟨L1, hL1, ?_⟩
  exact GlueL1.glue_l1_formula_chi_p p hp h_fourier h_tau hL1

/-! ## §6. #check-отчёт (сигнатуры использованного аппарата) -/

#check Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded
#check cauchySeq_tendsto_of_complete
#check tendsto_one_div_add_atTop_nhds_zero_nat
#check Finset.sum_range_add
#check Nat.div_add_mod
#check SummationFilter.conditional_filter_eq_map_range
#check GlueL1.glue_l1_formula_chi_p
#check HL1.hL1_hasSum_chi_p
#check HL1.l1_formula_closed

end HL1
