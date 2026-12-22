import k5p_identity
import glue_m
import k5p_basis_close
import lfunction_bridge

/-!
# k5p_final.lean — 🏆 ФИНАЛ K5p-КОНВЕЙЕРА: h(−5p) = classNumber ℚ(√−5p)
(namespace `K5pFinal`; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

ЗАМЫКАНИЕ конвейера K5p = ℚ(√−5p) ДЛЯ ВСЕХ простых p ≡ 3 (mod 4)
(в т.ч. p = 3: h(−15) = 2; p ≥ 7 не требуется — геометрия §6 безусловна):

  🏆 `main_theorem_K5p`: (classNumber (K5P p) : ℂ) = h(−5p) = −S5/(5p),
     S5 = Σ_{a mod 5p} χ_{−5p}(a)·a;  χ_{−5p} = χ₅·χ_p.

СОДЕРЖАНИЕ (все прежние гипотезы К5p-конвейера закрыты):
* §0 мосты χ_{5p}: `chi5pC_eq_chi5pM` (ℤ-лежандрова форма ↔ `MulChar`),
  нетривиальность χ_{5p}(−1) = −1;
* §1 ПОРТ `FourierBridge.h_fourier_proved` на составной модуль M:
  `h_fourier_general` — ряд Σ ζ_M^{a(k+1)}/(k+1) → fourierLimit M a
  для 1 ≤ a < M (модуль-нейтральная механика; `Fact p.Prime` → `NeZero M`);
* §2 ПОРТ `HL1` на составной модуль: `hasSum_l1_general` — сходимость
  Σ χ(n)/n для нетривиального χ : MulChar (ZMod M) ℂ (периодичность частичных
  сумм: полные периоды сокращаются, признак Дирихле) ⟹ `hL1_hasSum_chi5p`;
* §3 ЗАМЫКАНИЕ `GlueM.glue_m_formula_chi5p`: `glue_m_formula_chi5p_closed` —
  формула Дирихле в ряд-форме для χ_{−5p}: ряд сходится к
  −π·S5/(5p·√(5p)) БЕЗ гипотез;
* §4 h(−5p) (`hMinus5P`) и численный мост S5 к ℤ-сумме Лежандра
  (`Ssum_chi5p_eq_zsum`), витрина p = 7 (S5 = −70 ⟹ h = 2);
* §5 (G6): `zeta_factor_K5p` — ζ_{K5p}(s) = ζ(s)·L(s, χ_{−5p}) при Re s > 1,
  из ЗАКРЫТОГО коэффици. тождества `K5pIdentity.coeff_identity_K5p_proved`
  (общий аналитический фактор-кирпич `zeta_factor_general` для модуля M);
* §6 ГЕОМЕТРИЯ K5p: qB (ℚ-базис (1,ω)), норма единицы a²+ab+c5·b²,
  единицы = ±1 ⟹ `torsionOrder_eq_two`; `nrRealPlaces_zero_K5`
  ((2ω−1)² = −5p < 0), `nrComplexPlaces_one_K5`, `regulator_eq_one_K5`,
  discr = −5p (`K5pBasisClose.discr_K5P`);
* §7 `residue_K5p` = π·h/√(5p) (класс-числовая формула mathlib) и
  `special_value_K5p`: L(1, χ_{−5p}) = π·h(K5p)/√(5p) (умножение пределов s→1⁺);
* §8 АБЕЛЬ-МОСТ НА СОСТАВНОМ МОДУЛЕ (порт `LFunctionBridge`):
  `dtermM/dpartM/dsumM`, оценки Абеля, непрерывность L в 1, ε/3-сборка
  (`abel_tendstoM`), `lfunction_bridge_M` и `lfunction_bridge_chi5p`:
  L(1, χ_{−5p}) = сумма ряда Σ χ_{−5p}(n)/n — БЕЗ гипотез;
* §9 🏆 `main_theorem_K5p` (см. выше) + витрины p = 3, 7, 19
  (h(−15) = 2, h(−35) = 2, h(−95) = 8 — все в ядре Lean через `decide`);
* АУДИТ: `#print axioms` — только propext/Classical.choice/Quot.sound.

Сборка (cwd = ath/lean; требуются olean'ы glue_m и k5p_basis_close):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . k5p_final.lean
-/

set_option maxRecDepth 12000

set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Real Topology NumberField LSeries.notation
open Finset Filter
open Complex
open K5pGround

namespace K5pFinal

-- =====================================================================
-- §0. МОСТЫ χ_{5p}: ℤ-лежандрова форма ↔ MulChar (ZMod (5p))
-- =====================================================================

/-- **Мост значений**: `chi5pC p n = (chi5p p n : ℂ)` совпадает со значением
`MulChar`-версии `GlueM.chi5pM p hp5` на классе `n : ZMod (5p)` — для ВСЕХ n
(нули-неунитарные элементы дают 0 с обеих сторон: 5 | n или p | n). -/
theorem chi5pC_eq_chi5pM (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (n : ℕ) :
    K5pIdentity.chi5pC p n = GlueM.chi5pM p hp5 ((n : ℕ) : ZMod (5 * p)) := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod (5 * p))
  · have hcop : Nat.Coprime n (5 * p) := (ZMod.isUnit_iff_coprime n (5 * p)).mp hu
    rw [GlueM.chi5p_natCast_of_coprime p hp5 n hcop]
    unfold K5pIdentity.chi5pC K5pGround.chi5p
    rw [show OctalSpike.chiP 5 ((n : ℕ) : ZMod 5) = (legendreSym 5 (n : ℤ) : ℂ) from
      AnalyticFactor.chiNat_eq_legendreSym 5 n]
    rw [show OctalSpike.chiP p ((n : ℕ) : ZMod p) = (legendreSym p (n : ℤ) : ℂ) from
      AnalyticFactor.chiNat_eq_legendreSym p n]
    push_cast
    ring
  · rw [MulChar.map_nonunit _ hu]
    unfold K5pIdentity.chi5pC K5pGround.chi5p
    have hncop : ¬ Nat.Coprime n (5 * p) :=
      fun h => hu ((ZMod.isUnit_iff_coprime n (5 * p)).mpr h)
    have hdvd : 5 ∣ n ∨ p ∣ n := by
      by_contra h
      push_neg at h
      exact hncop ((Nat.coprime_mul_iff_right).mpr
        ⟨((Nat.Prime.coprime_iff_not_dvd (p := 5) (by decide : Nat.Prime 5)).mpr h.1).symm,
         ((Nat.Prime.coprime_iff_not_dvd (p := p) (Fact.out : p.Prime)).mpr h.2).symm⟩)
    have hzero : legendreSym 5 (n : ℤ) * legendreSym p (n : ℤ) = 0 := by
      rcases hdvd with h5 | hp
      · have h0 : ((n : ℤ) : ZMod 5) = 0 := by
          rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
          exact h5
        rw [(legendreSym.eq_zero_iff (p := 5) (n : ℤ)).mpr h0, zero_mul]
      · have h0 : ((n : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
          exact hp
        rw [(legendreSym.eq_zero_iff (p := p) (n : ℤ)).mpr h0, mul_zero]
    rw [hzero]
    norm_num

/-- Нетривиальность χ_{5p} (p ≡ 3 mod 4): χ_{5p}(−1) = −1 ≠ 1
(нyжно для сходимости ряда L1 и для дифференцируемости L-функции в 1). -/
theorem chi5pM_nontrivial (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    ∃ b : ZMod (5 * p), IsUnit b ∧ GlueM.chi5pM p hp5 b ≠ 1 := by
  refine ⟨-1, ?_, ?_⟩
  · refine ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
  · rw [GlueM.chi5p_neg_one p hp3 hp5]
    norm_num

/-- χ_{5p} ≠ 1 (как характер). -/
theorem chi5pM_ne_one (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    GlueM.chi5pM p hp5 ≠ 1 := by
  intro h
  have hb := (chi5pM_nontrivial p hp3 hp5).choose_spec
  have hval : GlueM.chi5pM p hp5 (chi5pM_nontrivial p hp3 hp5).choose = 1 := by
    have h1 := congrArg (fun (f : MulChar (ZMod (5 * p)) ℂ) =>
      f (chi5pM_nontrivial p hp3 hp5).choose) h
    simpa [MulChar.one_apply hb.1] using h1
  exact hb.2 hval

-- =====================================================================
-- §1. ПОРТ `FourierBridge.h_fourier_proved` НА СОСТАВНОЙ МОДУЛЬ M
--     (модуль-нейтральная механика: ζ_M^M = 1, exp-форма, главная ветвь log)
-- =====================================================================

/-- `ζ_M^m = exp(m·2πi/M)` (показательная форма ζ-степеней). -/
lemma zetaM_pow_exp (M : ℕ) (m : ℕ) :
    GlueM.zeta M ^ m =
      Complex.exp (((m : ℕ) : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (M : ℂ)) := by
  unfold GlueM.zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Терм-мост: `fourierTerm M a k = e^{ix(k+1)}/(k+1)`, если `(x:ℂ) = 2πa/M`. -/
lemma fourierTerm_eq_exp_M (M : ℕ) (a k : ℕ) (x : ℝ)
    (hx : (x : ℂ) = (2 : ℂ) * (Real.pi : ℂ) * (a : ℂ) / (M : ℂ)) :
    GlueM.fourierTerm M a k =
      Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
  unfold GlueM.fourierTerm GlueM.zeta
  rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [hx]
  rw [Nat.cast_mul]
  ring

/-- I-часть `fourierLimit` как вещественное число. -/
lemma fourierLimit_I_part_M (M : ℕ) [NeZero M] (a : ℕ) :
    Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a : ℂ) / (M : ℂ))) =
      Complex.I * (((Real.pi / 2 - (Real.pi * (a : ℝ)) / (M : ℝ)) : ℝ) : ℂ) := by
  apply congrArg (fun z : ℂ => Complex.I * z)
  apply Complex.ext
  · simp [Complex.div_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne M)]
  · simp [Complex.div_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- Каноническая форма `fourierLimit M a`. -/
lemma fourierLimit_form_M (M : ℕ) [NeZero M] (a : ℕ) :
    GlueM.fourierLimit M a =
      -(((Real.log (2 * Real.sin ((Real.pi * (a : ℝ)) / (M : ℝ)))) : ℂ)) +
        Complex.I * (((Real.pi / 2 - (Real.pi * (a : ℝ)) / (M : ℝ)) : ℝ) : ℂ) := by
  unfold GlueM.fourierLimit
  rw [fourierLimit_I_part_M M a]

/-- Предел-мост: `fourierLimit M a = −log(1 − e^{ix})` при `x = 2πa/M ∈ (0, 2π)`. -/
lemma fourierLimit_eq_neg_log_M (M : ℕ) [NeZero M] {a : ℕ} (ha1 : 1 ≤ a) (haM : a < M)
    (x : ℝ) (hx : x = 2 * ((Real.pi * (a : ℝ)) / (M : ℝ))) :
    GlueM.fourierLimit M a = -Complex.log (1 - Complex.exp (x * Complex.I)) := by
  subst x
  have hx₀ : 0 < 2 * ((Real.pi * (a : ℝ)) / (M : ℝ)) := by
    have ha0r : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha1)
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have ht : 0 < (Real.pi * (a : ℝ)) / (M : ℝ) := div_pos (mul_pos Real.pi_pos ha0r) hM0r
    exact mul_pos (by norm_num) ht
  have hx₁ : 2 * ((Real.pi * (a : ℝ)) / (M : ℝ)) < 2 * Real.pi := by
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have haMr : (a : ℝ) < (M : ℝ) := by exact_mod_cast haM
    have ht : (Real.pi * (a : ℝ)) / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hM0r]
      exact mul_lt_mul_of_pos_left haMr Real.pi_pos
    exact mul_lt_mul_of_pos_left ht (by norm_num)
  rw [FourierSeries.log_one_sub_exp_mul_I (x := 2 * ((Real.pi * (a : ℝ)) / (M : ℝ))) hx₀ hx₁]
  rw [fourierLimit_form_M M a]
  apply Complex.ext
  · simp [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  · simp [Complex.add_im, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]

/-- **h_fourier на составном модуле**: ряд Фурье `Σ_{k≥0} ζ_M^{a(k+1)}/(k+1)`
сходится (условно, классические частичные суммы) к `fourierLimit M a` для
`1 ≤ a < M` — БЕЗУСЛОВНО для любого M > 0. -/
theorem h_fourier_general (M : ℕ) [NeZero M] {a : ℕ} (ha1 : 1 ≤ a) (haM : a < M) :
    HasSum (fun k : ℕ => GlueM.fourierTerm M a k) (GlueM.fourierLimit M a)
      (SummationFilter.conditional ℕ) := by
  classical
  let x : ℝ := 2 * ((Real.pi * (a : ℝ)) / (M : ℝ))
  have hM0n : M ≠ 0 := NeZero.ne M
  have hx₀ : 0 < x := by
    dsimp [x]
    have ha0r : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha1)
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0n
    have ht : 0 < (Real.pi * (a : ℝ)) / (M : ℝ) := div_pos (mul_pos Real.pi_pos ha0r) hM0r
    exact mul_pos (by norm_num) ht
  have hx₁ : x < 2 * Real.pi := by
    dsimp [x]
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0n
    have haMr : (a : ℝ) < (M : ℝ) := by exact_mod_cast haM
    have ht : (Real.pi * (a : ℝ)) / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hM0r]
      exact mul_lt_mul_of_pos_left haMr Real.pi_pos
    exact mul_lt_mul_of_pos_left ht (by norm_num)
  have hxcast : (x : ℂ) = (2 : ℂ) * (Real.pi : ℂ) * (a : ℂ) / (M : ℂ) := by
    dsimp [x]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast hM0n]
    · simp [Complex.mul_im, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
  have hmain := FourierSeries.tendsto_sum_zpow_div_neg_log (x := x) hx₀ hx₁
  have hterm (k : ℕ) : GlueM.fourierTerm M a k =
      Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) :=
    fourierTerm_eq_exp_M M a k x hxcast
  have hlim : GlueM.fourierLimit M a = -Complex.log (1 - Complex.exp (x * Complex.I)) :=
    fourierLimit_eq_neg_log_M M ha1 haM x rfl
  have hps : (fun N : ℕ => ∑ k ∈ Finset.range N, GlueM.fourierTerm M a k) =
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    funext N
    apply Finset.sum_congr rfl
    intro k _
    exact hterm k
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, GlueM.fourierTerm M a k)
      atTop (𝓝 (-Complex.log (1 - Complex.exp (x * Complex.I)))) := by
    rwa [← hps] at hmain
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, GlueM.fourierTerm M a k)
      (SummationFilter.conditional ℕ).filter (𝓝 (GlueM.fourierLimit M a))
  rw [SummationFilter.conditional_filter_eq_map_range]
  rw [Filter.tendsto_map'_iff]
  rw [hlim]
  simpa [Function.comp_def] using htend

-- =====================================================================
-- §2. ПОРТ `HL1` НА СОСТАВНОЙ МОДУЛЬ M: сходимость ряда Σ χ(n)/n
--     (периодичность: полные периоды сокращаются; признак Дирихле)
-- =====================================================================

/-- Сумма χ по полному периоду `range M` равна нулю для нетривиального χ. -/
lemma sum_period_chi_zero_M (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) :
    (∑ m ∈ Finset.range M, χ ((m : ℕ) : ZMod M)) = 0 := by
  show (∑ m ∈ Finset.range M, (fun a : ZMod M => χ a) ((m : ℕ) : ZMod M)) = 0
  rw [HL1.sum_range_zmod M (fun a : ZMod M => χ a)]
  refine GlueM.sum_chi_zero M ?_
  rcases hχu with ⟨b, hbu, hb⟩
  exact ⟨hbu.unit, by simpa [hbu.unit_spec] using hb⟩

/-- Сумма по `q` полным периодам равна нулю. -/
lemma chi_sum_blocks_zero_M (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) (q : ℕ) :
    (∑ n ∈ Finset.range (M * q), χ ((n : ℕ) : ZMod M)) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        (∑ n ∈ Finset.range (M * (q + 1)), χ ((n : ℕ) : ZMod M))
            = ∑ n ∈ Finset.range (M * q + M), χ ((n : ℕ) : ZMod M) := by
                rw [Nat.mul_succ]
        _ = (∑ n ∈ Finset.range (M * q), χ ((n : ℕ) : ZMod M)) +
              ∑ n ∈ Finset.range M, χ (((M * q + n : ℕ)) : ZMod M) := by
                exact Finset.sum_range_add (fun n : ℕ => χ ((n : ℕ) : ZMod M)) (M * q) M
        _ = ∑ n ∈ Finset.range M, χ (((M * q + n : ℕ)) : ZMod M) := by rw [ih, zero_add]
        _ = ∑ n ∈ Finset.range M, χ ((n : ℕ) : ZMod M) := by
                apply Finset.sum_congr rfl
                intro n _
                congr 1
                rw [Nat.add_comm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
                  add_zero]
        _ = 0 := sum_period_chi_zero_M M hχu

/-- Частичная сумма по `range N` равна сумме по остатку `N % M`. -/
lemma chi_partial_sum_eq_rem_M (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M)) =
      ∑ n ∈ Finset.range (N % M), χ ((n : ℕ) : ZMod M) := by
  calc
    (∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M))
        = ∑ n ∈ Finset.range (M * (N / M) + N % M), χ ((n : ℕ) : ZMod M) := by
            conv_lhs =>
              rw [show N = M * (N / M) + N % M by exact (Nat.div_add_mod N M).symm]
    _ = (∑ n ∈ Finset.range (M * (N / M)), χ ((n : ℕ) : ZMod M)) +
          ∑ n ∈ Finset.range (N % M), χ (((M * (N / M) + n : ℕ)) : ZMod M) := by
            exact Finset.sum_range_add (fun n : ℕ => χ ((n : ℕ) : ZMod M))
              (M * (N / M)) (N % M)
    _ = ∑ n ∈ Finset.range (N % M), χ (((M * (N / M) + n : ℕ)) : ZMod M) := by
            rw [chi_sum_blocks_zero_M M hχu (N / M), zero_add]
    _ = ∑ n ∈ Finset.range (N % M), χ ((n : ℕ) : ZMod M) := by
            apply Finset.sum_congr rfl
            intro n _
            congr 1
            rw [Nat.add_comm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

/-- Ограниченность частичных сумм χ (константа — сумма модулей по периоду). -/
lemma bounded_partial_chi_M (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) :
    ∀ N : ℕ, ‖∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M)‖ ≤
      ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖ := by
  intro N
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  calc
    ‖∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M)‖
        ≤ ∑ n ∈ Finset.range (N % M), ‖χ ((n : ℕ) : ZMod M)‖ := by
            rw [chi_partial_sum_eq_rem_M M hχu N]
            exact norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro n hn
              exact Finset.mem_range.mpr
                (lt_trans (Finset.mem_range.mp hn) (Nat.mod_lt N hMpos))
            · intro m _ _
              exact norm_nonneg _

/-- Сдвинутая форма для ряда Дирихле: `Σ_{k<K} χ(k+1)` ограничена той же
константой (χ(0) = 0). -/
lemma bounded_partial_chi_succ_M (M : ℕ) [NeZero M] (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) (K : ℕ) :
    ‖∑ k ∈ Finset.range K, χ (((k + 1 : ℕ)) : ZMod M)‖ ≤
      ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖ := by
  have hmain : (∑ n ∈ Finset.range (K + 1), χ ((n : ℕ) : ZMod M)) =
      ∑ k ∈ Finset.range K, χ (((k + 1 : ℕ)) : ZMod M) := by
    induction K with
    | zero =>
        have hχ0 : χ (0 : ZMod M) = 0 := GlueM.chi_zero M hM1 χ
        simp [hχ0]
    | succ K ih =>
        calc
          (∑ n ∈ Finset.range (K + 2), χ ((n : ℕ) : ZMod M))
              = (∑ n ∈ Finset.range (K + 1), χ ((n : ℕ) : ZMod M)) +
                  χ (((K + 1 : ℕ)) : ZMod M) := by
                  rw [Finset.sum_range_succ]
          _ = (∑ k ∈ Finset.range K, χ (((k + 1 : ℕ)) : ZMod M)) +
                  χ (((K + 1 : ℕ)) : ZMod M) := by rw [ih]
          _ = ∑ k ∈ Finset.range (K + 1), χ (((k + 1 : ℕ)) : ZMod M) := by
                  rw [Finset.sum_range_succ]
  have hb := bounded_partial_chi_M M hχu (K + 1)
  rwa [hmain] at hb

/-- **Сходимость ряда L(1,χ) = Σ χ(n)/n на составном модуле** (признак Дирихле:
ограниченные частичные суммы + убывающие веса; полнота ℂ). -/
theorem hasSum_l1_general (M : ℕ) [NeZero M] (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueM.l1Term M χ k) L1
      (SummationFilter.conditional ℕ) := by
  classical
  let f : ℕ → ℝ := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  let z : ℕ → ℂ := fun k : ℕ => χ (((k + 1 : ℕ)) : ZMod M)
  let C : ℝ := ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖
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
    exact bounded_partial_chi_succ_M M hM1 hχu n
  have hcau : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k • z k) :=
    hant.cauchySeq_series_mul_of_tendsto_zero_of_bounded (f := f) (z := z) hf0 hb
  have hsmul : ∀ k : ℕ, f k • z k = GlueM.l1Term M χ k := by
    intro k
    dsimp [f, z, GlueM.l1Term]
    rw [Complex.ofReal_div]
    rw [Complex.ofReal_one]
    have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by norm_num
    rw [hcast]
    rw [one_div]
    rw [div_eq_mul_inv]
    exact mul_comm (((k + 1 : ℕ) : ℂ)⁻¹) (χ (((k + 1 : ℕ)) : ZMod M))
  have hps : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k • z k) =
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, GlueM.l1Term M χ k) := by
    funext N
    apply Finset.sum_congr rfl
    intro k _
    exact hsmul k
  have hcau' : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, GlueM.l1Term M χ k) := by
    rwa [hps] at hcau
  obtain ⟨L1, hl⟩ := cauchySeq_tendsto_of_complete hcau'
  refine ⟨L1, ?_⟩
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, GlueM.l1Term M χ k)
      (SummationFilter.conditional ℕ).filter (𝓝 L1)
  rw [SummationFilter.conditional_filter_eq_map_range]
  rw [Filter.tendsto_map'_iff]
  simpa [Function.comp_def] using hl

/-- **hL1 для χ_{5p}**: ряд Σ χ_{−5p}(n)/n сходится (условно) — БЕЗ гипотез. -/
theorem hL1_hasSum_chi5p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueM.l1Term (5 * p) (GlueM.chi5pM p hp5) k) L1
      (SummationFilter.conditional ℕ) := by
  refine hasSum_l1_general (5 * p) ?_ (chi5pM_nontrivial p hp3 hp5)
  have := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

-- =====================================================================
-- §3. ЗАМЫКАНИЕ `GlueM.glue_m_formula_chi5p`: формула Дирихле для χ_{−5p}
--     (ряд-форма) БЕЗ гипотез
-- =====================================================================

/-- **ФОРМУЛА ДИРИХЛЕ ДЛЯ χ_{−5p} (ряд-форма, БЕЗУСЛОВНО)**: ряд
Σ χ_{−5p}(k+1)/(k+1) сходится к `l1DirichletValue (5p) χ_{5p}`
= −π·S5/(5p·√(5p)). Все прежние гипотезы каркаса glue_m закрыты:
h_fourier — §1 (порт на M), hL1 — §2 (порт признака Дирихле). -/
theorem glue_m_formula_chi5p_closed (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueM.l1Term (5 * p) (GlueM.chi5pM p hp5) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = GlueM.l1DirichletValue (5 * p) (GlueM.chi5pM p hp5) := by
  obtain ⟨L1, hL1⟩ := hL1_hasSum_chi5p p hp3 hp5
  exact ⟨L1, hL1, GlueM.glue_m_formula_chi5p p hp3 hp5
    (fun a ha1 haM => h_fourier_general (5 * p) ha1 haM) hL1⟩

-- =====================================================================
-- §4. h(−5p): определение (ℂ-форма Дирихле) и численная витрина p = 7
-- =====================================================================

/-- h(−5p) = −S5/(5p) — форма Дирихле для числа классов ℚ(√−5p). -/
def hMinus5P (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) : ℂ :=
  GlueM.hMinus5P p (K5pGround.p_ne_five hp3)

/-- S5 = Σ_{a mod 5p} χ_{−5p}(a)·a как ℤ-сумма (мост к `K5pGround.chi5p`). -/
theorem Ssum_chi5p_eq_zsum (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) :
    GlueM.Ssum (5 * p) (GlueM.chi5pM p hp5) =
      ((∑ i ∈ Finset.range (5 * p), K5pGround.chi5p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
  unfold GlueM.Ssum
  rw [← GlueM.sum_range_eq_sum_zmod (5 * p)
    (fun a => GlueM.chi5pM p hp5 a * (a.val : ℂ))]
  have hcast : ((∑ i ∈ Finset.range (5 * p), K5pGround.chi5p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) =
      ∑ i ∈ Finset.range (5 * p),
        ((K5pGround.chi5p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
    simpa using (map_sum (Int.castRingHom ℂ)
      (fun i : ℕ => K5pGround.chi5p p (i : ℤ) * (i : ℤ)) (Finset.range (5 * p)))
  rw [hcast]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < 5 * p := Finset.mem_range.mp hi
  rw [show ((i : ℕ) : ZMod (5 * p)).val = i by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]]
  rw [← chi5pC_eq_chi5pM p hp5 i]
  unfold K5pIdentity.chi5pC
  push_cast
  ring

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 7: Σ5 = −70 (ядро Lean, ℤ-сумма символов Лежандра). -/
theorem ssum_seven : (∑ i ∈ Finset.range (5 * 7),
    K5pGround.chi5p 7 (i : ℤ) * (i : ℤ)) = -70 := by
  decide

/-- ВИТРИНА p = 7: h(−35) = −(−70)/35 = 2. -/
theorem hMinus5P_seven : hMinus5P 7 (by norm_num) = 2 := by
  have hp5 : (7 : ℕ) ≠ 5 := by norm_num
  unfold hMinus5P GlueM.hMinus5P
  rw [Ssum_chi5p_eq_zsum 7 hp5, ssum_seven]
  norm_num

end Showcases

-- =====================================================================
-- §5. ζ-ФАКТОРИЗАЦИЯ: ζ_{K5p}(s) = ζ(s)·L(s, χ_{−5p}) на Re s > 1
-- =====================================================================

/-- Свёртка с 1 есть сумма по делителям: (1 ⍟ g)(n) = Σ_{d|n} g(d). -/
lemma one_convolution_apply (g : ℕ → ℂ) (n : ℕ) :
    ((1 : ℕ → ℂ) ⍟ g) n = ∑ d ∈ n.divisors, g d := by
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul]
  simpa using (Nat.sum_divisorsAntidiagonal' (M := ℂ) (fun a b => g b) (n := n))

/-- **Аналитический фактор-кирпич (общий модуль M)**: если коэффициенты
ζ_K совпадают со свёрткой 1 ⍟ χ (χ : MulChar (ZMod M) ℂ), то
ζ_K(s) = ζ(s)·L(s,χ) при Re s > 1 (порт
`AnalyticFactor.dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff` на χ
составного модуля). -/
theorem zeta_factor_general (M : ℕ) [NeZero M] {K : Type*} [Field K] [NumberField K]
    (χ : MulChar (ZMod M) ℂ)
    (hcoeff : ∀ {n : ℕ}, n ≠ 0 → AnalyticFactor.zetaCoeff K n =
      ∑ d ∈ n.divisors, χ ((d : ℕ) : ZMod M))
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      riemannZeta s * DirichletCharacter.LFunction χ s := by
  rw [AnalyticFactor.dedekindZeta_eq_LSeries_zetaCoeff]
  calc
    LSeries (AnalyticFactor.zetaCoeff K) s
        = LSeries ((1 : ℕ → ℂ) ⍟ (fun n : ℕ => χ ((n : ℕ) : ZMod M))) s := by
          refine LSeries_congr ?_ s
          intro n hn
          rw [hcoeff hn]
          exact (one_convolution_apply (fun d : ℕ => χ ((d : ℕ) : ZMod M)) n).symm
    _ = LSeries (1 : ℕ → ℂ) s * LSeries (fun n : ℕ => χ ((n : ℕ) : ZMod M)) s := by
          refine LSeries_convolution' ?_ ?_
          · exact (LSeriesSummable_one_iff).mpr hs
          · exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)
    _ = riemannZeta s * DirichletCharacter.LFunction χ s := by
          have hz : LSeries (1 : ℕ → ℂ) s = riemannZeta s := LSeries_one_eq_riemannZeta hs
          have hL : LSeries (fun n : ℕ => χ ((n : ℕ) : ZMod M)) s =
              DirichletCharacter.LFunction χ s := by
            rw [show (fun n : ℕ => χ ((n : ℕ) : ZMod M)) =
              fun n : ℕ => χ (n : ZMod M) from rfl]
            exact (DirichletCharacter.LFunction_eq_LSeries χ hs).symm
          rw [hz, hL]

/-- **(G6) для K5p**: ζ_{K5p}(s) = ζ(s)·L(s, χ_{−5p}) при Re s > 1 — из ЗАКРЫТОГО
коэффициентного тождества `K5pIdentity.coeff_identity_K5p_proved` (G5/Z-часть
конвейера полностью безусловна). -/
theorem zeta_factor_K5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp5 : p ≠ 5) :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (K5P p) s =
        riemannZeta s * DirichletCharacter.LFunction (GlueM.chi5pM p hp5) s := by
  intro s hs
  refine zeta_factor_general (5 * p) (GlueM.chi5pM p hp5) ?_ hs
  intro n hn
  rw [K5pIdentity.coeff_identity_K5p_proved p n hn]
  apply Finset.sum_congr rfl
  intro d _
  exact chi5pC_eq_chi5pM p hp5 d

-- =====================================================================
-- §6. ГЕОМЕТРИЯ K5p: единицы = ±1 ⟹ torsionOrder = 2; места (r1 = 0, r2 = 1);
--     regulator = 1 (порт ed19-механики param_full_close §4 на композит 5p)
-- =====================================================================

section Geometry

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℚ-базис (1, ω) поля K5p (локализация ℤ-базиса 𝓞). -/
noncomputable def qB : Module.Basis (Fin 2) ℚ (K5P p) :=
  (K5pBasisClose.obasis (p := p)).localizationLocalization ℚ (nonZeroDivisors ℤ) (K5P p)

@[simp] lemma qB_zero : qB (p := p) 0 = (1 : K5P p) := by
  simpa [qB] using (K5pBasisClose.coe_obasis_zero (p := p))

@[simp] lemma qB_one : qB (p := p) 1 = omegaK5 p := by
  simpa [qB] using (K5pBasisClose.coe_obasis_one (p := p))

/-- координаты в ℚ-базисе (1, ω): z = u + v·ω ⟹ (u, v). -/
lemma qB_repr_coord {z : K5P p} {u v : ℚ}
    (hz : z = u • (1 : K5P p) + v • omegaK5 p) :
    qB.repr z 0 = u ∧ qB.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : qB.repr z = c := by
    calc
      qB.repr z = qB.repr (u • (1 : K5P p) + v • omegaK5 p) := by rw [hz]
      _ = u • qB.repr (1 : K5P p) + v • qB.repr (omegaK5 p) := by
        rw [map_add, map_smul, map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show qB.repr (1 : K5P p) = Finsupp.single 0 (1 : ℚ) by
          rw [← qB_zero (p := p)]
          exact qB.repr_self 0]
        rw [show qB.repr (omegaK5 p) = Finsupp.single 1 (1 : ℚ) by
          rw [show omegaK5 p = qB 1 by exact (qB_one (p := p)).symm]
          exact qB.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- alg-форма координат = smul-форма. -/
lemma alg_coord_smul (a b : ℚ) :
    algebraMap ℚ (K5P p) a + algebraMap ℚ (K5P p) b * omegaK5 p =
      a • (1 : K5P p) + b • omegaK5 p := by
  rw [Algebra.smul_def, Algebra.smul_def]
  simp

/-- ω² = ω − c5 (рациональная форма). -/
lemma omegaK5_sq_map : omegaK5 p ^ 2 = omegaK5 p - algebraMap ℚ (K5P p) (c5 p : ℚ) :=
  K5pGround.omegaK5_sq (p := p)

/-- (u + v·ω)·ω = −c5·v + (u+v)·ω (координатное умножение на ω). -/
lemma mul_omega_coord (u v : ℚ) :
    (algebraMap ℚ (K5P p) u + algebraMap ℚ (K5P p) v * omegaK5 p) * omegaK5 p =
      algebraMap ℚ (K5P p) (-((c5 p : ℚ) * v)) +
        algebraMap ℚ (K5P p) (u + v) * omegaK5 p := by
  calc
    (algebraMap ℚ (K5P p) u + algebraMap ℚ (K5P p) v * omegaK5 p) * omegaK5 p
        = algebraMap ℚ (K5P p) u * omegaK5 p +
            algebraMap ℚ (K5P p) v * (omegaK5 p ^ 2) := by ring
    _ = algebraMap ℚ (K5P p) u * omegaK5 p + algebraMap ℚ (K5P p) v *
        (omegaK5 p - algebraMap ℚ (K5P p) (c5 p : ℚ)) := by
        rw [omegaK5_sq_map]
    _ = algebraMap ℚ (K5P p) (-((c5 p : ℚ) * v)) +
        algebraMap ℚ (K5P p) (u + v) * omegaK5 p := by
        rw [mul_sub]
        have hm : algebraMap ℚ (K5P p) v * algebraMap ℚ (K5P p) (c5 p : ℚ) =
            algebraMap ℚ (K5P p) ((c5 p : ℚ) * v) := by
          rw [← map_mul]
          congr 1
          ring
        rw [hm]
        rw [map_neg, map_add]
        ring

/-- Норма единицы x = a + b·ω: N(x) = a² + a·b + c5·b² (детерминант матрицы
левого умножения в ℚ-базисе (1, ω)). -/
lemma unit_norm_quad {x : (𝓞 (K5P p))ˣ} {a b : ℤ}
    (hab : (x : K5P p) = algebraMap ℚ (K5P p) (a : ℚ) +
      algebraMap ℚ (K5P p) (b : ℚ) * omegaK5 p) :
    Algebra.norm ℚ (x : K5P p) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c5 p : ℚ) * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det qB]
  have hsmul : (x : K5P p) = (a : ℚ) • (1 : K5P p) + (b : ℚ) • omegaK5 p := by
    calc
      (x : K5P p) = algebraMap ℚ (K5P p) (a : ℚ) +
          algebraMap ℚ (K5P p) (b : ℚ) * omegaK5 p := hab
      _ = (a : ℚ) • (1 : K5P p) + (b : ℚ) • omegaK5 p := alg_coord_smul (p := p) (a : ℚ) (b : ℚ)
  have hmul : (x : K5P p) * omegaK5 p =
      algebraMap ℚ (K5P p) (-((c5 p : ℚ) * (b : ℚ))) +
        algebraMap ℚ (K5P p) ((a : ℚ) + (b : ℚ)) * omegaK5 p := by
    rw [hab]
    exact mul_omega_coord (p := p) (a : ℚ) (b : ℚ)
  have hrx : qB.repr (x : K5P p) 0 = (a : ℚ) ∧ qB.repr (x : K5P p) 1 = (b : ℚ) :=
    qB_repr_coord hsmul
  have hrm : qB.repr ((x : K5P p) * omegaK5 p) 0 = -((c5 p : ℚ) * (b : ℚ)) ∧
      qB.repr ((x : K5P p) * omegaK5 p) 1 = (a : ℚ) + (b : ℚ) := by
    have hsm : (x : K5P p) * omegaK5 p =
        (-((c5 p : ℚ) * (b : ℚ))) • (1 : K5P p) + ((a : ℚ) + (b : ℚ)) • omegaK5 p :=
      hmul.trans (alg_coord_smul (p := p) (-((c5 p : ℚ) * (b : ℚ))) ((a : ℚ) + (b : ℚ)))
    exact qB_repr_coord hsm
  have hM : Algebra.leftMulMatrix qB (x : K5P p) =
      !![(a : ℚ), -((c5 p : ℚ) * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица 𝓞 K5p равна ±1: |N(x)| = 1, N = a²+ab+c5·b² ≥ 0 ⟹ N = 1;
4N = (2a+b)² + 5p·b² = 4 и 5p ≥ 15 ⟹ b = 0, a² = 1. -/
theorem unit_eq_one_or_neg_one (hp7 : 7 ≤ 5 * p) (x : (𝓞 (K5P p))ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases K5pGround.integral_basis_coord (p := p) (x : 𝓞 (K5P p)) with ⟨a, b, hab0⟩
  have hab : (x : K5P p) = algebraMap ℚ (K5P p) (a : ℚ) +
      algebraMap ℚ (K5P p) (b : ℚ) * omegaK5 p := by
    simpa using hab0
  have hN : Algebra.norm ℚ (x : K5P p) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c5 p : ℚ) * (b : ℚ) ^ 2 :=
    unit_norm_quad (p := p) hab
  have hnorm1 : |Algebra.norm ℚ (x : K5P p)| = 1 := by
    simpa using (NumberField.Units.norm (K := K5P p) x)
  have hc4 : (4 : ℚ) * (c5 p : ℚ) = ((5 * p : ℕ) : ℚ) + 1 := by
    exact_mod_cast (K5pGround.c5_mul4_eq (p := p) (Fact.out : p % 4 = 3))
  have h4' : (4 : ℚ) * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c5 p : ℚ) * (b : ℚ) ^ 2) =
      (2 * (a : ℚ) + (b : ℚ)) ^ 2 + ((5 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 := by
    nlinarith
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c5 p : ℚ) * (b : ℚ) ^ 2 = 1 := by
    have hp0 : 0 ≤ ((5 * p : ℕ) : ℚ) := by exact_mod_cast (Nat.zero_le (5 * p))
    have hS : 0 ≤ (2 * (a : ℚ) + (b : ℚ)) ^ 2 + ((5 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 := by
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ), hp0]
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c5 p : ℚ) * (b : ℚ) ^ 2 := by
      have hq4 : 0 ≤ (4 : ℚ) * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c5 p : ℚ) * (b : ℚ) ^ 2) := by
        nlinarith [h4', hS]
      nlinarith [hq4, (by norm_num : (0 : ℚ) < 4)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + ((5 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 = 4 := by
      calc
        (2 * (a : ℚ) + (b : ℚ)) ^ 2 + ((5 * p : ℕ) : ℚ) * (b : ℚ) ^ 2
            = 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (c5 p : ℚ) * (b : ℚ) ^ 2) := h4'.symm
        _ = 4 := by
          rw [hquad]
          norm_num
    have hle : ((5 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), h4]
    by_contra hb0
    have hcases : (1 : ℤ) ≤ b ∨ b ≤ -1 := by omega
    rcases hcases with hbpos | hbneg
    · have hbq : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hbpos
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) - 1)]
      have hp7q : (7 : ℚ) ≤ ((5 * p : ℕ) : ℚ) := by exact_mod_cast hp7
      have hp0 : 0 ≤ ((5 * p : ℕ) : ℚ) := by exact_mod_cast (Nat.zero_le (5 * p))
      nlinarith
    · have hbq : (b : ℚ) ≤ -1 := by exact_mod_cast hbneg
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) + 1)]
      have hp7q : (7 : ℚ) ≤ ((5 * p : ℕ) : ℚ) := by exact_mod_cast hp7
      have hp0 : 0 ≤ ((5 * p : ℕ) : ℚ) := by exact_mod_cast (Nat.zero_le (5 * p))
      nlinarith
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hquad
  have ha : a = 1 ∨ a = -1 := by
    rcases (sq_eq_one_iff.mp ha2) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rcases ha with ha1 | ha2'
  · left
    have hxK : (x : K5P p) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K5P p) = -1 := by
      rw [ha2'] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsion-элементы K5p: только ±1. -/
lemma torsion_eq_one_or_neg_one (hp7 : 7 ≤ 5 * p) (x : NumberField.Units.torsion (K5P p)) :
    (x : (𝓞 (K5P p))ˣ) = 1 ∨ (x : (𝓞 (K5P p))ˣ) = -1 :=
  unit_eq_one_or_neg_one hp7 x.1

/-- torsionOrder K5p = 2 (структура как в mathlib
`Units.torsionOrder_eq_two_of_odd_finrank`; классификация единиц § unit). -/
theorem torsionOrder_eq_two (hp7 : 7 ≤ 5 * p) :
    NumberField.Units.torsionOrder (K5P p) = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion (K5P p)) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one hp7 x

/-- гомоморфизм в ℝ сохраняет целые числа. -/
lemma ringHom_intCast_K5 (ρ : K5P p →+* ℝ) (n : ℤ) : ρ (n : K5P p) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom (K5P p))) (Int.castRingHom ℝ))

/-- нет вещественных вложений K5p: (2ω−1)² = −5p < 0. -/
lemma no_real_embedding_K5 (φ : K5P p →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) :
    False := by
  let ρ : K5P p →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omegaK5 p - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omegaK5 p - 1))
  have hEq : (2 * omegaK5 p - 1) ^ 2 = -(((5 * p : ℕ)) : K5P p) := by
    calc
      (2 * omegaK5 p - 1) ^ 2 = algebraMap ℚ (K5P p) (-(((5 * p : ℕ)) : ℚ)) :=
        K5pGround.deltaK5_sq_neg (p := p)
      _ = -(algebraMap ℚ (K5P p) (((5 * p : ℕ)) : ℚ)) := by rw [map_neg]
      _ = -((((5 * p : ℕ)) : ℕ) : K5P p) := by
        rw [K5pGround.natCast_eq_ratCast (p := p) (5 * p)]
  have hρp : ρ (((5 * p : ℕ)) : K5P p) = (((5 * p : ℕ)) : ℝ) := by
    calc
      ρ (((5 * p : ℕ)) : K5P p) = ρ ((((5 * p : ℕ) : ℤ) : K5P p)) := by simp
      _ = ((((5 * p : ℕ) : ℤ)) : ℝ) := ringHom_intCast_K5 (p := p) ρ ((5 * p : ℕ) : ℤ)
      _ = (((5 * p : ℕ)) : ℝ) := by simp
  have hneg : ρ ((2 * omegaK5 p - 1) ^ 2) = -((((5 * p : ℕ)) : ℝ)) := by
    rw [hEq, map_neg, hρp]
  have hp0 : 0 < (((5 * p : ℕ)) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))
  linarith

/-- вещественных бесконечных мест нет: nrRealPlaces = 0. -/
lemma nrRealPlaces_zero_K5 : NumberField.InfinitePlace.nrRealPlaces (K5P p) = 0 := by
  classical
  haveI : IsEmpty {φ : K5P p →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    ⟨fun ⟨φ, hφ⟩ => no_real_embedding_K5 φ hφ⟩
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K5P p)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место: nrComplexPlaces = 1
(0 + 2·r₂ = [K5p : ℚ] = 2). -/
lemma nrComplexPlaces_one_K5 : NumberField.InfinitePlace.nrComplexPlaces (K5P p) = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K5P p)
  rw [nrRealPlaces_zero_K5 (p := p), K5pGround.finrank_K5P (p := p)] at h
  omega

/-- регулятор K5p = 1: одно бесконечное место ⟹ rank = 0; матрица регулятора
индексирована пустым типом, детерминант = 1. -/
theorem regulator_eq_one_K5 : NumberField.Units.regulator (K5P p) = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace (K5P p)) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [nrRealPlaces_zero_K5 (p := p), nrComplexPlaces_one_K5 (p := p)]
  let e0 : NumberField.InfinitePlace (K5P p) ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace (K5P p) := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace (K5P p), w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace (K5P p) // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  have hrank : NumberField.Units.rank (K5P p) = 0 := by
    change Fintype.card (NumberField.InfinitePlace (K5P p)) - 1 = 0
    rw [hcard]
  haveI : IsEmpty (Fin (NumberField.Units.rank (K5P p))) := by
    rw [hrank]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace (K5P p) // w ≠ w'} ≃
      Fin (NumberField.Units.rank (K5P p)) := Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K5P p) w' e]
  simp

/-- discr K5p = −5p (закрыто в `K5pBasisClose`). -/
theorem discr_eq_neg_five_mul :
    NumberField.discr (K5P p) = -(((5 * p : ℕ)) : ℤ) :=
  K5pBasisClose.discr_K5P (p := p)

end Geometry

-- =====================================================================
-- §7. residue ζ_{K5p} И СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ L(1, χ_{−5p}) = π·h/√(5p)
-- =====================================================================

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- (а) residue ζ_{K5p} = π·h(K5p)/√(5p) при геометрических данных
(torsionOrder = 2, regulator = 1, r1 = 0, r2 = 1; discr = −5p — теорема). -/
theorem residue_K5p (htor : NumberField.Units.torsionOrder (K5P p) = 2)
    (hreg : NumberField.Units.regulator (K5P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K5P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K5P p) = 1) :
    NumberField.dedekindZeta_residue (K5P p) =
      (Real.pi * (NumberField.classNumber (K5P p) : ℝ)) / Real.sqrt (((5 * p : ℕ)) : ℝ) := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [hr0, hr1, hreg, htor]
  have hdiscr_abs : |(NumberField.discr (K5P p) : ℝ)| = (((5 * p : ℕ)) : ℝ) := by
    rw [discr_eq_neg_five_mul (p := p), Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiscr_abs]
  have hsqrt : Real.sqrt (((5 * p : ℕ)) : ℝ) ≠ 0 := by
    apply (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  norm_num
  field_simp [hsqrt]

/-- (G7) **СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ для K5p**: при факторизации
ζ_{K5p} = ζ·L(χ_{−5p}) на Re s > 1 и геометрии:
L(1, χ_{−5p}) = π·h(K5p)/√(5p) (умножение пределов s → 1⁺; порт
`ParamFinal.special_value_param` на композит 5p). -/
theorem special_value_K5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp5 : p ≠ 5)
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (K5P p) s =
      riemannZeta s * DirichletCharacter.LFunction (GlueM.chi5pM p hp5) s)
    (htor : NumberField.Units.torsionOrder (K5P p) = 2)
    (hreg : NumberField.Units.regulator (K5P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K5P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K5P p) = 1) :
    DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K5P p) : ℂ) /
        (Real.sqrt (((5 * p : ℕ)) : ℝ) : ℂ) := by
  classical
  have hχ1 : GlueM.chi5pM p hp5 ≠ 1 :=
    chi5pM_ne_one p (Fact.out : p % 4 = 3) hp5
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (GlueM.chi5pM p hp5)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (GlueM.chi5pM p hp5) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (GlueM.chi5pM p hp5)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (GlueM.chi5pM p hp5) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1)) :=
    hLnhds.comp HurwitzS1.tendsto_ofReal_nhdsGT_one
  have hz : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    riemannZeta_residue_one.comp HurwitzS1.tendsto_ofReal_nhdsGT_one_ne
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (GlueM.chi5pM p hp5) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta (K5P p) (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (GlueM.chi5pM p hp5) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hresT : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta (K5P p) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue (K5P p) : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (K5P p))
  have hres_eq : ((NumberField.dedekindZeta_residue (K5P p) : ℝ) : ℂ) =
      DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1 :=
    tendsto_nhds_unique (hresT.congr' heq) hmul
  rw [residue_K5p (p := p) htor hreg hr0 hr1] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

-- =====================================================================
-- §8. АБЕЛЬ-МОСТ НА СОСТАВНОМ МОДУЛЕ: L(1,χ) = сумма ряда Σ χ(n)/n
--     (порт LFunctionBridge на MulChar (ZMod M); все оценки модуль-нейтральны)
-- =====================================================================

section Abel

variable {M : ℕ} [NeZero M]

/-- n-й член ряда Дирихле: χ(n)·n^{−s} (s : ℝ; n = 0-член нулевой при s > 0). -/
def dtermM (χ : MulChar (ZMod M) ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  χ ((n : ℕ) : ZMod M) * (((n : ℝ) ^ (-s) : ℝ) : ℂ)

/-- частичная сумма Σ_{n<N} χ(n)·n^{−s}. -/
def dpartM (χ : MulChar (ZMod M) ℂ) (s : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, dtermM χ s n

/-- значение ряда Дирихле (tsum). -/
def dsumM (χ : MulChar (ZMod M) ℂ) (s : ℝ) : ℂ :=
  ∑' n : ℕ, dtermM χ s n

/-- l1-частичные суммы (s = 1, k-индексация n = k+1). -/
def l1partialM (χ : MulChar (ZMod M) ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, GlueM.l1Term M χ k

/-- константа ограниченности частичных сумм χ. -/
def chiBoundM (χ : MulChar (ZMod M) ℂ) : ℝ :=
  ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖

lemma chiBoundM_nonneg (χ : MulChar (ZMod M) ℂ) : 0 ≤ chiBoundM χ :=
  Finset.sum_nonneg (fun m _ => norm_nonneg _)

lemma chi_partial_boundM {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) (K : ℕ) :
    ‖∑ i ∈ Finset.range K, χ ((i : ℕ) : ZMod M)‖ ≤ chiBoundM χ := by
  unfold chiBoundM
  exact bounded_partial_chi_M M hχu K

/-- почленное равенство: `dtermM` = `LSeries.term`. -/
lemma dtermM_eq_LSeries_term (hM1 : 1 < M) (χ : MulChar (ZMod M) ℂ) (s : ℝ) (n : ℕ) :
    dtermM χ s n = LSeries.term (fun x : ℕ => χ (x : ZMod M)) (s : ℂ) n := by
  rw [LSeries.term_def₀ (f := fun x : ℕ => χ (x : ZMod M)) (s := (s : ℂ)) (n := n)
    (by simpa using GlueM.chi_zero M hM1 χ)]
  unfold dtermM
  have hc : (((n : ℝ) ^ (-s) : ℝ) : ℂ) = ((n : ℂ) ^ (-(s : ℂ))) := by
    have h1 := Complex.ofReal_cpow (x := (n : ℝ)) (y := -s) (by positivity : 0 ≤ (n : ℝ))
    simpa using h1
  rw [hc]

lemma dsumM_eq_LSeries (hM1 : 1 < M) (χ : MulChar (ZMod M) ℂ) (s : ℝ) :
    dsumM χ s = LSeries (fun x : ℕ => χ (x : ZMod M)) (s : ℂ) := by
  unfold dsumM LSeries
  exact tsum_congr (fun n => dtermM_eq_LSeries_term hM1 χ s n)

/-- **МОСТ В ОБЛАСТИ СХОДИМОСТИ**: при 1 < s: L(χ,(s:ℂ)) = D(s). -/
lemma lfunction_eq_dsumM (hM1 : 1 < M) (χ : MulChar (ZMod M) ℂ) {s : ℝ} (hs : 1 < s) :
    DirichletCharacter.LFunction χ (s : ℂ) = dsumM χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries (χ := χ) (s := (s : ℂ)) (by simpa using hs)]
  rw [dsumM_eq_LSeries hM1 χ s]

lemma summable_dtermM (hM1 : 1 < M) (χ : MulChar (ZMod M) ℂ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => dtermM χ s n) := by
  rw [summable_congr (fun n => dtermM_eq_LSeries_term hM1 χ s n)]
  exact ZMod.LSeriesSummable_of_one_lt_re (Φ := fun a : ZMod M => χ a) (s := (s : ℂ))
    (by simpa using hs)

lemma tendsto_dpartM_dsumM (hM1 : 1 < M) (χ : MulChar (ZMod M) ℂ) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N : ℕ => dpartM χ s N) atTop (𝓝 (dsumM χ s)) := by
  change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, dtermM χ s i) atTop
    (𝓝 (∑' i : ℕ, dtermM χ s i))
  have hsm : Summable (fun n : ℕ => dtermM χ s n) := summable_dtermM hM1 χ hs
  exact hsm.hasSum.tendsto_sum_nat

/-- непрерывность L(χ, ·) в s = 1 при χ ≠ 1. -/
lemma tendsto_lfunctionM_one {χ : MulChar (ZMod M) ℂ} (hχ1 : χ ≠ 1) :
    Tendsto (fun s : ℝ => DirichletCharacter.LFunction χ (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction χ (1 : ℂ))) :=
  (DirichletCharacter.differentiableAt_LFunction χ (1 : ℂ) (Or.inr hχ1)).continuousAt.tendsto.comp
    HurwitzS1.tendsto_ofReal_nhdsGT_one

/-- ⭐ **АБЕЛЬ-ПРЕДЕЛ (аналитическая сторона)** для χ составного модуля. -/
lemma lfunction_limit_dsumM (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ} (hχ1 : χ ≠ 1) :
    Tendsto (fun s : ℝ => dsumM χ s) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction χ (1 : ℂ))) := by
  have hEv : (fun s : ℝ => dsumM χ s) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ => DirichletCharacter.LFunction χ (s : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (lfunction_eq_dsumM hM1 χ hs).symm
  exact (Filter.tendsto_congr' hEv).2 (tendsto_lfunctionM_one hχ1)

/-- n-член в скалярной форме: `χ(n)·n^{−s} = n^{−s} • χ(n)`. -/
lemma dtermM_smul (χ : MulChar (ZMod M) ℂ) (s : ℝ) (n : ℕ) :
    dtermM χ s n = (((n : ℝ) ^ (-s) : ℝ)) • χ ((n : ℕ) : ZMod M) := by
  unfold dtermM
  rw [mul_comm]
  rw [Algebra.smul_def]
  rfl

/-- **Абелева оценка** на составном модуле (через общую
`LFunctionBridge.abel_sum_bound`). -/
lemma abel_bound_dtermM {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) {s : ℝ} (hs0 : 0 ≤ s)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ‖∑ i ∈ Ico m n, dtermM χ s i‖ ≤ 2 * chiBoundM χ * ((m : ℝ) ^ (-s)) := by
  have hconv : (∑ i ∈ Ico m n, dtermM χ s i) =
      ∑ i ∈ Ico m n, (((i : ℝ) ^ (-s) : ℝ)) • χ ((i : ℕ) : ZMod M) := by
    apply Finset.sum_congr rfl
    intro i _
    exact dtermM_smul χ s i
  rw [hconv]
  exact LFunctionBridge.abel_sum_bound (z := fun i : ℕ => χ ((i : ℕ) : ZMod M))
    (C := chiBoundM χ) (chiBoundM_nonneg χ) (chi_partial_boundM hχu) s hs0 hm hmn

/-- разность частичных сумм как хвостовая сумма. -/
lemma dpartM_sub_eq_sum_Ico (χ : MulChar (ZMod M) ℂ) (s : ℝ) {N M' : ℕ} (h : N ≤ M') :
    dpartM χ s M' - dpartM χ s N = ∑ i ∈ Ico N M', dtermM χ s i := by
  unfold dpartM
  calc
    (∑ n ∈ range M', dtermM χ s n) - ∑ n ∈ range N, dtermM χ s n
        = ((∑ n ∈ range N, dtermM χ s n) +
            ∑ x ∈ range (M' - N), dtermM χ s (N + x)) -
            ∑ n ∈ range N, dtermM χ s n := by
            have hM : N + (M' - N) = M' := by omega
            have hsp := Finset.sum_range_add (fun n : ℕ => dtermM χ s n) N (M' - N)
            conv_lhs => rw [← hM]
            rw [hsp]
    _ = ∑ x ∈ range (M' - N), dtermM χ s (N + x) := by abel
    _ = ∑ i ∈ Ico N M', dtermM χ s i :=
          LFunctionBridge.sum_range_shift_Ico (fun i : ℕ => dtermM χ s i) h

lemma abel_tail_boundM {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) {s : ℝ} (hs0 : 0 ≤ s)
    {N M' : ℕ} (hN : 1 ≤ N) (h : N ≤ M') :
    ‖dpartM χ s M' - dpartM χ s N‖ ≤ 2 * chiBoundM χ * ((N : ℝ) ^ (-s)) := by
  rw [dpartM_sub_eq_sum_Ico χ s h]
  by_cases hlt : N < M'
  · exact abel_bound_dtermM hχu hs0 hN hlt
  · have hEq : M' = N := le_antisymm (le_of_not_gt hlt) h
    subst M'
    simp
    exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (chiBoundM_nonneg χ))
      (LFunctionBridge.rpow_nonneg_nat s N)

/-- поточечный хвост: `‖D(s) − P_N(s)‖ ≤ 2C·N^{−s}` при 1 < s. -/
lemma dsumM_sub_dpartM_bound {χ : MulChar (ZMod M) ℂ}
    (hM1 : 1 < M) (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1)
    {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 1 ≤ N) :
    ‖dsumM χ s - dpartM χ s N‖ ≤ 2 * chiBoundM χ * ((N : ℝ) ^ (-s)) := by
  have hc : Tendsto (fun _ : ℕ => dpartM χ s N) atTop (𝓝 (dpartM χ s N)) := tendsto_const_nhds
  have hlim : Tendsto (fun M' : ℕ => dpartM χ s M' - dpartM χ s N) atTop
      (𝓝 (dsumM χ s - dpartM χ s N)) :=
    (tendsto_dpartM_dsumM hM1 χ hs).sub hc
  have hlimN : Tendsto (fun M' : ℕ => ‖dpartM χ s M' - dpartM χ s N‖) atTop
      (𝓝 ‖dsumM χ s - dpartM χ s N‖) := hlim.norm
  have hbnd : ∀ᶠ M' : ℕ in atTop,
      ‖dpartM χ s M' - dpartM χ s N‖ ≤ 2 * chiBoundM χ * ((N : ℝ) ^ (-s)) := by
    rw [eventually_atTop]
    refine ⟨N, ?_⟩
    intro M' hM'
    exact abel_tail_boundM hχu (by linarith : 0 ≤ s) hN hM'
  have hc2 : Tendsto (fun _ : ℕ => (2 * chiBoundM χ) * ((N : ℝ) ^ (-s))) atTop
      (𝓝 ((2 * chiBoundM χ) * ((N : ℝ) ^ (-s)))) := tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlimN hc2 hbnd

lemma dtermM_zero (χ : MulChar (ZMod M) ℂ) {s : ℝ} (hs : 0 < s) : dtermM χ s 0 = 0 := by
  unfold dtermM
  simp [Real.zero_rpow (by linarith : -s ≠ 0)]

lemma dtermM_one_succ_eq_l1Term (χ : MulChar (ZMod M) ℂ) (k : ℕ) :
    dtermM χ 1 (k + 1) = GlueM.l1Term M χ k := by
  unfold dtermM GlueM.l1Term
  have hb : ((((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) = (1 : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    have hk0 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg (le_of_lt hk0), Real.rpow_one]
    rw [one_div]
    have hcast : (((k + 1 : ℕ) : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by norm_num
    rw [← hcast, Complex.ofReal_inv]
  rw [hb]
  rw [div_eq_mul_inv]
  ring

lemma dpartM_one_succ_eq_l1partial (χ : MulChar (ZMod M) ℂ) (N : ℕ) :
    dpartM χ 1 (N + 1) = l1partialM χ N := by
  unfold dpartM l1partialM
  rw [Finset.sum_range_succ']
  rw [dtermM_zero χ (by norm_num : (0 : ℝ) < 1)]
  simp
  apply Finset.sum_congr rfl
  intro k _
  exact dtermM_one_succ_eq_l1Term χ k

lemma tendsto_l1partialM {χ : MulChar (ZMod M) ℂ} {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueM.l1Term M χ k) L1 (SummationFilter.conditional ℕ)) :
    Tendsto (fun N : ℕ => l1partialM χ N) atTop (𝓝 L1) := by
  have h' : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, GlueM.l1Term M χ k)
      (SummationFilter.conditional ℕ).filter (𝓝 L1) := hL1
  rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at h'
  simpa [l1partialM, Function.comp_def] using h'

lemma tendsto_dtermM_nhdsGT (χ : MulChar (ZMod M) ℂ) (n : ℕ) :
    Tendsto (fun s : ℝ => dtermM χ s n) (𝓝[>] (1 : ℝ)) (𝓝 (dtermM χ 1 n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hz : (fun s : ℝ => dtermM χ s 0) =ᶠ[𝓝[>] (1 : ℝ)] fun _ : ℝ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact dtermM_zero χ (by have hs1 : 1 < s := hs; linarith)
    have h0 : dtermM χ 1 0 = 0 := dtermM_zero χ (by norm_num : (0 : ℝ) < 1)
    rw [h0]
    exact tendsto_const_nhds.congr' hz.symm
  · rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
    have ha : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcont : ContinuousAt (fun s : ℝ => ((k + 1 : ℕ) : ℝ) ^ (-s)) (1 : ℝ) := by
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
    have hgoal : Tendsto (fun s : ℝ => χ ((k + 1 : ℕ) : ZMod M) *
        ((((k + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) (𝓝[>] (1 : ℝ))
        (𝓝 (χ ((k + 1 : ℕ) : ZMod M) *
          ((((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul hpow
    simpa [dtermM] using hgoal

lemma tendsto_dpartM_nhdsGT (χ : MulChar (ZMod M) ℂ) (N : ℕ) :
    Tendsto (fun s : ℝ => dpartM χ s N) (𝓝[>] (1 : ℝ)) (𝓝 (dpartM χ 1 N)) := by
  induction N with
  | zero =>
      have hz : (fun s : ℝ => dpartM χ s 0) = fun _ : ℝ => (0 : ℂ) := by
        funext s
        simp [dpartM]
      rw [hz]
      simpa [dpartM] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)))
  | succ N ih =>
      have hsplit : (fun s : ℝ => dpartM χ s (N + 1)) =
          fun s : ℝ => dpartM χ s N + dtermM χ s N := by
        funext s
        unfold dpartM
        rw [Finset.sum_range_succ]
      have hval : dpartM χ 1 (N + 1) = dpartM χ 1 N + dtermM χ 1 N := by
        unfold dpartM
        rw [Finset.sum_range_succ]
      rw [hsplit, hval]
      exact ih.add (tendsto_dtermM_nhdsGT χ N)

/-- ⭐ **АБЕЛЬ-ТЕОРЕМА (ε/3-сборка) на составном модуле**: из сходимости l1-ряда
следует `lim_{s→1⁺} D(s) = L1`. -/
theorem abel_tendstoM (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueM.l1Term M χ k) L1 (SummationFilter.conditional ℕ)) :
    Tendsto (fun s : ℝ => dsumM χ s) (𝓝[>] (1 : ℝ)) (𝓝 L1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with s
    exact lt_of_lt_of_le hb (norm_nonneg (dsumM χ s - L1))
  · intro b hb
    have hb3 : 0 < b / 3 := by positivity
    have hevJ : ∀ᶠ J : ℕ in atTop, ‖l1partialM χ J - L1‖ < b / 3 := by
      have hnear : ∀ᶠ y : ℂ in 𝓝 L1, ‖y - L1‖ < b / 3 := by
        rw [Metric.eventually_nhds_iff]
        exact ⟨b / 3, hb3, fun y hy => by simpa [dist_eq_norm] using hy⟩
      exact (tendsto_l1partialM hL1).eventually hnear
    have hfun : (fun J : ℕ => ((J + 1 : ℕ) : ℝ)⁻¹) =
        fun J : ℕ => (1 : ℝ) / ((J : ℝ) + 1) := by
      funext J
      rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div]
    have hbase : Tendsto (fun J : ℕ => ((J + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      rw [hfun]
      exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht0 : Tendsto (fun J : ℕ => (2 * chiBoundM χ) * ((J + 1 : ℕ) : ℝ)⁻¹) atTop
        (𝓝 (0 : ℝ)) := by
      simpa using (Filter.Tendsto.const_mul (2 * chiBoundM χ) hbase)
    have hevT : ∀ᶠ J : ℕ in atTop, (2 * chiBoundM χ) * ((J + 1 : ℕ) : ℝ)⁻¹ < b / 3 :=
      (tendsto_order.1 ht0).2 (b / 3) hb3
    have hboth : ∀ᶠ J : ℕ in atTop,
        ‖l1partialM χ J - L1‖ < b / 3 ∧
          (2 * chiBoundM χ) * ((J + 1 : ℕ) : ℝ)⁻¹ < b / 3 := hevJ.and hevT
    rcases (eventually_atTop.1 hboth) with ⟨J0, hJ0⟩
    have hJ0' : ‖l1partialM χ J0 - L1‖ < b / 3 ∧
        (2 * chiBoundM χ) * ((J0 + 1 : ℕ) : ℝ)⁻¹ < b / 3 := hJ0 J0 le_rfl
    have hcont : Tendsto (fun s : ℝ => dpartM χ s (J0 + 1)) (𝓝[>] (1 : ℝ))
        (𝓝 (dpartM χ 1 (J0 + 1))) := tendsto_dpartM_nhdsGT χ (J0 + 1)
    have hevS : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
        ‖dpartM χ s (J0 + 1) - dpartM χ 1 (J0 + 1)‖ < b / 3 := by
      have hnear : ∀ᶠ y : ℂ in 𝓝 (dpartM χ 1 (J0 + 1)),
          ‖y - dpartM χ 1 (J0 + 1)‖ < b / 3 := by
        rw [Metric.eventually_nhds_iff]
        exact ⟨b / 3, hb3, fun y hy => by simpa [dist_eq_norm] using hy⟩
      exact hcont.eventually hnear
    filter_upwards [self_mem_nhdsWithin, hevS] with s hs1 hsClose
    have hsgt : 1 < s := hs1
    have hb0 : 1 ≤ J0 + 1 := by omega
    have htailB : ‖dsumM χ s - dpartM χ s (J0 + 1)‖ ≤
        2 * chiBoundM χ * (((J0 + 1 : ℕ) : ℝ) ^ (-s)) :=
      dsumM_sub_dpartM_bound hM1 hχu hsgt (J0 + 1) hb0
    have hmonoR : (((J0 + 1 : ℕ) : ℝ) ^ (-s)) ≤
        (((J0 + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
      have hb1 : 1 ≤ ((J0 + 1 : ℕ) : ℝ) := by exact_mod_cast hb0
      exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith : -s ≤ -(1 : ℝ))
    have hinv : (((J0 + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) = ((J0 + 1 : ℕ) : ℝ)⁻¹ :=
      LFunctionBridge.rpow_neg_one_eq_inv (by positivity : 0 ≤ ((J0 + 1 : ℕ) : ℝ))
    have htailC : ‖dsumM χ s - dpartM χ s (J0 + 1)‖ < b / 3 := by
      calc
        ‖dsumM χ s - dpartM χ s (J0 + 1)‖ ≤
            2 * chiBoundM χ * (((J0 + 1 : ℕ) : ℝ) ^ (-s)) := htailB
        _ ≤ 2 * chiBoundM χ * (((J0 + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hmonoR
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (chiBoundM_nonneg χ))
        _ = 2 * chiBoundM χ * ((J0 + 1 : ℕ) : ℝ)⁻¹ := by rw [hinv]
        _ < b / 3 := hJ0'.2
    have hval1 : ‖dpartM χ 1 (J0 + 1) - L1‖ < b / 3 := by
      rw [dpartM_one_succ_eq_l1partial χ J0]
      exact hJ0'.1
    have hT1 : ‖dsumM χ s - L1‖ ≤
        ‖dsumM χ s - dpartM χ s (J0 + 1)‖ + ‖dpartM χ s (J0 + 1) - L1‖ := by
      simpa [dist_eq_norm] using (dist_triangle (dsumM χ s) (dpartM χ s (J0 + 1)) L1)
    have hT2 : ‖dpartM χ s (J0 + 1) - L1‖ ≤
        ‖dpartM χ s (J0 + 1) - dpartM χ 1 (J0 + 1)‖ + ‖dpartM χ 1 (J0 + 1) - L1‖ := by
      simpa [dist_eq_norm] using
        (dist_triangle (dpartM χ s (J0 + 1)) (dpartM χ 1 (J0 + 1)) L1)
    nlinarith [hT1, hT2, htailC, hsClose, hval1]

/-- **МОСТ LFunction↔ряд на составном модуле**: L(χ,1) = L1 (сумма условного
ряда Σ χ(n)/n) — единственность предела: Абель-предел (аналитическая сторона)
и Абель-теорема (сторона ряда). -/
theorem lfunction_bridge_M (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueM.l1Term M χ k) L1 (SummationFilter.conditional ℕ)) :
    DirichletCharacter.LFunction χ 1 = L1 := by
  have hχ1 : χ ≠ 1 := by
    intro h
    rcases hχu with ⟨b, hbu, hb⟩
    have h1 := congrArg (fun (f : MulChar (ZMod M) ℂ) => f b) h
    exact hb (by simpa [MulChar.one_apply hbu] using h1)
  exact tendsto_nhds_unique (lfunction_limit_dsumM hM1 hχ1) (abel_tendstoM hM1 hχu hL1)

end Abel

/-- **МОСТ для χ_{−5p}**: L(1, χ_{−5p}) = сумма ряда Дирихле (безусловно). -/
theorem lfunction_bridge_chi5p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5)
    {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueM.l1Term (5 * p) (GlueM.chi5pM p hp5) k) L1
      (SummationFilter.conditional ℕ)) :
    DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1 = L1 :=
  lfunction_bridge_M (M := 5 * p)
    (by have := Nat.Prime.two_le (Fact.out : p.Prime); omega)
    (chi5pM_nontrivial p hp3 hp5) hL1

-- =====================================================================
-- §9. 🏆 ГЛАВНАЯ ТЕОРЕМА: classNumber (K5P p) = h(−5p) = −S5/(5p)
-- =====================================================================

/-- 🏆🏆 **ФИНАЛ K5p**: для ЛЮБОГО простого p ≡ 3 (mod 4)
(в частности p ≥ 7; случай p = 3 тоже покрыт — ℚ(√−15), h = 2):
classNumber ℚ(√−5p) = h(−5p) = −S5/(5p), S5 = Σ_{a mod 5p} χ_{−5p}(a)·a.

Путь: ζ_{K5p} = ζ·L(χ_{−5p}) (§5, из закрытого коэффици. тождества k5p_identity)
⟹ special value L(1,χ) = π·h/√(5p) (§7); формула Дирихле ряд-формы
(§1-§3) + Абель-мост (§8) дают L(1,χ) = −π·S5/(5p√(5p)) ⟹ сравнение. -/
theorem main_theorem_K5p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (NumberField.classNumber (K5P p) : ℂ) = hMinus5P p (Fact.out : p % 4 = 3) := by
  have hp3 : p % 4 = 3 := Fact.out
  have hp5 : p ≠ 5 := K5pGround.p_ne_five hp3
  obtain ⟨L1, hL1, hval⟩ := glue_m_formula_chi5p_closed p hp3 hp5
  have hAbel : DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1 = L1 :=
    lfunction_bridge_chi5p p hp3 hp5 hL1
  have hspec : DirichletCharacter.LFunction (GlueM.chi5pM p hp5) 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K5P p) : ℂ) /
        (Real.sqrt (((5 * p : ℕ)) : ℝ) : ℂ) :=
    special_value_K5p p hp5 (zeta_factor_K5p p hp5)
      (torsionOrder_eq_two (p := p) (by
        have := Nat.Prime.two_le (Fact.out : p.Prime); omega))
      (regulator_eq_one_K5 (p := p)) (nrRealPlaces_zero_K5 (p := p))
      (nrComplexPlaces_one_K5 (p := p))
  have hval' : L1 = (Real.pi : ℂ) * GlueM.hMinus5P p hp5 /
      (Real.sqrt (((5 * p : ℕ)) : ℝ) : ℂ) := by
    rw [hval]
    exact GlueM.l1DirichletValue_chi5p_eq_pi_hminus p hp5
  have heq : (Real.pi : ℂ) * (NumberField.classNumber (K5P p) : ℂ) /
        (Real.sqrt (((5 * p : ℕ)) : ℝ) : ℂ) =
      (Real.pi : ℂ) * GlueM.hMinus5P p hp5 /
        (Real.sqrt (((5 * p : ℕ)) : ℝ) : ℂ) := by
    rw [← hspec, hAbel, hval']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt (((5 * p : ℕ)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  field_simp [hpi, hs] at heq
  exact heq

-- =====================================================================
-- §10. ЧИСЛЕННЫЕ ВИТРИНЫ: p = 3, 7, 19 (h(−15) = 2, h(−35) = 2, h(−95) = 8)
-- =====================================================================

section Numeric

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 3: Σ5 = −30 (ядро Lean, ℤ-сумма символов Лежандра). -/
theorem ssum_three :
    (∑ i ∈ Finset.range (5 * 3), K5pGround.chi5p 3 (i : ℤ) * (i : ℤ)) = -30 := by
  decide

/-- ВИТРИНА p = 3: h(−15) = −(−30)/15 = 2. -/
theorem hMinus5P_three : hMinus5P 3 (by norm_num) = 2 := by
  have hp5 : (3 : ℕ) ≠ 5 := by norm_num
  unfold hMinus5P GlueM.hMinus5P
  rw [Ssum_chi5p_eq_zsum 3 hp5, ssum_three]
  norm_num

/-- ВИТРИНА p = 3: classNumber ℚ(√−15) = 2 (ср. k5p_ground: h(−15) = 2). -/
theorem classNumber_K5P_three : (NumberField.classNumber (K5P 3) : ℂ) = 2 := by
  rw [main_theorem_K5p (p := 3)]
  have hbridge : hMinus5P 3 (Fact.out : 3 % 4 = 3) = hMinus5P 3 (by norm_num) :=
    congrArg (fun h => hMinus5P 3 h) (Subsingleton.elim _ _)
  rw [hbridge, hMinus5P_three]

/-- ВИТРИНА p = 7: classNumber ℚ(√−35) = 2 (h(−35) = 2). -/
theorem classNumber_K5P_seven : (NumberField.classNumber (K5P 7) : ℂ) = 2 := by
  rw [main_theorem_K5p (p := 7)]
  have hbridge : hMinus5P 7 (Fact.out : 7 % 4 = 3) = hMinus5P 7 (by norm_num) :=
    congrArg (fun h => hMinus5P 7 h) (Subsingleton.elim _ _)
  rw [hbridge, hMinus5P_seven]

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 19: Σ5 = −760 (ядро Lean, ℤ-сумма символов Лежандра). -/
theorem ssum_nineteen :
    (∑ i ∈ Finset.range (5 * 19), K5pGround.chi5p 19 (i : ℤ) * (i : ℤ)) = -760 := by
  decide

/-- ВИТРИНА p = 19: h(−95) = −(−760)/95 = 8. -/
theorem hMinus5P_nineteen : hMinus5P 19 (by norm_num) = 8 := by
  have hp5 : (19 : ℕ) ≠ 5 := by norm_num
  unfold hMinus5P GlueM.hMinus5P
  rw [Ssum_chi5p_eq_zsum 19 hp5, ssum_nineteen]
  norm_num

/-- ВИТРИНА p = 19: classNumber ℚ(√−95) = 8 (h(−95) = 8). -/
theorem classNumber_K5P_nineteen : (NumberField.classNumber (K5P 19) : ℂ) = 8 := by
  rw [main_theorem_K5p (p := 19)]
  have hbridge : hMinus5P 19 (Fact.out : 19 % 4 = 3) = hMinus5P 19 (by norm_num) :=
    congrArg (fun h => hMinus5P 19 h) (Subsingleton.elim _ _)
  rw [hbridge, hMinus5P_nineteen]

end Numeric

-- =====================================================================
-- АУДИТ ЗАВИСИМОСТЕЙ (ожидаемо — только аксиомы Lean/mathlib)
-- =====================================================================

#print axioms K5pFinal.main_theorem_K5p
#print axioms K5pFinal.glue_m_formula_chi5p_closed
#print axioms K5pFinal.lfunction_bridge_chi5p
#print axioms K5pFinal.zeta_factor_K5p
#print axioms K5pFinal.special_value_K5p
#print axioms K5pFinal.classNumber_K5P_seven
#print axioms K5pFinal.classNumber_K5P_nineteen

end K5pFinal
