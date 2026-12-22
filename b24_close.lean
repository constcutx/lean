import b24_bridges
import b24_final
import berndt_pilot5
import octal_quarter
import k2p_final
import k5p_final

/-!
# b24_close.lean — B24-CLOSE: множители приведения (10) mod 24 закрыты

**Роль файла.** Закрывает ДВА последних def-цели `b24_bridges.lean`, не зависящие от
внешнего входа SUZ'95 (freq-слой F1/F2):

* §1 `goal_principal_bridge`:  `B_{χ·1} = (1−χ(2))(1−χ(3))·(−h(−p))`
  — лифт (B3) главного характера ψ₀ с mod 8 на mod 24 (включение–исключение по 2, 3);
* §2 `goal_psi8lift_bridge`:   `B_{χ·ψ̂₈} = (1+χ(3))·(−h(−2p))`
  — лифт (B3) ψ₈ = χ₈ с mod 8 на mod 24 (исключение кратных 3 + весовой период 8p).

**Метод — mod-24-инстанс инструментария `berndt_pilot5`** (тот же приём, что в
`BchiPsi8_zero_eq`/`BchiPsi10_zero_eq`/`BchiPsi10_five_eq`): взвешенный период
`Sslot_period` (`Σ_{k<Lp} kχ(k) = L·Σ_{k<p} kχ(k)`), переиндексация `d`-кратных
(`sum_range_filter_dvd`), включение–исключение индикаторов `[2∤k]·[3∤k]`, нулевая
сумма пары `χ_p·χ₈` по периоду `8p` (через `K2pFinal.chi2pM` + `sum_period_chi_zero_M`).

**Класс-числовые мосты** (безусловная RHS):
* `B_χ = −classNumber K_p` — `Bchi_eq_neg_classNumber` (копия приёма `k2p_th3_close`;
  цепочка `OctalQuarter.Bchi_chi2_eq_neg_classNumber`);
* `B_{χψ₈} = −classNumber K_{2p}` — `BerndtPilot4.BchiPsi_eight_eq_neg_classNumber`.

**Что это даёт №93.** Формула (13) статьи Girstmair arXiv:2606.04512 содержит
ЧЕТЫРЕ `B_{χψ}`: два «примитивных» (мультипликатор 1: ψ₁₂⁺, ψ₂₄⁺ — закрыты
`b24_final`) и два «непримитивных лифта» с множителями приведения (10) —
**закрыты этим файлом**. Тем самым ВСЕ B-координаты правой части (13) — безусловные
класс-числовые выражения; остаётся только freq-слой (`SUZ95Eq6(24)`: тождество
γ ↔ B) и сборка (13).

0 sorry / axiom / admit / native_decide / unsafe.
Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py b24_close --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace B24Close

-- =====================================================================
-- §0. ГЛАВНЫЙ ХАРАКТЕР mod 24 И ЕГО ЗНАЧЕНИЯ НА НАТУРАЛЬНЫХ КАСТАХ
-- =====================================================================

/-- Главный (тривиальный) характер mod 24: `1` на классах, взаимно простых с 24
(т.е. `¬2∣k ∧ ¬3∣k`), и `0` на остальных. -/
abbrev e24c : MulChar (ZMod 24) ℂ := 1

private lemma odd_iff_not_dvd_two (k : ℕ) : k % 2 = 1 ↔ ¬ (2 ∣ k) := by omega

/-- Обратимость в ZMod 24: `IsUnit (k : ZMod 24) ↔ ¬ 2 ∣ k ∧ ¬ 3 ∣ k`. -/
private lemma isUnit_zmod_24_iff (k : ℕ) :
    IsUnit ((k : ℕ) : ZMod 24) ↔ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime]
  show Nat.Coprime k 24 ↔ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k)
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.coprime_mul_iff_right]
  rw [Nat.coprime_pow_right_iff (by norm_num : 0 < 3), Nat.coprime_two_right, Nat.odd_iff]
  constructor
  · rintro ⟨h, h3⟩
    exact ⟨(odd_iff_not_dvd_two k).mp h, by
      rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)] at h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨(odd_iff_not_dvd_two k).mpr h2, by
      rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)]⟩

/-- **Значение `e24c`**: `ψ₀^{(24)}(k) = 1`, если `(k,24) = 1`, и `0` иначе. -/
private lemma e24c_natCast (k : ℕ) : e24c ((k : ℕ) : ZMod 24) =
    (if ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) then (1 : ℂ) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 24)
  · rw [MulChar.one_apply h, if_pos ((isUnit_zmod_24_iff k).mp h)]
  · rw [MulChar.map_nonunit _ h, if_neg (fun hc => h ((isUnit_zmod_24_iff k).mpr hc))]

-- =====================================================================
-- §1. СЛУЖЕБНЫЕ СУММОВЫЕ ФАКТЫ (переиндексация range ↔ Icc)
-- =====================================================================

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N` (нулевой член сумм ниже равен нулю). -/
private lemma range_eq_insert_Icc {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N : Finset ℕ) = insert 0 (Finset.Icc 1 (N - 1)) := by
  ext r
  constructor
  · intro hmem
    have hrp : r < N := Finset.mem_range.mp hmem
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst r; simp
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Finset.mem_Icc]; omega
  · intro hmem
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hmem with h0mem | hicc
    · subst r; omega
    · rw [Finset.mem_Icc] at hicc; omega

/-- Мост `range` ↔ `Icc 1 (N−1)` для функций с нулевым членом `f 0 = 0`. -/
private lemma sum_range_eq_sum_Icc {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℂ) (h0 : f 0 = 0) :
    (∑ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.Icc 1 (N - 1), f k := by
  rw [range_eq_insert_Icc hN, Finset.sum_insert (by simp [Finset.mem_Icc]), h0, zero_add]

-- =====================================================================
-- §2. ВЗВЕШЕННАЯ СУММА B_χ: Bchi p = (1/p)·Σ_{k<p} k·χ_p(k)
-- =====================================================================

/-- `Sslot p p = Σ_{k<p} k·χ_p(k)` в нормировке `VarianceTh2.Bchi` (range-форма). -/
private lemma Bchi_eq_inv_Sslot (p : ℕ) [Fact p.Prime] :
    VarianceTh2.Bchi p (OctalSpike.chiP p) =
      (p : ℂ)⁻¹ * BerndtPilot5.Sslot p p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  unfold VarianceTh2.Bchi BerndtPilot5.Sslot
  congr 1
  exact (sum_range_eq_sum_Icc hp1 _ (by simp)).symm

/-- **Класс-числовой мост `B_χ = −classNumber ℚ(√−p)`** (p ≡ 3 mod 4, p ≥ 7) —
тот же приём, что `K2pTh3Close.Bchi_eq_neg_h1`: поточечный мост к `GiriSurvey.chi2`
и `OctalQuarter.Bchi_chi2_eq_neg_classNumber`. -/
theorem Bchi_eq_neg_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    VarianceTh2.Bchi p (OctalSpike.chiP p) =
      -(NumberField.classNumber (ParamGround.KP p) : ℂ) := by
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) =
      GiriSurvey.Bchi p (GiriSurvey.chi2 p) := by
    unfold VarianceTh2.Bchi GiriSurvey.Bchi GiriSurvey.Ssum
    apply congrArg (fun s => (p : ℂ)⁻¹ * s)
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rw [hB, OctalQuarter.Bchi_chi2_eq_neg_classNumber p hp7]

-- =====================================================================
-- §3. МНОЖИТЕЛЬ (10) ДЛЯ ГЛАВНОГО ψ: B_{χ·1} = (1−χ(2))(1−χ(3))·B_χ
-- =====================================================================

/-- **ЛИФТ (B3), b = 24, тривиальный ψ₀:** `B_{χψ₀^{(24)}} = (1−χ(2))(1−χ(3))·B_χ`.

Механизм: включение–исключение по `[2∤k]·[3∤k] = 1 − [2|k] − [3|k] + [6|k]`
и три переиндексации (`k = 2m, 3m, 6m`) с весовым периодом `Sslot_period`. -/
theorem BchiPsi24_zero_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) (1 : MulChar (ZMod 24) ℂ) =
      (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p))
        * (1 - OctalSpike.chiP p ((3 : ℕ) : ZMod p))
        * VarianceTh2.Bchi p (OctalSpike.chiP p) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hp0 : (p : ℂ) ≠ 0 := by
    have h := (Fact.out : p.Prime).ne_zero
    exact_mod_cast h
  have h24p : 1 ≤ 24 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  -- (A) мост: BchiPsi24_zero = (24p)⁻¹ · range-сумма
  have hA : VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) (1 : MulChar (ZMod 24) ℂ)
      = ((24 * p : ℕ) : ℂ)⁻¹ *
        (∑ k ∈ Finset.range (24 * p),
          (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e24c (k : ZMod 24))) := by
    unfold VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 24]
    congr 1
    exact (sum_range_eq_sum_Icc h24p _ (by simp)).symm
  -- (B) включение–исключение индикатора
  have hE24 : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e24c (k : ZMod 24))
        = (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 3 ∣ k then (1 : ℂ) else 0)
          + (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 6 ∣ k then (1 : ℂ) else 0) := by
    intro k
    have h6 : 6 ∣ k ↔ 2 ∣ k ∧ 3 ∣ k := by
      constructor
      · intro h; exact ⟨dvd_trans (by norm_num : 2 ∣ 6) h, dvd_trans (by norm_num : 3 ∣ 6) h⟩
      · rintro ⟨h2, h3⟩
        exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    have hind : (if ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) then (1 : ℂ) else 0)
        = 1 - (if 2 ∣ k then (1 : ℂ) else 0) - (if 3 ∣ k then (1 : ℂ) else 0)
          + (if 6 ∣ k then (1 : ℂ) else 0) := by
      by_cases h2 : 2 ∣ k <;> by_cases h3 : 3 ∣ k <;> simp [h2, h3, h6]
    rw [e24c_natCast k, hind]
    ring
  -- (C) три переиндексации
  have hI2 : (∑ k ∈ Finset.range (24 * p),
        (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
      = 2 * OctalSpike.chiP p ((2 : ℕ) : ZMod p) * BerndtPilot5.Sslot p (12 * p) := by
    have h1 : (∑ k ∈ Finset.range (24 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (24 * p),
            (if 2 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 2 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (24 : ℕ) * p = 2 * (12 * p) by ring]
    rw [BerndtPilot5.sum_range_filter_dvd 2 (12 * p) (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))]
    rw [BerndtPilot5.Sslot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hmul : OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p)
        = OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hcast : (((2 * m : ℕ)) : ZMod p)
          = (((2 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul]
    rw [hmul]
    push_cast
    ring
  have hI3 : (∑ k ∈ Finset.range (24 * p),
        (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 3 ∣ k then (1 : ℂ) else 0))
      = 3 * OctalSpike.chiP p ((3 : ℕ) : ZMod p) * BerndtPilot5.Sslot p (8 * p) := by
    have h1 : (∑ k ∈ Finset.range (24 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 3 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (24 * p),
            (if 3 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 3 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (24 : ℕ) * p = 3 * (8 * p) by ring]
    rw [BerndtPilot5.sum_range_filter_dvd 3 (8 * p) (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))]
    rw [BerndtPilot5.Sslot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hmul : OctalSpike.chiP p (((3 * m : ℕ)) : ZMod p)
        = OctalSpike.chiP p ((3 : ℕ) : ZMod p) * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hcast : (((3 * m : ℕ)) : ZMod p)
          = (((3 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul]
    rw [hmul]
    push_cast
    ring
  have hI6 : (∑ k ∈ Finset.range (24 * p),
        (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 6 ∣ k then (1 : ℂ) else 0))
      = 6 * (OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((3 : ℕ) : ZMod p))
        * BerndtPilot5.Sslot p (4 * p) := by
    have h1 : (∑ k ∈ Finset.range (24 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 6 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (24 * p),
            (if 6 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 6 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (24 : ℕ) * p = 6 * (4 * p) by ring]
    rw [BerndtPilot5.sum_range_filter_dvd 6 (4 * p) (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))]
    rw [BerndtPilot5.Sslot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hmul : OctalSpike.chiP p (((6 * m : ℕ)) : ZMod p)
        = (OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((3 : ℕ) : ZMod p))
          * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hc6 : OctalSpike.chiP p ((6 : ℕ) : ZMod p)
          = OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((3 : ℕ) : ZMod p) := by
        have hcast : (((6 : ℕ)) : ZMod p)
            = (((2 : ℕ)) : ZMod p) * (((3 : ℕ)) : ZMod p) := by push_cast; ring
        rw [hcast, map_mul]
      have hcast : (((6 * m : ℕ)) : ZMod p)
          = (((6 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul, hc6]
    rw [hmul]
    push_cast
    ring
  -- (D) главная сумма
  have hmain :
      (∑ k ∈ Finset.range (24 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e24c (k : ZMod 24)))
        = 24 * (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p))
          * (1 - OctalSpike.chiP p ((3 : ℕ) : ZMod p)) * BerndtPilot5.Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (24 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e24c (k : ZMod 24)))
        = ∑ k ∈ Finset.range (24 * p),
            ((k : ℂ) * OctalSpike.chiP p (k : ZMod p)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 3 ∣ k then (1 : ℂ) else 0)
              + (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 6 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hE24 k)
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hI2, hI3, hI6]
    rw [show (∑ x ∈ Finset.range (24 * p), (x : ℂ) * OctalSpike.chiP p (x : ZMod p))
        = BerndtPilot5.Sslot p (24 * p) from rfl,
      BerndtPilot5.Sslot_period p 24 hp3, BerndtPilot5.Sslot_period p 12 hp3,
      BerndtPilot5.Sslot_period p 8 hp3, BerndtPilot5.Sslot_period p 4 hp3]
    ring
  -- (E) финал
  rw [hA, hmain, Bchi_eq_inv_Sslot p]
  have h24 : ((24 * p : ℕ) : ℂ) = 24 * (p : ℂ) := by push_cast; ring
  rw [h24]
  field_simp
  try ring

-- =====================================================================
-- §4. МНОЖИТЕЛЬ (10) ДЛЯ ЛИФТА ψ₈: B_{χ·ψ̂₈} = (1+χ(3))·B_{χψ₈}
-- =====================================================================

/-- Взвешенная сумма пары (χ_p, χ₈) по `k < N`: `Σ k·χ_p(k)·χ₈(k)`. -/
def F8 (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ :=
  (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * K2pFinal.chi8C (k : ZMod 8))

/-- Невзвешенная сумма пары `χ_p·χ₈` по периоду `8p` (равна нулю). -/
def Z8 (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ k ∈ Finset.range (8 * p),
    OctalSpike.chiP p (k : ZMod p) * K2pFinal.chi8C (k : ZMod 8)

/-- Весовая сумма пары (χ_p, χ₈) по периоду `8p` (числитель `B_{χψ₈}`). -/
def W8 (p : ℕ) [Fact p.Prime] : ℂ := ∑ k ∈ Finset.range (8 * p), F8 p k

/-- `χ₈` на чётном классе равна нулю. -/
private lemma chi8C_even {k : ℕ} (h : 2 ∣ k) : K2pFinal.chi8C ((k : ℕ) : ZMod 8) = 0 := by
  rw [K2pFinal.chi8C_natCast_eq k, ZMod.χ₈_int_eq_if_mod_eight]
  have h2 : (k : ℤ) % 2 = 0 := by omega
  rw [if_pos h2]
  norm_num

/-- `χ₈(3) = −1`. -/
lemma chi8C_three : K2pFinal.chi8C ((3 : ℕ) : ZMod 8) = -1 := by
  rw [K2pFinal.chi8C_natCast_eq 3, ZMod.χ₈_int_eq_if_mod_eight]
  norm_num

/-- **Значение лифта ψ̂₈ на натуральном касте**: ноль на классах, не взаимно простых
с 24 (в т.ч. на кратных 2 и 3), и `χ₈(k)` на `(k,24) = 1`. -/
lemma psi8Lift24_natCast (p : ℕ) [Fact p.Prime] (k : ℕ) :
    B24Bridges.psi8Lift24 ((k : ℕ) : ZMod 24) =
      (if ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) then K2pFinal.chi8C ((k : ℕ) : ZMod 8) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 24)
  · rw [if_pos ((isUnit_zmod_24_iff k).mp h)]
    have hval : B24Bridges.psi8Lift24 ((k : ℕ) : ZMod 24)
        = K2pFinal.chi8C ((k : ℕ) : ZMod 8) := by
      show OctalSpike.pull K2pFinal.chi8C
        (ZMod.castHom (by norm_num : 8 ∣ 24) (ZMod 8)).toMonoidHom ((k : ℕ) : ZMod 24)
        = K2pFinal.chi8C ((k : ℕ) : ZMod 8)
      rw [OctalSpike.pull_apply_of_isUnit _ _ h]
      exact congrArg K2pFinal.chi8C (by
        exact ZMod.cast_natCast (by norm_num : 8 ∣ 24) k)
    rw [hval]
  · rw [if_neg (fun hc => h ((isUnit_zmod_24_iff k).mpr hc))]
    exact MulChar.apply_eq_zero_iff.mpr h

/-- **Почленная связь лифта ψ̂₈ с парой (χ_p, χ₈)**: множитель `[3∤k]`
(на чётных классах обе стороны дают ноль). -/
private lemma term_psi8 (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * B24Bridges.psi8Lift24 (k : ZMod 24)) =
      F8 p k * (if 3 ∣ k then 0 else 1) := by
  rw [psi8Lift24_natCast p k]
  by_cases h3 : 3 ∣ k
  · rw [if_neg (fun hc => hc.2 h3), if_pos h3]
    ring
  · rw [if_neg h3]
    by_cases h2 : 2 ∣ k
    · rw [if_neg (fun hc => hc.1 h2)]
      simp only [F8]
      rw [chi8C_even h2]
      ring
    · rw [if_pos ⟨h2, h3⟩]
      simp only [F8, mul_one]

/-- **Нулевая сумма пары χ_p·χ₈ по периоду 8p** (`Z8 = 0`): поточечный мост к
`K2pFinal.chi2pM` (характер χ_{−8p} mod 8p) + `sum_period_chi_zero_M`. -/
lemma Z8_eq_zero (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) : Z8 p = 0 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp3
  haveI : NeZero (8 * p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have hzero := K5pFinal.sum_period_chi_zero_M (8 * p)
    (K2pFinal.chi2pM_nontrivial p hp3 (K2pFinal.coprime_eight_of_ne_two hp2))
  rw [Z8, ← hzero]
  apply Finset.sum_congr rfl
  intro k _
  rw [← K2pFinal.chi2pC_eq_chi2pM p hp2 k]
  unfold K2pIdentity.chi2pC K2pGround.chi2p
  rw [BerndtPilot4.chiP_apply_legendre p k, K2pFinal.chi8C_natCast_eq k]
  push_cast
  ring

/-- **Весовой период 8p**: `Σ_{k<L·8p} k·χ_p(k)·χ₈(k) = L·Σ_{k<8p} k·χ_p(k)·χ₈(k)`
(индукция; в блоке сдвига работает `Z8 = 0`). -/
lemma W8_period (p L : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (∑ k ∈ Finset.range (L * (8 * p)), F8 p k) = (L : ℂ) * W8 p := by
  induction L with
  | zero => simp [W8]
  | succ L ih =>
    have hstep : (∑ k ∈ Finset.range ((L + 1) * (8 * p)), F8 p k)
        = (∑ k ∈ Finset.range (L * (8 * p)), F8 p k)
          + ((L : ℂ) * (8 * p : ℂ)) * Z8 p
          + (∑ j ∈ Finset.range (8 * p), F8 p j) := by
      rw [Nat.succ_mul, Finset.sum_range_add]
      have hblock : (∑ j ∈ Finset.range (8 * p), F8 p (L * (8 * p) + j))
          = ((L : ℂ) * (8 * p : ℂ)) * Z8 p
            + (∑ j ∈ Finset.range (8 * p), F8 p j) := by
        rw [Z8, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hcastp : (((L * (8 * p) + j : ℕ)) : ZMod p) = ((j : ℕ) : ZMod p) := by
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul,
            zero_add]
        have hcast8 : (((L * (8 * p) + j : ℕ)) : ZMod 8) = ((j : ℕ) : ZMod 8) := by
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul,
            zero_add]
        simp only [F8]
        rw [hcastp, hcast8]
        push_cast
        ring
      rw [hblock]
      ring
    rw [hstep, ih, Z8_eq_zero p hp3]
    simp only [W8, Nat.mul_comm p 8]
    push_cast
    ring

/-- **ЛИФТ (B3), b = 24, ψ₈ с mod 8 на mod 24:**
`B_{χ·ψ̂₈} = (1 + χ(3))·B_{χψ₈}`.

Механизм: `B_{χψ̂₈} = (1/24p)·[Σ_{k<24p}F₈(k) − Σ_{m<8p}F₈(3m)]`, где первый член
`= 3·W8` (весовой период 8p, `Z8 = 0`), а `F₈(3m) = 3·χ(3)·χ₈(3)·F₈(m) = −3χ(3)·F₈(m)`
(`χ₈(3) = −1`); итог `3(1+χ(3))·W8/(24p) = (1+χ(3))·W8/(8p)`. -/
theorem BchiPsi24_psi8_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) B24Bridges.psi8Lift24 =
      (1 + OctalSpike.chiP p ((3 : ℕ) : ZMod p)) * BerndtPilot4.BchiPsi8 p := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := by
    have h := (Fact.out : p.Prime).ne_zero
    exact_mod_cast h
  have h24p : 1 ≤ 24 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  have h8p : 1 ≤ 8 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  -- (A) мост к range-сумме
  have hA : VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) B24Bridges.psi8Lift24
      = ((24 * p : ℕ) : ℂ)⁻¹ *
        (∑ k ∈ Finset.range (24 * p),
          (k : ℂ) * (OctalSpike.chiP p (k : ZMod p)
            * B24Bridges.psi8Lift24 (k : ZMod 24))) := by
    unfold VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 24]
    congr 1
    exact (sum_range_eq_sum_Icc h24p _ (by simp)).symm
  -- (B) расщепление по [3∤k]
  have hsplit : (∑ k ∈ Finset.range (24 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p)
          * B24Bridges.psi8Lift24 (k : ZMod 24)))
      = (∑ k ∈ Finset.range (24 * p), F8 p k)
        - (∑ k ∈ Finset.range (24 * p), F8 p k * (if 3 ∣ k then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [term_psi8 p k]
    by_cases h3 : 3 ∣ k <;> simp [h3]
  -- (C) вырезание кратных 3 и подстановка k = 3m
  have hI3 : (∑ k ∈ Finset.range (24 * p), F8 p k * (if 3 ∣ k then (1 : ℂ) else 0))
      = ∑ m ∈ Finset.range (8 * p), F8 p (3 * m) := by
    have h1 : (∑ k ∈ Finset.range (24 * p), F8 p k * (if 3 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (24 * p), (if 3 ∣ k then F8 p k else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 3 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (24 : ℕ) * p = 3 * (8 * p) by ring]
    exact BerndtPilot5.sum_range_filter_dvd 3 (8 * p) (by norm_num) (fun k => F8 p k)
  -- (D) значение Σ F8(3m)
  have hF3 : (∑ m ∈ Finset.range (8 * p), F8 p (3 * m))
      = 3 * OctalSpike.chiP p ((3 : ℕ) : ZMod p) * K2pFinal.chi8C ((3 : ℕ) : ZMod 8)
        * W8 p := by
    rw [W8, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hcastp : (((3 * m : ℕ)) : ZMod p) = ((3 : ℕ) : ZMod p) * ((m : ℕ) : ZMod p) := by
      push_cast; ring
    have hcast8 : (((3 * m : ℕ)) : ZMod 8) = ((3 : ℕ) : ZMod 8) * ((m : ℕ) : ZMod 8) := by
      push_cast; ring
    simp only [F8]
    rw [hcastp, hcast8, map_mul, map_mul]
    push_cast
    ring
  -- (E) весовой период: Σ_{k<24p} F8 = 3·W8
  have hW24 : (∑ k ∈ Finset.range (24 * p), F8 p k) = 3 * W8 p := by
    rw [show (24 : ℕ) * p = 3 * (8 * p) by ring, W8_period p 3 hp3]
    push_cast
    ring
  -- (F) мост W8 ↔ BchiPsi8
  have hZ8 : BerndtPilot4.BchiPsi8 p = ((8 * p : ℕ) : ℂ)⁻¹ * W8 p := by
    unfold BerndtPilot4.BchiPsi8 VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 8]
    congr 1
    exact (sum_range_eq_sum_Icc h8p (fun k => F8 p k) (by simp [F8])).symm
  -- финал
  rw [hA, hsplit, hI3, hF3, hW24, chi8C_three, hZ8]
  have h24 : ((24 * p : ℕ) : ℂ) = 24 * (p : ℂ) := by push_cast; ring
  have h8 : ((8 * p : ℕ) : ℂ) = 8 * (p : ℂ) := by push_cast; ring
  rw [h24, h8]
  field_simp
  try ring

-- =====================================================================
-- §5. 🏆 ЗАКРЫТИЕ DEF-ЦЕЛЕЙ b24_bridges
-- =====================================================================

/-- 🎯 **ЦЕЛЬ `B24Bridges.goal_principal_bridge` ЗАКРЫТА** — множитель приведения (10)
для главного ψ: `B_{χ·1} = (1−χ(2))(1−χ(3))·(−classNumber ℚ(√−p))`. -/
theorem goal_principal_bridge_proved : B24Bridges.goal_principal_bridge := by
  intro p hpp hmod hp7
  haveI : Fact p.Prime := hpp
  haveI : Fact (p % 4 = 3) := hmod
  rw [BchiPsi24_zero_eq p (Fact.out : p % 4 = 3), Bchi_eq_neg_classNumber p hp7]

/-- 🎯 **ЦЕЛЬ `B24Bridges.goal_psi8lift_bridge` ЗАКРЫТА** — множитель приведения (10)
для лифта ψ₈: `B_{χψ̂₈} = (1+χ(3))·(−classNumber ℚ(√−2p))`. -/
theorem goal_psi8lift_bridge_proved : B24Bridges.goal_psi8lift_bridge := by
  intro p hpp hmod
  haveI : Fact p.Prime := hpp
  haveI : Fact (p % 4 = 3) := hmod
  rw [BchiPsi24_psi8_eq p (Fact.out : p % 4 = 3),
    BerndtPilot4.BchiPsi_eight_eq_neg_classNumber p]

/-- 🏆 **ЧЕКПОИНТ B24-CLOSE**: оба множителя приведения (10) mod 24 закрыты. -/
theorem multipliers_closed :
    B24Bridges.goal_principal_bridge ∧ B24Bridges.goal_psi8lift_bridge :=
  ⟨goal_principal_bridge_proved, goal_psi8lift_bridge_proved⟩

/-- Пере-экспорт: четвёртый мост квартета (ψ₁₂⁺) закрыт (`b24_final`). -/
theorem psi12_recap : B24Bridges.goal_psi12_bridge := B24Final.goal_psi12_bridge_proved

-- =====================================================================
-- §6. АУДИТ ЗАВИСИМОСТЕЙ
-- =====================================================================

#print axioms B24Close.Bchi_eq_neg_classNumber
#print axioms B24Close.BchiPsi24_zero_eq
#print axioms B24Close.chi8C_three
#print axioms B24Close.psi8Lift24_natCast
#print axioms B24Close.Z8_eq_zero
#print axioms B24Close.W8_period
#print axioms B24Close.BchiPsi24_psi8_eq
#print axioms B24Close.goal_principal_bridge_proved
#print axioms B24Close.goal_psi8lift_bridge_proved
#print axioms B24Close.multipliers_closed

end B24Close
