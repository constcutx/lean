import berndt_pilot8

/-! tmp probe for brick 9 patterns -/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open scoped BigOperators

namespace B9Probe

open GiriFreq

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩

-- 1. прямые chi-значения
example : ((chi 11 2 : ℤ) : ℂ) = -1 := by
  rw [show chi 11 2 = -1 by decide]; norm_num

example : (chi 11 2 : ℚ) = -1 := by
  rw [show chi 11 2 = -1 by decide]; norm_num

-- 2. h(−115) = 2 через класс-число K5P 23
example : OctalClose.h2 23 = 2 := by
  show ((NumberField.classNumber (K5pGround.K5P 23) : ℕ) : ℚ) = 2
  have hC : (NumberField.classNumber (K5pGround.K5P 23) : ℂ) = 2 := by
    rw [K5pFinal.main_theorem_K5p (p := 23)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 23 (by norm_num)]
    have hS : (∑ i ∈ Finset.range (5 * 23),
        K5pGround.chi5p 23 (i : ℤ) * (i : ℤ) : ℤ) = -230 := by decide
    rw [hS]
    norm_num
  exact_mod_cast hC

-- 3. B-числа p = 11
theorem BchiPsi5_eleven_probe : BerndtPilot4.BchiPsi5 11 = -4 := by
  rw [BerndtPilot4.BchiPsi_five_eq_neg_h2 11, OctalClose.h2_eleven]
  norm_num

theorem BchiPsi8_eleven_probe : BerndtPilot4.BchiPsi8 11 = -2 := by
  rw [BerndtPilot4.BchiPsi_eight_eq_neg_h2 11, BerndtPilot2.h2_val_eleven]
  norm_num

-- 4. полный E-блок-инстанс p = 11, база 5
theorem EblockB1_b5_eleven_probe : BerndtPilot7.EblockB1_b5 11 := by
  have hc5 : ((chi 11 5 : ℤ) : ℂ) = 1 := by
    rw [show chi 11 5 = 1 by decide]; norm_num
  have hB0 : BerndtPilot7.BchiPsi5_zero 11 = 0 := by
    rw [BerndtPilot7.BchiPsi5_zero_eq 11 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven,
      BerndtPilot7.chiP_eq_chi_cast 11 5, hc5]
    norm_num
  constructor
  · have hg : (gamma 11 5 1 : ℂ) = 0 := by
      exact_mod_cast (show gamma 11 5 1 = 0 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 11 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 11)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 11 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0,
      BchiPsi5_eleven_probe, hc5, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 11 5 2 : ℂ) = 2 := by
      exact_mod_cast (show gamma 11 5 2 = 2 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 11 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 22)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 11 : ℕ) : ZMod 5) = -1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0,
      BchiPsi5_eleven_probe, hc5, hpsi0, hpsi5]
    norm_num

-- 5. δ-вектор p = 11 (безусловный) через γ-телескоп
-- (вход b=10 берём готовый из кирпича 3, чтобы проверить только телескоп)
example : (delta 11 10 0 : ℚ) = 1 := by
  have h : BerndtPilot3.BerndtTh81_b10 11 := BerndtPilot3.berndt_b10_eleven
  have d0 := BerndtPilot3.delta_ten_zero 11 h.1
  rw [d0, BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven,
    (show (chi 11 2 : ℚ) = -1 by rw [show chi 11 2 = -1 by decide]; norm_num),
    (show (chi 11 5 : ℚ) = 1 by rw [show chi 11 5 = 1 by decide]; norm_num),
    (show (chi 11 10 : ℚ) = -1 by rw [show chi 11 10 = -1 by decide]; norm_num)]
  norm_num

example : (delta 11 10 1 : ℚ) = -1 := by
  have h : BerndtPilot3.BerndtTh81_b10 11 := BerndtPilot3.berndt_b10_eleven
  have d1 := BerndtPilot3.delta_ten_one 11 h.1 h.2.1
  rw [d1, BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven,
    (show (chi 11 2 : ℚ) = -1 by rw [show chi 11 2 = -1 by decide]; norm_num),
    (show (chi 11 5 : ℚ) = 1 by rw [show chi 11 5 = 1 by decide]; norm_num)]
  norm_num

-- 6. мост def-цели (вход — существующий инстанс кирпича 3)
example : GiriOctal.th1_delta_goal_3mod8 11 1 4 := by
  have h := BerndtPilot8.th1_delta_goal_3mod8_of_BerndtTh81_b10 11
    BerndtPilot3.berndt_b10_eleven
  simpa only [BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven] using h

end B9Probe
