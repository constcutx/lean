import k2p_th3
import berndt_pilot5
import octal_quarter
import param_qr

/-! Служебная проба для k2p_th3_close.lean (K2P-TH3-CLOSE): проверка
склейки B-мостов и каст-переходов ℚ → ℂ. Не вносится в реестры. -/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace Th3CloseProbe

-- ============================================================
-- 1. χ_p(2) = 1 при p ≡ 7 (mod 8)
-- ============================================================

theorem chiP_two_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp8 : p % 8 = 7) :
    OctalSpike.chiP p ((2 : ℕ) : ZMod p) = 1 := by
  have h : legendreSym p ((2 : ℕ) : ℤ) = 1 := by
    have h' := (ParamQR.legendre_two (p := p) (Fact.out : p % 4 = 3)).mpr hp8
    simpa using h'
  rw [OctalSpike.chiP_natCast_eq_legendreSym, h]
  norm_num

-- точечное равенство характеров (rfl-проба)
example (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    OctalSpike.chiP p k = GiriSurvey.chi2 p k := rfl

-- ============================================================
-- 2. B_χ = −h₁ (координаты VarianceTh2)
-- ============================================================

theorem Bchi_eq_neg_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    VarianceTh2.Bchi p (OctalSpike.chiP p) = -((BerndtPilot2.h1 p : ℚ) : ℂ) := by
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) =
      GiriSurvey.Bchi p (GiriSurvey.chi2 p) := by
    unfold VarianceTh2.Bchi GiriSurvey.Bchi GiriSurvey.Ssum
    apply congrArg (fun s => (p : ℂ)⁻¹ * s)
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rw [hB, OctalQuarter.Bchi_chi2_eq_neg_classNumber p hp7]
  rw [BerndtPilot2.h1_eq_classNumber p]
  push_cast
  ring

-- ============================================================
-- 3. B_{χψ₀} = 0 при p ≡ 7 (mod 8)
-- ============================================================

theorem BchiPsi8_zero_eq_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    BerndtPilot5.BchiPsi8_zero p = 0 := by
  rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3), chiP_two_seven p hp8]
  ring

-- ============================================================
-- 4. Каст-переходы ℚ → ℂ
-- ============================================================

example (a b : ℚ) (h : ((a : ℚ) : ℂ) = ((b : ℚ) : ℂ)) : a = b := by
  exact_mod_cast h

example (g : ℤ) : ((g : ℚ) : ℂ) = (g : ℂ) := by
  push_cast
  ring

-- ============================================================
-- 5. Главная эквивалентность: скаляр ⟺ E-блок
-- ============================================================

/-- Именованный аналитический вход: E-блок SUZ'95 Eq. (6) при (b,k) = (8,1). -/
def EBlock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (GiriFreq.gamma p 8 1 : ℂ) = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + (1/4) * (BerndtPilot5.BchiPsi8_zero p + BerndtPilot4.BchiPsi8 p)

theorem eblock_iff_remainder (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    EBlock p ↔ K2pTh3.Th3Remainder p := by
  have hp7 : 7 ≤ p := by omega
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BchiPsi8_zero_eq_zero p hp8
  have hB8 := BerndtPilot4.BchiPsi_eight_eq_neg_h2 p
  have hgc : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ) = (GiriFreq.gamma p 8 1 : ℂ) := by
    push_cast
    ring
  have hhc : ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ)
      = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
        + (1/4) * (BerndtPilot5.BchiPsi8_zero p + BerndtPilot4.BchiPsi8 p) := by
    rw [hBchi, hB0, hB8]
    push_cast
    ring
  have hiff := K2pTh3.scalar_iff_gamma_one p hp8 hp7 (K2pTh3.h2 p)
  constructor
  · intro h
    refine hiff.mpr ?_
    have hc : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ)
        = ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ) := by
      rw [hgc, hhc]
      exact h
    exact_mod_cast hc
  · intro h
    have hq : (GiriFreq.gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4 := hiff.mp h
    have hc : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ)
        = ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ) :=
      congrArg (fun q : ℚ => (q : ℂ)) hq
    rw [hgc, hhc] at hc
    exact hc

-- ============================================================
-- 6. Вычислительные пробы (новые витрины)
-- ============================================================

section Compute

local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩

example : GiriFreq.delta 47 8 1 = (2 : ℤ) := by decide

example : XAltHminus.dirichletSum 47 = -235 := by decide

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩

example : GiriFreq.delta 71 8 1 = (1 : ℤ) := by decide

local instance : Fact (Nat.Prime 79) := ⟨by norm_num⟩

example : GiriFreq.delta 79 8 1 = (2 : ℤ) := by decide

end Compute

end Th3CloseProbe
