import b24_bridges
import k3p_final

/-!
# b24_final.lean — 🏆 ФИНАЛИЗАЦИЯ b=24-пакета (LEANIFY №93)

**Роль файла.** Сводный финальный модуль b=24-пакета статьи Girstmair arXiv:2606.04512
(формула (13), class number case): замыкает **последний, четвёртый** примитивный мост
квартета `B_{χψ} = −h` — ψ₁₂⁺ = χ₄·χ₃ (`B_{χψ₁₂⁺} = −h(−3p)`) — и упаковывает
**квартет мостов** вместе с витринами как единый главный итог b=24-FINAL.

## Что закрыто в этом файле

* §1 **суммовой мост** `sum_chi12_eq_Ssum`:
  `Σ_{k∈[1,12p)} k·χ_p(k)·ψ₁₂⁺(k) = GlueM.Ssum (12p) χ_{−12p}`
  (почленно `χ_p(k)·ψ₁₂⁺(k) = χ_{−12p}(k)` через `K3pFinal.chi3pM_natCast` и
  def-равенство `B24Bridges.chi12C = K3pFinal.chi12C`);
* §2 🏆 **мост ψ₁₂⁺** `BchiPsi_12_eq_neg_hMinus3P` / `..._neg_classNumber`:
  `B_{χψ₁₂⁺} = −h(−3p) = −classNumber ℚ(√−3p)` для p ≡ 3 (mod 4), p ≠ 3 — БЕЗУСЛОВНО
  (композиция суммового моста и 🏆 `K3pFinal.main_theorem_K3p`, закрыт 14.09);
  🎯 def-цель `B24Bridges.goal_psi12_bridge` **ЗАКРЫТА** (`goal_psi12_bridge_proved`);
* §3 🏆 **КВАРТЕТ МОСТОВ** `quartet_bridges`: все четыре примитивных моста
  `B_{χψ} = −classNumber` (ψ₁₂⁺ → ℚ(√−3p), ψ₂₄⁺ → ℚ(√−6p), ψ₈ → ℚ(√−2p), χ → ℚ(√−p))
  одним предложением — class number case формулы (13) замкнут на уровне мостов 4/4;
* §4 **витрины**: ψ₁₂⁺ при p = 7, 11, 19, 71 (значения −4, −4, −4, −8 = −h(−84), −h(−132),
  −h(−228), −h(−852)) + сводная витрина квартета p = 7 (h: 4, 4, 4, 1);
* §5 `#print axioms` — ядерная сертификация новых теорем.

## Что ОСТАЁТСЯ до полного закрытия №93 (вне этого файла)

1. `k3p_full_close` — ℚ-форма `K3pGround.main_goal` (упаковка; ср. K6p: тоже не выделена);
2. множители приведения (10) mod 24: `goal_principal_bridge`, `goal_psi8lift_bridge`
   (численно подтверждены, формализация — отдельная волна);
3. **freq-связки**: `SUZ95Eq6(24)` (F2) + сборка `b24_close.lean` (формула (13) с реальными
   classNumber; витрины p = 19, 43, 47, 71);
4. формула (14) (p ≡ 1) — отдельный горизонт (PLAN_B24 §C).

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py b24_final --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace B24Final

-- =====================================================================
-- §0. ОТОЖДЕСТВЛЕНИЕ ψ₁₂⁺ = χ₄·χ₃ (k3p-нормировка ≡ b24-нормировка)
-- =====================================================================

/-- ψ₁₂⁺ (b24-нормировка, `B24Bridges.chi12C`) и ψ₁₂⁺ (k3p-нормировка,
`K3pFinal.chi12C`) — один и тот же характер (def-равенство: обе ветви — CRT 4×3,
χ₄ (ℂ-лифт) и χ₃ = chiP 3). -/
theorem chi12C_eq_K3p : B24Bridges.chi12C = K3pFinal.chi12C := rfl

-- =====================================================================
-- §1. СУММОВОЙ МОСТ: Σ k·χ_p(k)·ψ₁₂⁺(k) = S(χ_{−12p})
-- =====================================================================

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N` (нулевой член B-сумм равен нулю;
локальная копия b24-шаблона). -/
private lemma range_eq_insert_Icc {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N : Finset ℕ) = insert 0 (Finset.Icc 1 (N - 1)) := by
  ext r
  constructor
  · intro hmem
    have hrp : r < N := Finset.mem_range.mp hmem
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst r
      simp
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Finset.mem_Icc]
      omega
  · intro hmem
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hmem with h0mem | hicc
    · subst r; omega
    · rw [Finset.mem_Icc] at hicc; omega

/-- **Суммовой мост ψ₁₂⁺**: `Σ_{k∈Icc 1 (12p−1)} k·χ_p(k)·ψ₁₂⁺(k) = S(χ_{−12p}) =
GlueM.Ssum (12p) (chi3pM)` — почленное отождествление `χ_p(k)·ψ₁₂⁺(k) = χ_{−12p}(k)`
(для k < 12p: `K3pFinal.chi3pM_natCast` + `chi12C_eq_K3p` + `K3pFinal.chi12C_natCast`)
и переиндексация `Icc ↔ range ↔ ZMod` (по образцу `B24Bridges.sum_chi24_eq_Ssum`). -/
theorem sum_chi12_eq_Ssum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (∑ k ∈ (Finset.Icc 1 (12 * p - 1) : Finset ℕ),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * B24Bridges.chi12C (k : ZMod 12)))
      = GlueM.Ssum (12 * p) (K3pFinal.chi3pM p hp3') := by
  have h12 : 1 ≤ 12 * p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hterm : ∀ k ∈ Finset.range (12 * p),
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * B24Bridges.chi12C (k : ZMod 12)) =
        K3pFinal.chi3pM p hp3' ((k : ℕ) : ZMod (12 * p)) * (k : ℂ) := by
    intro k _
    rw [chi12C_eq_K3p, K3pFinal.chi3pM_natCast (p := p) (n := k), K3pFinal.chi12C_natCast]
    ring
  have hIcc : (∑ k ∈ (Finset.Icc 1 (12 * p - 1) : Finset ℕ),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * B24Bridges.chi12C (k : ZMod 12)))
      = ∑ k ∈ Finset.range (12 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * B24Bridges.chi12C (k : ZMod 12)) := by
    rw [range_eq_insert_Icc (N := 12 * p) h12, Finset.sum_insert (by simp)]
    simp
  have hSsum : (∑ k ∈ Finset.range (12 * p),
        K3pFinal.chi3pM p hp3' ((k : ℕ) : ZMod (12 * p)) * (k : ℂ))
      = GlueM.Ssum (12 * p) (K3pFinal.chi3pM p hp3') := by
    unfold GlueM.Ssum
    rw [← GlueM.sum_range_eq_sum_zmod (12 * p)
      (fun a : ZMod (12 * p) => K3pFinal.chi3pM p hp3' a * (a.val : ℂ))]
    apply Finset.sum_congr rfl
    intro k hk
    have hlt : k < 12 * p := Finset.mem_range.mp hk
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact hIcc.trans ((Finset.sum_congr rfl hterm).trans hSsum)

-- =====================================================================
-- §2. 🏆 ГЛАВНЫЙ МОСТ ψ₁₂⁺: B_{χψ₁₂⁺} = −h(−3p) = −classNumber ℚ(√−3p)
--      (закрытие def-цели B24Bridges.goal_psi12_bridge)
-- =====================================================================

/-- **МОСТ ψ₁₂⁺ (h-форма).** `B_{χψ₁₂⁺} = −h(−3p)` (= `+S3/(12p)`) для
p ≡ 3 (mod 4), p ≠ 3 — безусловно (суммовой мост + 🏆 `K3pFinal.hMinus3P`). -/
theorem BchiPsi_12_eq_neg_hMinus3P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    VarianceTh2.BchiPsi p 12 (OctalSpike.chiP p) B24Bridges.chi12C =
      -(K3pFinal.hMinus3P p hp3') := by
  have hsum := sum_chi12_eq_Ssum p hp3'
  unfold VarianceTh2.BchiPsi K3pFinal.hMinus3P
  rw [Nat.mul_comm p 12, hsum, div_eq_mul_inv]
  ring

/-- **МОСТ ψ₁₂⁺ (classNumber-форма).** `B_{χψ₁₂⁺} = −classNumber ℚ(√−3p)`
(p ≡ 3 mod 4, p ≠ 3) — безусловно, через 🏆 `K3pFinal.main_theorem_K3p` (14.09). -/
theorem BchiPsi_12_eq_neg_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    VarianceTh2.BchiPsi p 12 (OctalSpike.chiP p) B24Bridges.chi12C =
      -(NumberField.classNumber (K3pGround.K3P p) : ℂ) := by
  rw [BchiPsi_12_eq_neg_hMinus3P p hp3', ← K3pFinal.main_theorem_K3p p hp3']

/-- 🎯 **ЦЕЛЬ `B24Bridges.goal_psi12_bridge` ЗАКРЫТА** — четвёртый (последний)
примитивный мост квартета b=24: `B_{χψ₁₂⁺} = −classNumber K3P`. -/
theorem goal_psi12_bridge_proved : B24Bridges.goal_psi12_bridge := by
  intro p hpp hmod hp3'
  haveI : Fact p.Prime := hpp
  haveI : Fact (p % 4 = 3) := hmod
  exact BchiPsi_12_eq_neg_classNumber p hp3'

-- =====================================================================
-- §3. 🏆 КВАРТЕТ МОСТОВ b=24: class number case формулы (13) — 4/4
-- =====================================================================

/-- χ-мост квартета в ℂ-форме (пере-экспорт `GiriLinked.giri_Bchi_eq_classNumber`
в нормировку b=24: `B_χ = −classNumber ℚ(√−p)`; p ≡ 3 mod 4, p ≥ 7). -/
theorem chi_bridge_cast (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    ((GiriMean.giri_Bchi p : ℤ) : ℂ) =
      -(NumberField.classNumber (ParamGround.KP p) : ℂ) := by
  rw [GiriLinked.giri_Bchi_eq_classNumber p hp7]
  push_cast
  ring

/-- 🏆 **ГЛАВНЫЙ ИТОГ b=24-FINAL (квартет мостов).** Для каждого простого
p ≡ 3 (mod 4), p ≠ 3, все четыре примитивных моста `B_{χψ} = −classNumber`
выполняются безусловно:
* ψ₁₂⁺ = χ₄χ₃:  `B_{χψ₁₂⁺} = −classNumber ℚ(√−3p)`   (ЭТОТ ФАЙЛ, §2);
* ψ₂₄⁺ = χ₃χ₈′: `B_{χψ₂₄⁺} = −classNumber ℚ(√−6p)`   (`B24Bridges`, K6p);
* ψ₈ = χ₈:      `B_{χψ₈} = −classNumber ℚ(√−2p)`     (`B24Bridges` ← `berndt_pilot4`);
* χ (главный):  `B_χ = −classNumber ℚ(√−p)`            (`GiriLinked` ← `param_full_close`). -/
theorem quartet_bridges (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (VarianceTh2.BchiPsi p 12 (OctalSpike.chiP p) B24Bridges.chi12C =
        -(NumberField.classNumber (K3pGround.K3P p) : ℂ)) ∧
      (VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) B24Bridges.psi24Plus =
        -(NumberField.classNumber (K6pGround.K6P p) : ℂ)) ∧
      (VarianceTh2.BchiPsi p 8 (OctalSpike.chiP p) K2pFinal.chi8C =
        -(NumberField.classNumber (K2pGround.K2P p) : ℂ)) ∧
      (((GiriMean.giri_Bchi p : ℤ) : ℂ) =
        -(NumberField.classNumber (ParamGround.KP p) : ℂ)) := by
  have hp7 : 7 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hmod : p % 4 = 3 := Fact.out
    omega
  exact ⟨BchiPsi_12_eq_neg_classNumber p hp3',
    B24Bridges.BchiPsi_24_eq_neg_classNumber p hp3',
    B24Bridges.BchiPsi_8_eq_neg_classNumber p,
    chi_bridge_cast p hp7⟩

/-- Цель-алиас: `B24Bridges.goal_psi12_bridge` доказана (пример-триггер для downstream). -/
example : B24Bridges.goal_psi12_bridge := goal_psi12_bridge_proved

-- =====================================================================
-- §4. ВИТРИНЫ
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 7: `B_{χψ₁₂⁺} = −4 = −h(−84)` (h(−84) = 4 — витрина K3p). -/
theorem BchiPsi_12_seven :
    VarianceTh2.BchiPsi 7 12 (OctalSpike.chiP 7) B24Bridges.chi12C = -4 := by
  have h7 : (7 : ℕ) ≠ 3 := by norm_num
  rw [BchiPsi_12_eq_neg_hMinus3P (p := 7) h7]
  have hb : K3pFinal.hMinus3P 7 h7 = K3pFinal.hMinus3P 7 (by norm_num) :=
    congrArg (fun hp => K3pFinal.hMinus3P 7 hp) (Subsingleton.elim _ _)
  rw [hb, K3pFinal.hMinus3P_seven]

/-- ВИТРИНА p = 11: `B_{χψ₁₂⁺} = −4 = −h(−132)`. -/
theorem BchiPsi_12_eleven :
    VarianceTh2.BchiPsi 11 12 (OctalSpike.chiP 11) B24Bridges.chi12C = -4 := by
  have h11 : (11 : ℕ) ≠ 3 := by norm_num
  rw [BchiPsi_12_eq_neg_hMinus3P (p := 11) h11]
  have hb : K3pFinal.hMinus3P 11 h11 = K3pFinal.hMinus3P 11 (by norm_num) :=
    congrArg (fun hp => K3pFinal.hMinus3P 11 hp) (Subsingleton.elim _ _)
  rw [hb, K3pFinal.hMinus3P_eleven]

/-- ВИТРИНА p = 19: `B_{χψ₁₂⁺} = −4 = −h(−228)`. -/
theorem BchiPsi_12_nineteen :
    VarianceTh2.BchiPsi 19 12 (OctalSpike.chiP 19) B24Bridges.chi12C = -4 := by
  have h19 : (19 : ℕ) ≠ 3 := by norm_num
  rw [BchiPsi_12_eq_neg_hMinus3P (p := 19) h19]
  have hb : K3pFinal.hMinus3P 19 h19 = K3pFinal.hMinus3P 19 (by norm_num) :=
    congrArg (fun hp => K3pFinal.hMinus3P 19 hp) (Subsingleton.elim _ _)
  rw [hb, K3pFinal.hMinus3P_nineteen]

/-- ВИТРИНА p = 71: `B_{χψ₁₂⁺} = −8 = −h(−852)` (домен формулы (13)). -/
theorem BchiPsi_12_seventy_one :
    VarianceTh2.BchiPsi 71 12 (OctalSpike.chiP 71) B24Bridges.chi12C = -8 := by
  have h71 : (71 : ℕ) ≠ 3 := by norm_num
  rw [BchiPsi_12_eq_neg_hMinus3P (p := 71) h71]
  have hb : K3pFinal.hMinus3P 71 h71 = K3pFinal.hMinus3P 71 (by norm_num) :=
    congrArg (fun hp => K3pFinal.hMinus3P 71 hp) (Subsingleton.elim _ _)
  rw [hb, K3pFinal.hMinus3P_seventy_one]

/-- 🏆 СВОДНАЯ ВИТРИНА p = 7 (все четыре поля квартета):
`h(ℚ(√−21)) = 4`, `h(ℚ(√−42)) = 4`, `h(ℚ(√−14)) = 4`, `h(ℚ(√−7)) = 1`
(= h(−84), h(−168), h(−56), h(−7)). -/
theorem quartet_witness_seven :
    (NumberField.classNumber (K3pGround.K3P 7) : ℂ) = 4 ∧
      (NumberField.classNumber (K6pGround.K6P 7) : ℂ) = 4 ∧
      (NumberField.classNumber (K2pGround.K2P 7) : ℂ) = 4 ∧
      (NumberField.classNumber (ParamGround.KP 7) : ℂ) = 1 := by
  refine ⟨K3pFinal.classNumber_K3P_seven, K6pFinal.classNumber_K6P_seven,
    K2pFinal.classNumber_K2P_seven, ?_⟩
  have h : ((NumberField.classNumber (ParamGround.KP 7) : ℤ) : ℂ) = (1 : ℂ) := by
    exact_mod_cast ParamFullClose.p7_classNumber_eq_one
  simpa using h

end Showcases

-- =====================================================================
-- §5. АУДИТ ЗАВИСИМОСТЕЙ
-- =====================================================================

#print axioms B24Final.sum_chi12_eq_Ssum
#print axioms B24Final.BchiPsi_12_eq_neg_hMinus3P
#print axioms B24Final.BchiPsi_12_eq_neg_classNumber
#print axioms B24Final.goal_psi12_bridge_proved
#print axioms B24Final.chi_bridge_cast
#print axioms B24Final.quartet_bridges
#print axioms B24Final.BchiPsi_12_seven
#print axioms B24Final.BchiPsi_12_seventy_one
#print axioms B24Final.quartet_witness_seven

end B24Final
