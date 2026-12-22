import k6p_final
import k3p_ground
import berndt_pilot4
import giri_linked

/-!
# b24_bridges.lean — мосты `B_{χψ} = −h` для b=24-пакета (формула (13) статьи
Girstmair arXiv:2606.04512)

Частотная теорема базы b = 24 (class number case) выражает `γ_{24,k}` через
**четыре** обобщённых числа Бернулли `B_{χψ}`:
* `ψ = 1` (главный, conductor 1):      `B_{χ·1} = (1−χ(2))(1−χ(3))·(−h(−p))`   (множитель (10));
* `ψ = ψ₈` (после лифта mod 8→24):     `B_{χ·ψ̂₈} = (1+χ(3))·(−h(−2p))`        (множитель (10));
* `ψ = ψ₁₂⁺ = χ₄·χ₃` (conductor 12):   `B_{χψ₁₂⁺} = −h(−3p)`                  (множитель 1);
* `ψ = ψ₂₄⁺ = χ₃·χ₈'` (conductor 24):  `B_{χψ₂₄⁺} = −h(−6p)`                 (множитель 1).

Статус четырёх примитивных мостов (`B_{χψ_f} = −h`):
| ψ_f | поле | мост | где |
|---|---|---|---|
| 1 | ℚ(√−p) | `B_χ = −classNumber K_p` | `giri_linked.giri_Bchi_eq_classNumber` (в другой нормировке) |
| χ₈ = (2/·) | ℚ(√−2p) | `B_{χχ₈} = −h(−2p)` | `berndt_pilot4` (`BchiPsi_eight_eq_neg_classNumber`) — ✅ |
| χ₄χ₃ | ℚ(√−3p), D=−12p | `B_{χχ₄χ₃} = −h(−3p)` | ждёт `k3p_final` (цель `goal_psi12_bridge`) |
| ψ₂₄⁺ = χ₃χ₈' | ℚ(√−6p), D=−24p | `B_{χψ₂₄⁺} = −h(−6p)` | **ЭТОТ ФАЙЛ — доказано ниже** (K6p закрыт 14.09) |

## Что доказано в этом файле (0 sorry/axiom/admit/unsafe)

* §1 **ГЛАВНЫЙ МОСТ**: `BchiPsi_24_eq_neg_hMinus6P` / `..._classNumber`:
  `B_{χψ₂₄⁺} = −h(−6p) = −classNumber ℚ(√−6p)` для p ≡ 3 (mod 4), p ≠ 3 — БЕЗУСЛОВНО
  (композиция суммового моста `chi24C`/`chi6pM` = χ_{−24p} и 🏆 `K6pFinal.main_theorem_K6p`).
* §2 пере-экспорт готового моста ψ₈ (`B_{χψ₈} = −classNumber ℚ(√−2p)`) в нормировке b=24.
* §3 ЦЕЛИ следующих волн (def-цели, без sorry): `goal_psi12_bridge` (нужен k3p_final),
  `goal_principal_bridge` и `goal_psi8lift_bridge` (множители приведения (10) mod 24 —
  закроет `b24_close.lean` после K3p).
* §4 витрины ядра: p = 7, 11, 19 (`B_{χψ₂₄⁺} = −4, −8, −8`).
* §5 `#print axioms` — аудит.

Замечание по обозначениям статьи: ψ₈⁺ = χ₈ (чётный), ψ₈⁻ = χ₄·χ₈ = χ₈' (нечётный);
ψ₂₄⁺ = ψ₃⁻·ψ₈⁻ = χ₃·χ₈' = `K6pFinal.chi24C`; χ_{−24p} = χ_p ⊗ ψ₂₄⁺ (CRT 24p ≅ p × 24).

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py b24_bridges --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace B24Bridges

-- =====================================================================
-- §0. ХАРАКТЕРЫ КВАРТЕТА b = 24
-- =====================================================================

/-- ψ₂₄⁺ = χ₃·χ₈' (mod 24) — примитивный чётный квадратичный характер
conductor 24 из формул (13)/(14); совпадает с `K6pFinal.chi24C` (= χ₈' ⊗ χ₃). -/
abbrev psi24Plus : MulChar (ZMod 24) ℂ := K6pFinal.chi24C

/-- ℂ-лифт `ZMod.χ₄ = χ_{−4}` (mod 4; значения 0, ±1). -/
noncomputable def chi4C : MulChar (ZMod 4) ℂ where
  toFun x := ((ZMod.χ₄ x : ℤ) : ℂ)
  map_one' := by norm_num
  map_mul' := by
    intro x y
    rw [map_mul]
    push_cast
    ring
  map_nonunit' := by
    intro x hx
    rw [MulChar.map_nonunit ZMod.χ₄ hx]
    norm_num

/-- 4 и 3 взаимно просты (CRT 12 ≅ 4 × 3). -/
private lemma coprime_four_three : Nat.Coprime 4 3 := by decide

/-- ψ₁₂⁺ = χ₄·χ₃ (mod 12) — чётный квадратичный характер conductor 12
(примитивный мост `B_{χψ₁₂⁺} = −h(−3p)` — цель `goal_psi12_bridge`). -/
noncomputable def chi12C : MulChar (ZMod 12) ℂ :=
  OctalSpike.pull chi4C (OctalSpike.crtFst coprime_four_three).toMonoidHom *
    OctalSpike.pull (OctalSpike.chiP 3) (OctalSpike.crtSnd coprime_four_three).toMonoidHom

/-- Лифт ψ₈ = χ₈ = (2/·) с mod 8 на mod 24 (0 на необратимых mod 24). -/
noncomputable def psi8Lift24 : MulChar (ZMod 24) ℂ :=
  OctalSpike.pull K2pFinal.chi8C
    (ZMod.castHom (by norm_num : 8 ∣ 24) (ZMod 8)).toMonoidHom

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N` (нулевой член B-сумм равен нулю). -/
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

-- =====================================================================
-- §1. ГЛАВНЫЙ МОСТ: B_{χψ₂₄⁺} = −h(−6p) = −classNumber ℚ(√−6p)
-- =====================================================================

/-- **Суммовой мост**: `Σ_{k∈Icc 1 (24p−1)} k·χ_p(k)·ψ₂₄⁺(k) = S(χ_{−24p}) = GlueM.Ssum (24p) (chi6pM)`
— почленное отождествление `χ_p(k)·ψ₂₄⁺(k) = chi6pM(k)` (характер Кронекера χ_{−24p})
через `chi6pM_natCast`/`chi24C_natCast` и переиндексацию `range ↔ Icc` и `range ↔ ZMod`. -/
theorem sum_chi24_eq_Ssum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (∑ k ∈ (Finset.Icc 1 (24 * p - 1) : Finset ℕ),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * K6pFinal.chi24C (k : ZMod 24)))
      = GlueM.Ssum (24 * p) (K6pFinal.chi6pM p hp3') := by
  have h24 : 1 ≤ 24 * p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  -- почленное тождество χ_p(k)·ψ₂₄⁺(k) = χ_{−24p}(k) на k < 24p
  have hterm : ∀ k ∈ Finset.range (24 * p),
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * K6pFinal.chi24C (k : ZMod 24)) =
        K6pFinal.chi6pM p hp3' ((k : ℕ) : ZMod (24 * p)) * (k : ℂ) := by
    intro k _
    rw [K6pFinal.chi6pM_natCast (p := p) (n := k), K6pFinal.chi24C_natCast k]
    ring
  have hIcc : (∑ k ∈ (Finset.Icc 1 (24 * p - 1) : Finset ℕ),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * K6pFinal.chi24C (k : ZMod 24)))
      = ∑ k ∈ Finset.range (24 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * K6pFinal.chi24C (k : ZMod 24)) := by
    rw [range_eq_insert_Icc (N := 24 * p) h24, Finset.sum_insert (by simp)]
    simp
  have hSsum : (∑ k ∈ Finset.range (24 * p),
        K6pFinal.chi6pM p hp3' ((k : ℕ) : ZMod (24 * p)) * (k : ℂ))
      = GlueM.Ssum (24 * p) (K6pFinal.chi6pM p hp3') := by
    unfold GlueM.Ssum
    rw [← GlueM.sum_range_eq_sum_zmod (24 * p)
      (fun a : ZMod (24 * p) => K6pFinal.chi6pM p hp3' a * (a.val : ℂ))]
    apply Finset.sum_congr rfl
    intro k hk
    have hlt : k < 24 * p := Finset.mem_range.mp hk
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact hIcc.trans ((Finset.sum_congr rfl hterm).trans hSsum)

/-- **ГЛАВНЫЙ МОСТ (b = 24, ψ₂₄⁺).** `B_{χψ₂₄⁺} = −h(−6p)` (= `+S6/(24p)`) для
p ≡ 3 (mod 4), p ≠ 3 — безусловно (композиция суммового моста и 🏆 `K6pFinal.hMinus6P`). -/
theorem BchiPsi_24_eq_neg_hMinus6P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) K6pFinal.chi24C =
      -(K6pFinal.hMinus6P p hp3') := by
  have hsum := sum_chi24_eq_Ssum p hp3'
  unfold VarianceTh2.BchiPsi K6pFinal.hMinus6P
  rw [Nat.mul_comm p 24, hsum, div_eq_mul_inv]
  ring

/-- **ГЛАВНЫЙ МОСТ (classNumber-форма).** `B_{χψ₂₄⁺} = −classNumber ℚ(√−6p)`
(p ≡ 3 mod 4, p ≠ 3) — безусловно, через `K6pFinal.main_theorem_K6p`. -/
theorem BchiPsi_24_eq_neg_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) K6pFinal.chi24C =
      -(NumberField.classNumber (K6pGround.K6P p) : ℂ) := by
  rw [BchiPsi_24_eq_neg_hMinus6P p hp3', K6pFinal.main_theorem_K6p p hp3']

-- =====================================================================
-- §2. ПЕРЕ-ЭКСПОРТ: примитивный мост ψ₈ (B_{χψ₈} = −h(−2p))
-- =====================================================================

/-- Примитивный мост ψ₈ = χ₈ = (2/·): `B_{χψ₈} = −classNumber ℚ(√−2p)` (пере-экспорт
безусловного моста `BerndtPilot4.BchiPsi_eight_eq_neg_classNumber` в нормировке b=24). -/
theorem BchiPsi_8_eq_neg_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    VarianceTh2.BchiPsi p 8 (OctalSpike.chiP p) K2pFinal.chi8C =
      -(NumberField.classNumber (K2pGround.K2P p) : ℂ) :=
  BerndtPilot4.BchiPsi_eight_eq_neg_classNumber p

-- =====================================================================
-- §3. ЦЕЛИ СЛЕДУЮЩИХ ВОЛН (def-цели; НЕ закрыты)
-- =====================================================================

/-- ЦЕЛЬ (закроется после `k3p_final`): примитивный мост `B_{χψ₁₂⁺} = −h(−3p)`
(ψ₁₂⁺ = χ₄·χ₃, D = −12p при p ≡ 3 mod 4). Входы: `K3pGround.K3P`, `K3pFinal.hMinus3P`. -/
def goal_psi12_bridge : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3),
    VarianceTh2.BchiPsi p 12 (OctalSpike.chiP p) chi12C =
      -(NumberField.classNumber (K3pGround.K3P p) : ℂ)

/-- ЦЕЛЬ (множитель приведения (10) для главного ψ, база 24):
`B_{χ·1} = (1−χ(2))(1−χ(3))·(−classNumber ℚ(√−p))` (p ≡ 3 mod 4, p ≥ 7). -/
def goal_principal_bridge : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p),
    VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) (1 : MulChar (ZMod 24) ℂ) =
      (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)) *
        (1 - OctalSpike.chiP p ((3 : ℕ) : ZMod p)) *
          (-(NumberField.classNumber (ParamGround.KP p) : ℂ))

/-- ЦЕЛЬ (множитель (10) для лифта ψ₈ с mod 8 на mod 24, χ₈(3) = −1):
`B_{χψ̂₈} = (1+χ(3))·(−classNumber ℚ(√−2p))` (p ≡ 3 mod 4). -/
def goal_psi8lift_bridge : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)],
    VarianceTh2.BchiPsi p 24 (OctalSpike.chiP p) psi8Lift24 =
      (1 + OctalSpike.chiP p ((3 : ℕ) : ZMod p)) *
        (-(NumberField.classNumber (K2pGround.K2P p) : ℂ))

-- =====================================================================
-- §4. ВИТРИНЫ ЯДРА
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 7: `B_{χψ₂₄⁺} = −4 = −h(−168)` (h(−168) = 4 — витрина K6p). -/
theorem BchiPsi_24_sixP_seven :
    VarianceTh2.BchiPsi 7 24 (OctalSpike.chiP 7) K6pFinal.chi24C = -4 := by
  have h7 : (7 : ℕ) ≠ 3 := by norm_num
  rw [BchiPsi_24_eq_neg_hMinus6P (p := 7) h7]
  have hb : K6pFinal.hMinus6P 7 h7 = K6pFinal.hMinus6P 7 (by norm_num : (7 : ℕ) ≠ 3) :=
    congrArg (fun hp => K6pFinal.hMinus6P 7 hp) (Subsingleton.elim _ _)
  rw [hb, K6pFinal.hMinus6P_seven]

/-- ВИТРИНА p = 11: `B_{χψ₂₄⁺} = −8 = −h(−264)`. -/
theorem BchiPsi_24_sixP_eleven :
    VarianceTh2.BchiPsi 11 24 (OctalSpike.chiP 11) K6pFinal.chi24C = -8 := by
  have h11 : (11 : ℕ) ≠ 3 := by norm_num
  rw [BchiPsi_24_eq_neg_hMinus6P (p := 11) h11]
  have hb : K6pFinal.hMinus6P 11 h11 =
      K6pFinal.hMinus6P 11 (by norm_num : (11 : ℕ) ≠ 3) :=
    congrArg (fun hp => K6pFinal.hMinus6P 11 hp) (Subsingleton.elim _ _)
  rw [hb, K6pFinal.hMinus6P_eleven]

/-- ВИТРИНА p = 19: `B_{χψ₂₄⁺} = −8 = −h(−456)`. -/
theorem BchiPsi_24_sixP_nineteen :
    VarianceTh2.BchiPsi 19 24 (OctalSpike.chiP 19) K6pFinal.chi24C = -8 := by
  have h19 : (19 : ℕ) ≠ 3 := by norm_num
  rw [BchiPsi_24_eq_neg_hMinus6P (p := 19) h19]
  have hb : K6pFinal.hMinus6P 19 h19 =
      K6pFinal.hMinus6P 19 (by norm_num : (19 : ℕ) ≠ 3) :=
    congrArg (fun hp => K6pFinal.hMinus6P 19 hp) (Subsingleton.elim _ _)
  rw [hb, K6pFinal.hMinus6P_nineteen]

end Showcases

-- =====================================================================
-- §5. АУДИТ ЗАВИСИМОСТЕЙ
-- =====================================================================

#print axioms B24Bridges.sum_chi24_eq_Ssum
#print axioms B24Bridges.BchiPsi_24_eq_neg_hMinus6P
#print axioms B24Bridges.BchiPsi_24_eq_neg_classNumber
#print axioms B24Bridges.BchiPsi_8_eq_neg_classNumber
#print axioms B24Bridges.BchiPsi_24_sixP_seven
#print axioms B24Bridges.BchiPsi_24_sixP_eleven
#print axioms B24Bridges.BchiPsi_24_sixP_nineteen

end B24Bridges
