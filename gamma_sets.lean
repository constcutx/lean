import eb10_attack
import eb8_crt

/-!
# gamma_sets.lean — полные γ-наборы b = 10 (γ₁..γ₄) и b = 8 (γ₁, γ₃) — LEANIFY №91

Слой сборки №91 поверх ночных закрытий 2026-09-15:

* `eb8_crt.lean` — точка `EB8 1` (№52) **БЕЗУСЛОВНО** для `p ≡ 7 (mod 8)` (CRT-вывод);
* `eb10_attack.lean` — ветви 3 mod 8 точки `EB10 1` **БЕЗУСЛОВНО** (δ₀ = 0 / h₁).

## Что здесь сшито

**§1. b = 8, ветвь 7 mod 8 — БЕЗУСЛОВНО (новое!):**
`γ_{8,1} = h₁ − h₂/4`, `γ_{8,3} = h₁ + h₂/4` (h₂ = h(−2p)); полный набор `GammaSetB8`.

**§2. b = 8, ветвь 3 mod 8:** безусловная связка `γ₁ + γ₃ = 3h₁`; набор из ОДНОГО
скаляра γ₁ = (6h₁−h₂)/4 (H8-форма точки EB8 1; CRT-вывод `eb8_crt` работает только
при p ≡ 7 mod 8 — эта ветвь остаётся точкой).

**§3. b = 10:** структурные редукции: `γ₄ = γ₂ + (γ₅ − γ₁)` (7 mod 8),
`γ₃ = 2γ₄ − 2γ₂ + γ₁` (7 mod 8), `γ₄ = γ₅ − γ₁ − γ₂` (3 mod 8), `γ₃ = γ₁` (3 mod 8).

**§4. b = 10 — полные наборы четырёх ветвей из минимальных точек:**
3 mod 8: ОДНА точка `K51` (γ₁, γ₃ безусловны; γ₂ = K51; γ₄ структурно);
7 mod 8: ДВЕ точки `K1 ∧ K51` (γ₃, γ₄ — структурно).

**§5.** Витрины (ядро Lean). **§6.** Аудит.

## Остаток №91 (см. `ath/research/n91_assess.md`)

* b = 10: точка `K51` (= `EblockB1_b5.1`, все ветви) и `K1` на 7 mod 8;
* b = 8: ветвь 3 mod 8 — скаляр γ₁ = (6h₁−h₂)/4 (H8-форма точки EB8 1);
* `K52`/`K103` для γ-наборов не нужны (следуют/перекрываются структурой), остаются
  лишь как независимые сверки формы Th 7.1.

0 sorry / 0 axiom / 0 admit / 0 native_decide.

Сборка (cwd = ath/lean):
  python3 m2_compile.py gamma_sets.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace GammaSets

open GiriFreq

-- ============================================================
-- §0. ОПРЕДЕЛЕНИЯ γ-НАБОРОВ
-- ============================================================

/-- Полный γ-набор базы 8: значения γ_{8,1}, γ_{8,3}. -/
def GammaSetB8 (p : ℕ) [Fact p.Prime] (v1 v3 : ℚ) : Prop :=
  (gamma p 8 1 : ℚ) = v1 ∧ (gamma p 8 3 : ℚ) = v3

/-- Полный γ-набор базы 10: значения γ_{10,1}, γ_{10,2}, γ_{10,3}, γ_{10,4}. -/
def GammaSetB10 (p : ℕ) [Fact p.Prime] (v1 v2 v3 v4 : ℚ) : Prop :=
  (gamma p 10 1 : ℚ) = v1 ∧ (gamma p 10 2 : ℚ) = v2 ∧
    (gamma p 10 3 : ℚ) = v3 ∧ (gamma p 10 4 : ℚ) = v4

-- ============================================================
-- §0b. ТЕЛЕСКОПИЧЕСКИЕ СВЯЗКИ δ ↔ γ (локальные копии, 0 sorry)
-- ============================================================

private lemma d8_0 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 8 0 : ℚ) = (gamma p 8 1 : ℚ) := by
  have hZ : delta p 8 0 = gamma p 8 1 - gamma p 8 0 := by
    simpa using delta_eq_gamma_diff p 8 0 (by norm_num) (OctalAdv2.not_dvd_eight p) (by norm_num)
  have h' := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at h'
  rw [h', gamma_zero p 8]
  ring

private lemma d8_1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 8 1 : ℚ) = (gamma p 8 2 : ℚ) - (gamma p 8 1 : ℚ) := by
  have hZ : delta p 8 1 = gamma p 8 2 - gamma p 8 1 := by
    simpa using delta_eq_gamma_diff p 8 1 (by norm_num) (OctalAdv2.not_dvd_eight p) (by norm_num)
  exact_mod_cast hZ

private lemma d8_2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 8 2 : ℚ) = (gamma p 8 3 : ℚ) - (gamma p 8 2 : ℚ) := by
  have hZ : delta p 8 2 = gamma p 8 3 - gamma p 8 2 := by
    simpa using delta_eq_gamma_diff p 8 2 (by norm_num) (OctalAdv2.not_dvd_eight p) (by norm_num)
  exact_mod_cast hZ

private lemma d8_3 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 8 3 : ℚ) = (gamma p 8 4 : ℚ) - (gamma p 8 3 : ℚ) := by
  have hZ : delta p 8 3 = gamma p 8 4 - gamma p 8 3 := by
    simpa using delta_eq_gamma_diff p 8 3 (by norm_num) (OctalAdv2.not_dvd_eight p) (by norm_num)
  exact_mod_cast hZ

private lemma d10_1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 10 1 : ℚ) = (gamma p 10 2 : ℚ) - (gamma p 10 1 : ℚ) := by
  have hZ : delta p 10 1 = gamma p 10 2 - gamma p 10 1 := by
    simpa using delta_eq_gamma_diff p 10 1 (by norm_num) (OctalAdv2.not_dvd_ten p) (by norm_num)
  exact_mod_cast hZ

private lemma d10_2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 10 2 : ℚ) = (gamma p 10 3 : ℚ) - (gamma p 10 2 : ℚ) := by
  have hZ : delta p 10 2 = gamma p 10 3 - gamma p 10 2 := by
    simpa using delta_eq_gamma_diff p 10 2 (by norm_num) (OctalAdv2.not_dvd_ten p) (by norm_num)
  exact_mod_cast hZ

private lemma d10_3 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 10 3 : ℚ) = (gamma p 10 4 : ℚ) - (gamma p 10 3 : ℚ) := by
  have hZ : delta p 10 3 = gamma p 10 4 - gamma p 10 3 := by
    simpa using delta_eq_gamma_diff p 10 3 (by norm_num) (OctalAdv2.not_dvd_ten p) (by norm_num)
  exact_mod_cast hZ

private lemma d10_4 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (delta p 10 4 : ℚ) = (gamma p 10 5 : ℚ) - (gamma p 10 4 : ℚ) := by
  have hZ : delta p 10 4 = gamma p 10 5 - gamma p 10 4 := by
    simpa using delta_eq_gamma_diff p 10 4 (by norm_num) (OctalAdv2.not_dvd_ten p) (by norm_num)
  exact_mod_cast hZ

-- ============================================================
-- §1. b = 8, ветвь 7 mod 8 — БЕЗУСЛОВНО (закрытие EB8/№52)
-- ============================================================

/-- **b = 8, 7 mod 8: `γ_{8,1} = h₁ − h₂/4` — БЕЗУСЛОВНО** (h₂ = h(−2p)).
Композиция `eb8_crt` (S2int = 16p(γ₁−γ₃), CRT-вывод) и сборки `eb8_attack`. -/
theorem gamma_eight_one_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4 :=
  Eb8Attack.gammaOne_of_B8rel p hp8 hp7 (Eb8Crt.BchiPsi8_relation p hp8 hp7)

/-- **b = 8, 7 mod 8: `2(γ₁ − γ₃) = −h₂`** — БЕЗУСЛОВНО (мост `B_{χψ₈} = −h₂`). -/
theorem gamma_eight_three_sub_one_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    2 * ((gamma p 8 1 : ℚ) - (gamma p 8 3 : ℚ)) = -(K2pTh3.h2 p) :=
  Eb8Attack.h2rel_of_B8rel p (Eb8Crt.BchiPsi8_relation p hp8 hp7)

/-- **b = 8, 7 mod 8: `γ_{8,3} = h₁ + h₂/4` — БЕЗУСЛОВНО.** -/
theorem gamma_eight_three_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (gamma p 8 3 : ℚ) = K2pTh3.h1 p + K2pTh3.h2 p / 4 := by
  have h1 := gamma_eight_one_7mod8_uncond p hp8 hp7
  have hsub := gamma_eight_three_sub_one_7mod8 p hp8 hp7
  linarith

/-- **ПОЛНЫЙ γ-НАБОР b = 8, ветвь 7 mod 8 — БЕЗУСЛОВНО.** -/
theorem gamma_set_b8_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    GammaSetB8 p (K2pTh3.h1 p - K2pTh3.h2 p / 4) (K2pTh3.h1 p + K2pTh3.h2 p / 4) :=
  ⟨gamma_eight_one_7mod8_uncond p hp8 hp7, gamma_eight_three_7mod8_uncond p hp8 hp7⟩

-- ============================================================
-- §2. b = 8, ветвь 3 mod 8: связка γ₁ + γ₃ = 3h₁ (безусловно) и набор
--     из одного скаляра (H8-форма точки EB8 1 — остаётся точкой)
-- ============================================================

/-- **b = 8, 3 mod 8: `γ₁ + γ₃ = 3h₁` — БЕЗУСЛОВНО** (структура: δ₀ = −δ₁,
δ₃ = −δ₁, Σδ = 3h₁; γ₂ = 0 по P2). -/
theorem gamma8_one_add_three_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (gamma p 8 1 : ℚ) + (gamma p 8 3 : ℚ) = 3 * OctalClose.h1 p := by
  have hd0 := d8_0 p
  have hd1 := d8_1 p
  have hd2 := d8_2 p
  have hd3 := d8_3 p
  have hrel01 : (delta p 8 0 : ℚ) = -(delta p 8 1 : ℚ) := by
    have h := OctalAdv2.delta8_zero_eq_neg_one p hp8
    exact_mod_cast h
  have hrel31 : (delta p 8 3 : ℚ) = -(delta p 8 1 : ℚ) := by
    have h := OctalAdv2.delta8_three_eq_neg_one p
    exact_mod_cast h
  have hg2 : (gamma p 8 2 : ℚ) = 0 := by
    have h := OctalQuarter2.gamma_eight_two_3mod8 p hp8
    exact_mod_cast h
  have hsum : (∑ k ∈ Finset.range 4, (delta p 8 k : ℚ)) = 3 * OctalClose.h1 p :=
    OctalGammaBridge.sum_delta8_four_3mod8 p hp8 hp7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  linarith

/-- b = 8, 3 mod 8: γ₃ из одного скаляра γ₁ = (6h₁−c)/4 (γ₁ + γ₃ = 3h₁). -/
theorem gamma8_three_of_one_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) {c : ℚ}
    (hg1 : (gamma p 8 1 : ℚ) = (6 * OctalClose.h1 p - c) / 4) :
    (gamma p 8 3 : ℚ) = (6 * OctalClose.h1 p + c) / 4 := by
  have hsum := gamma8_one_add_three_3mod8 p hp8 hp7
  linarith

/-- **ПОЛНЫЙ γ-НАБОР b = 8, ветвь 3 mod 8 — из ОДНОЙ точки** `EblockB1_b8`
(скаляр γ₁ = (6h₁ − h₂)/4 — H8-форма точки EB8 1; CRT-вывод `eb8_crt` — только
p ≡ 7 mod 8, поэтому эта ветвь остаётся exact-точкой). -/
theorem gamma_set_b8_3mod8_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : BerndtPilot7.EblockB1_b8 p) (hp8 : p % 8 = 3) :
    GammaSetB8 p ((6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4)
      ((6 * OctalClose.h1 p + BerndtPilot2.h2 p) / 4) :=
  ⟨BerndtPilot7.gamma_eight_one_3mod8_of_Eblock p hp7 h hp8,
    BerndtPilot7.gamma_eight_three_3mod8_of_Eblock p hp7 h hp8⟩

/-- H8-набор b = 8 из ОДНОГО скаляра γ₁ (γ₃ не нужна: γ₃ = 3h₁ − γ₁). -/
theorem gamma_set_b8_3mod8_of_gamma_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p)
    (hg1 : (gamma p 8 1 : ℚ) = (6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4) :
    GammaSetB8 p ((6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4)
      ((6 * OctalClose.h1 p + BerndtPilot2.h2 p) / 4) :=
  ⟨hg1, gamma8_three_of_one_3mod8 p hp8 hp7 hg1⟩

-- ============================================================
-- §3. b = 10: СТРУКТУРНЫЕ РЕДУКЦИИ (безусловно)
-- ============================================================

/-- b = 10, 7 mod 8: `γ₄ = γ₂ + (γ₅ − γ₁)` (из δ₁ + δ₄ = 0). -/
theorem gamma_ten_four_eq_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    (gamma p 10 4 : ℚ) = (gamma p 10 2 : ℚ)
      + ((gamma p 10 5 : ℚ) - (gamma p 10 1 : ℚ)) := by
  have hd1 := d10_1 p
  have hd4 := d10_4 p
  have hrel : (delta p 10 1 : ℚ) + (delta p 10 4 : ℚ) = 0 := by
    have h := OctalAdv2.delta10_one_add_four p hp8
    exact_mod_cast h
  linarith

/-- b = 10, 7 mod 8: `γ₃ = 2γ₄ − 2γ₂ + γ₁` (из δ₁ − δ₂ = 2δ₃). -/
theorem gamma_ten_three_eq_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    (gamma p 10 3 : ℚ) = 2 * (gamma p 10 4 : ℚ) - 2 * (gamma p 10 2 : ℚ)
      + (gamma p 10 1 : ℚ) := by
  have hd1 := d10_1 p
  have hd2 := d10_2 p
  have hd3 := d10_3 p
  have hrel : (delta p 10 1 : ℚ) - (delta p 10 2 : ℚ) = 2 * (delta p 10 3 : ℚ) := by
    have h := OctalAdv2.delta10_one_sub_two p hp8
    exact_mod_cast h
  linarith

/-- b = 10, 3 mod 8: `γ₃ = γ₁` — БЕЗУСЛОВНО (δ₂ = −δ₁; `OctalAdv2`). -/
theorem gamma_ten_three_eq_one_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    (gamma p 10 3 : ℚ) = (gamma p 10 1 : ℚ) := by
  have h := OctalAdv2.gamma10_three_eq_one p hp8
  exact_mod_cast h

/-- b = 10, 3 mod 8: `γ₄ = γ₅ − γ₁ − γ₂` (из δ₄ = 2δ₀ + δ₁). -/
theorem gamma_ten_four_eq_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    (gamma p 10 4 : ℚ) = (gamma p 10 5 : ℚ) - (gamma p 10 1 : ℚ)
      - (gamma p 10 2 : ℚ) := by
  have hd0 := DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p
  have hd1 := d10_1 p
  have hd4 := d10_4 p
  have hrel : (delta p 10 4 : ℚ) = 2 * (delta p 10 0 : ℚ) + (delta p 10 1 : ℚ) := by
    have h := OctalAdv2.delta10_four_eq p hp8
    exact_mod_cast h
  linarith

/-- γ₂ из точки K51 (все ветви): `γ_{10,2} = γ_{5,1} = ((5−χ₅)h₁ − h₂)/4`. -/
theorem gamma_ten_two_of_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h5 : BerndtPilot7.EblockB1_b5 p) :
    (gamma p 10 2 : ℚ) =
      ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have hred : (gamma p 10 2 : ℚ) = (gamma p 5 1 : ℚ) := by
    exact_mod_cast BerndtPilot3.gamma_ten_two_reduce p
  rw [hred]
  exact BerndtPilot7.gamma_five_one_of_Eblock p hp7 h5

-- ============================================================
-- §4. b = 10: ПОЛНЫЕ НАБОРЫ ЧЕТЫРЁХ ВЕТВЕЙ
-- ============================================================

/-- **ПОЛНЫЙ набор b = 10, ветвь Th.1 (3 mod 8), из ОДНОЙ точки K51:**
(0, 3h₁/2 − h₂/4, 0, 3h₁/2 + h₂/4). γ₁, γ₃ — безусловны; γ₄ — структурно. -/
theorem gamma_set_b10_th1_3mod8_of_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h5 : BerndtPilot7.EblockB1_b5 p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GammaSetB10 p 0 (3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4) 0
      (3 * OctalClose.h1 p / 2 + OctalClose.h2 p / 4) := by
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th1_three p hp8 hord]
    norm_num
  have hg1 : (gamma p 10 1 : ℚ) = 0 :=
    Eb10Attack.gamma_ten_one_th1_of_ord p hp7 hp8 hord
  have hg2 : (gamma p 10 2 : ℚ) = 3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4 := by
    have h := gamma_ten_two_of_K51 p hp7 h5
    rw [h, hc5]
    ring
  have hg3 : (gamma p 10 3 : ℚ) = 0 := by
    rw [gamma_ten_three_eq_one_3mod8 p hp8, hg1]
  have hg5 : (gamma p 10 5 : ℚ) = 3 * OctalClose.h1 p := by
    have h := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
    have hc2 : (chi p 2 : ℚ) = -1 := by
      rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
      norm_num
    rw [h, hc2]
    ring
  have hg4 : (gamma p 10 4 : ℚ) = 3 * OctalClose.h1 p / 2 + OctalClose.h2 p / 4 := by
    rw [gamma_ten_four_eq_3mod8 p hp8, hg5, hg1, hg2]
    ring
  exact ⟨hg1, hg2, hg3, hg4⟩

/-- **ПОЛНЫЙ набор b = 10, ветвь Th.2 (3 mod 8), из ОДНОЙ точки K51:**
(h₁, h₁ − h₂/4, h₁, h₁ + h₂/4). -/
theorem gamma_set_b10_th2_3mod8_of_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h5 : BerndtPilot7.EblockB1_b5 p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    GammaSetB10 p (OctalClose.h1 p) (OctalClose.h1 p - OctalClose.h2 p / 4)
      (OctalClose.h1 p) (OctalClose.h1 p + OctalClose.h2 p / 4) := by
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th2_three p hp8 hord]
    norm_num
  have hg1 : (gamma p 10 1 : ℚ) = OctalClose.h1 p :=
    Eb10Attack.gamma_ten_one_th2_of_ord p hp7 hp8 hord
  have hg2 : (gamma p 10 2 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 4 := by
    have h := gamma_ten_two_of_K51 p hp7 h5
    rw [h, hc5]
    ring
  have hg3 : (gamma p 10 3 : ℚ) = OctalClose.h1 p := by
    rw [gamma_ten_three_eq_one_3mod8 p hp8, hg1]
  have hg5 : (gamma p 10 5 : ℚ) = 3 * OctalClose.h1 p := by
    have h := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
    have hc2 : (chi p 2 : ℚ) = -1 := by
      rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
      norm_num
    rw [h, hc2]
    ring
  have hg4 : (gamma p 10 4 : ℚ) = OctalClose.h1 p + OctalClose.h2 p / 4 := by
    rw [gamma_ten_four_eq_3mod8 p hp8, hg5, hg1, hg2]
    ring
  exact ⟨hg1, hg2, hg3, hg4⟩

/-- **ПОЛНЫЙ набор b = 10, ветвь Th.1 (7 mod 8), из ДВУХ точек K1 ∧ K51:**
(h₁ − h₂/2, h₁ − h₂/4, h₁ + h₂/2, h₁ + h₂/4). -/
theorem gamma_set_b10_th1_7mod8_of_K1_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hK1 : DeltaAdv3.EBlockB10K1 p)
    (h5 : BerndtPilot7.EblockB1_b5 p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GammaSetB10 p (OctalClose.h1 p - OctalClose.h2 p / 2)
      (OctalClose.h1 p - OctalClose.h2 p / 4)
      (OctalClose.h1 p + OctalClose.h2 p / 2)
      (OctalClose.h1 p + OctalClose.h2 p / 4) := by
  have hc2 : (chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th1_seven p hp8 hord]
    norm_num
  have hg1 : (gamma p 10 1 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 2 := by
    have h := DeltaAdv3.gamma_ten_one_of_K1 p hp7 hK1
    rw [h, BerndtPilot3.chi_ten_eq_mul_q p, hc2]
    ring
  have hg2 : (gamma p 10 2 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 4 := by
    have h := gamma_ten_two_of_K51 p hp7 h5
    rw [h, hc5]
    ring
  have hg5 : (gamma p 10 5 : ℚ) = OctalClose.h1 p := by
    have h := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
    rw [h, hc2]
    ring
  have hg4 : (gamma p 10 4 : ℚ) = OctalClose.h1 p + OctalClose.h2 p / 4 := by
    rw [gamma_ten_four_eq_7mod8 p hp8, hg1, hg2, hg5]
    ring
  have hg3 : (gamma p 10 3 : ℚ) = OctalClose.h1 p + OctalClose.h2 p / 2 := by
    rw [gamma_ten_three_eq_7mod8 p hp8, hg1, hg2, hg4]
    ring
  exact ⟨hg1, hg2, hg3, hg4⟩

/-- **ПОЛНЫЙ набор b = 10, ветвь Th.2 (7 mod 8), из ДВУХ точек K1 ∧ K51:**
(h₁ − h₂/2, 3h₁/2 − h₂/4, h₁ + h₂/2, 3h₁/2 + h₂/4). -/
theorem gamma_set_b10_th2_7mod8_of_K1_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hK1 : DeltaAdv3.EBlockB10K1 p)
    (h5 : BerndtPilot7.EblockB1_b5 p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    GammaSetB10 p (OctalClose.h1 p - OctalClose.h2 p / 2)
      (3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4)
      (OctalClose.h1 p + OctalClose.h2 p / 2)
      (3 * OctalClose.h1 p / 2 + OctalClose.h2 p / 4) := by
  have hc2 : (chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th2_seven p hp8 hord]
    norm_num
  have hg1 : (gamma p 10 1 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 2 := by
    have h := DeltaAdv3.gamma_ten_one_of_K1 p hp7 hK1
    rw [h, BerndtPilot3.chi_ten_eq_mul_q p, hc2]
    ring
  have hg2 : (gamma p 10 2 : ℚ) = 3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4 := by
    have h := gamma_ten_two_of_K51 p hp7 h5
    rw [h, hc5]
    ring
  have hg5 : (gamma p 10 5 : ℚ) = OctalClose.h1 p := by
    have h := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
    rw [h, hc2]
    ring
  have hg4 : (gamma p 10 4 : ℚ) = 3 * OctalClose.h1 p / 2 + OctalClose.h2 p / 4 := by
    rw [gamma_ten_four_eq_7mod8 p hp8, hg1, hg2, hg5]
    ring
  have hg3 : (gamma p 10 3 : ℚ) = OctalClose.h1 p + OctalClose.h2 p / 2 := by
    rw [gamma_ten_three_eq_7mod8 p hp8, hg1, hg2, hg4]
    ring
  exact ⟨hg1, hg2, hg3, hg4⟩

-- ============================================================
-- §5. ВИТРИНЫ (ядро Lean)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА: b = 8, p = 7 (7 mod 8) — (γ₁, γ₃) = (0, 2) — БЕЗУСЛОВНО. -/
theorem gamma_set_b8_seven_uncond : GammaSetB8 7 0 2 := by
  have h := gamma_set_b8_7mod8_uncond 7 (by norm_num) (by norm_num)
  rw [K2pTh3.h1_seven, K2pTh3.h2_seven] at h
  rw [show ((1 : ℚ) - 4 / 4) = 0 by norm_num,
    show ((1 : ℚ) + 4 / 4) = 2 by norm_num] at h
  exact h

/-- ВИТРИНА: b = 8, p = 23 (7 mod 8) — (γ₁, γ₃) = (2, 4) — БЕЗУСЛОВНО. -/
theorem gamma_set_b8_twentythree_uncond : GammaSetB8 23 2 4 := by
  have h := gamma_set_b8_7mod8_uncond 23 (by norm_num) (by norm_num)
  rw [K2pTh3.h1_twentythree, K2pTh3.h2_twentythree] at h
  rw [show ((3 : ℚ) - 4 / 4) = 2 by norm_num,
    show ((3 : ℚ) + 4 / 4) = 4 by norm_num] at h
  exact h

/-- ВИТРИНА: b = 8, p = 19 (3 mod 8) — (γ₁, γ₃) = (0, 3) — из одной точки
`EblockB1_b8 19` (ядро Lean). -/
theorem gamma_set_b8_nineteen_3mod8 : GammaSetB8 19 0 3 := by
  have h := gamma_set_b8_3mod8_of_Eblock 19 (by norm_num)
    BerndtPilot9.EblockB1_b8_nineteen (by norm_num)
  have h1v : OctalClose.h1 19 = 1 := BerndtPilot2.h1_val_nineteen
  have h2v : BerndtPilot2.h2 19 = 6 := BerndtPilot2.h2_val_nineteen
  rw [h1v, h2v] at h
  rw [show ((6 : ℚ) * 1 - 6) / 4 = 0 by norm_num,
    show ((6 : ℚ) * 1 + 6) / 4 = 3 by norm_num] at h
  exact h

/-- ВИТРИНА: b = 10, p = 67 (3 mod 8, Th.1) — полный набор из ОДНОЙ точки K51:
(0, −3, 0, 6) (ядро Lean). -/
theorem gamma_set_b10_sixtyseven_th1 : GammaSetB10 67 0 (-3) 0 6 := by
  have h := gamma_set_b10_th1_3mod8_of_K51 67 (by norm_num)
    BerndtPilot7.EblockB1_b5_sixtyseven (by norm_num)
    OctalUltimate.orderOf_10_sixtyseven
  have h1v : OctalClose.h1 67 = 1 := BerndtPilot3.h1_val_sixtyseven
  have h5v : OctalClose.h2 67 = 18 := BerndtPilot3.h5_val_sixtyseven
  rw [h1v, h5v] at h
  rw [show ((3 : ℚ) * 1 / 2 - 18 / 4) = -3 by norm_num,
    show ((3 : ℚ) * 1 / 2 + 18 / 4) = 6 by norm_num] at h
  exact h

/-- ВИТРИНА: b = 10, p = 19 (3 mod 8, Th.2) — полный набор из ОДНОЙ точки K51:
(1, −1, 1, 3) (ядро Lean). -/
theorem gamma_set_b10_nineteen_th2 : GammaSetB10 19 1 (-1) 1 3 := by
  have h := gamma_set_b10_th2_3mod8_of_K51 19 (by norm_num)
    BerndtPilot9.EblockB1_b5_nineteen (by norm_num)
    (by simpa using OctalClose.orderOf_10_nineteen)
  have h1v : OctalClose.h1 19 = 1 := BerndtPilot3.h1_val_nineteen
  have h5v : OctalClose.h2 19 = 8 := BerndtPilot3.h5_val_nineteen
  rw [h1v, h5v] at h
  rw [show ((1 : ℚ) - 8 / 4) = -1 by norm_num,
    show ((1 : ℚ) + 8 / 4) = 3 by norm_num] at h
  exact h

/-- ВИТРИНА: b = 10, p = 7 (7 mod 8, Th.2) — полный набор из ДВУХ точек K1 ∧ K51:
(0, 1, 2, 2) (ядро Lean; K1/K51 — инстансы). -/
theorem gamma_set_b10_seven_th2_7mod8 : GammaSetB10 7 0 1 2 2 := by
  have hK1 : DeltaAdv3.EBlockB10K1 7 :=
    DeltaAdv3.eblockB1_b10_to_K1 7 BerndtPilot7.EblockB1_b10_seven
  have h := gamma_set_b10_th2_7mod8_of_K1_K51 7 (by norm_num) hK1
    BerndtPilot7.EblockB1_b5_seven (by norm_num)
    (by simpa using OctalClose.orderOf_10_seven)
  have h1v : OctalClose.h1 7 = 1 := BerndtPilot3.h1_val_seven
  have h5v : OctalClose.h2 7 = 2 := BerndtPilot3.h5_val_seven
  rw [h1v, h5v] at h
  rw [show ((1 : ℚ) - 2 / 2) = 0 by norm_num,
    show ((3 : ℚ) * 1 / 2 - 2 / 4) = 1 by norm_num,
    show ((1 : ℚ) + 2 / 2) = 2 by norm_num,
    show ((3 : ℚ) * 1 / 2 + 2 / 4) = 2 by norm_num] at h
  exact h

end Showcases

-- ============================================================
-- §6. АУДИТ ЯДРА
-- ============================================================

#print axioms GammaSets.gamma_eight_one_7mod8_uncond
#print axioms GammaSets.gamma_set_b8_7mod8_uncond
#print axioms GammaSets.gamma8_one_add_three_3mod8
#print axioms GammaSets.gamma_set_b8_3mod8_of_gamma_one
#print axioms GammaSets.gamma_ten_four_eq_7mod8
#print axioms GammaSets.gamma_ten_three_eq_7mod8
#print axioms GammaSets.gamma_ten_four_eq_3mod8
#print axioms GammaSets.gamma_set_b10_th1_3mod8_of_K51
#print axioms GammaSets.gamma_set_b10_th2_3mod8_of_K51
#print axioms GammaSets.gamma_set_b10_th1_7mod8_of_K1_K51
#print axioms GammaSets.gamma_set_b10_th2_7mod8_of_K1_K51
#print axioms GammaSets.gamma_set_b10_sixtyseven_th1

end GammaSets
