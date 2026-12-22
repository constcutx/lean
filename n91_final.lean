import gamma_sets
import eb10_7m8
import berndt_pilot12

/-!
# n91_final.lean — №91 ЗАКРЫТ: полные γ-наборы b = 10 (γ₁..γ₄) и b = 8 (γ₁, γ₃) — БЕЗУСЛОВНО

**Дата:** 2026-09-15 (вечер). **Задача:** N91-FINAL — закрыть №91 до конца после
EB-закрытий №52 (`eb8_crt` + `berndt_pilot12`: обе ветви b = 8) и №90
(`eb10_attack` + `eb10_7m8`: обе ветви точки `EB10 1`). Отчёт: `ath/research/n91_final.md`.

## Главная идея (K51 больше не точка)

Последняя точка №91, `K51 = EblockB1_b5.1` (`γ_{5,1} = ((5−χ₅)h₁ − h₅)/4`),
**выводится** из безусловных входов:

* `W`-сумма (`OctalUltimate.half_ten_dirichlet`): `Σ_{k<5}(9−2k)δ_k = (10−χ₁₀)h₁`;
* структурные δ-тождества ветвей (`OctalAdv2`, собраны в `gamma_sets`):
  `γ₃ = γ₁`, `γ₄ = γ₅ − γ₁ − γ₂` (3 mod 8) и `γ₄ = γ₂ + (γ₅−γ₁)`,
  `γ₃ = 2γ₄ − 2γ₂ + γ₁` (7 mod 8);
* P1: `γ_{10,5} = (2−χ₂)h₁` (`OctalGammaBridge.gamma_ten_five_eq_h1`);
* НОВОЕ БЕЗУСЛОВНОЕ (`eb10_7m8`): `2(γ_{10,2} − γ_{10,4}) = −h₅` (мост `B_{χψ₅} = −h₅`).

Следствия (все — без `EblockB1_b5`, без `ord`-гипотез):

* **3 mod 8:** из `W` и `γ₃ = γ₁` мгновенно `2γ_{10,1} = (1+χ₅)h₁`, т.е.
  `γ₁ = γ₃ = 0` (χ₅=−1) или `h₁` (χ₅=+1) — усиление `eb10_attack` (там Th.1/Th.2
  требовали гипотез на `orderOf 10`);
* **3 mod 8:** `γ₂ = ((5−χ₅)h₁ − h₅)/4`, `γ₄ = ((5−χ₅)h₁ + h₅)/4`;
* **7 mod 8:** `γ₁ = h₁ − h₅/2` (`eb10_7m8`), `γ₂ = ((5−χ₅)h₁ − h₅)/4`,
  `γ₃ = h₁ + h₅/2`, `γ₄ = ((5−χ₅)h₁ + h₅)/4`.

## Итоговая таблица №91 (всё — ядро Lean, 0 sorry)

| набор | ветвь | статус |
|---|---|---|
| b = 10 (γ₁..γ₄) | 3 mod 8 | ✅ **БЕЗУСЛОВНО** (`gamma_set_b10_3mod8_uncond`) |
| b = 10 (γ₁..γ₄) | 7 mod 8 | ✅ **БЕЗУСЛОВНО** (`gamma_set_b10_7mod8_uncond`) |
| b = 8 (γ₁, γ₃) | 3 mod 8 (H8) | ✅ **БЕЗУСЛОВНО** (`gamma_set_b8_3mod8_uncond`, через `berndt_pilot12`) |
| b = 8 (γ₁, γ₃) | 7 mod 8 | ✅ **БЕЗУСЛОВНО** (`gamma_set_b8_7mod8_uncond`) |

Плюс: база 5 `γ_{5,1}`, `γ_{5,2}` — БЕЗУСЛОВНО (`gamma_five_one/two_uncond`) — интерфейс
K51/K52 закрыт по значениям. Вне №91 остаются лишь E-блок-тождества как таковые
(`EblockB1_b5`, SUZ'95 Eq. (6)) — они больше не нужны для γ-наборов.

0 sorry / 0 axiom / 0 admit / 0 native_decide.

Сборка (cwd = ath/lean):
  python3 m2_compile.py n91_final.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace N91Final

open GiriFreq

open GammaSets

-- ============================================================
-- §0. СЛУЖЕБНОЕ: W-сумма в форме h₁ и P1 по ветвям
-- ============================================================

/-- `Σ_{k<5}(9−2k)δ_{10,k} = (10−χ₁₀)h₁` — в форме `h₁` (а не `h1Dirichlet`). -/
private lemma half_ten_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = (10 - (chi p 10 : ℚ)) * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have h := OctalUltimate.half_ten_dirichlet p hp2 (Fact.out : p % 4 = 3)
  rw [← OctalClose.h1_eq_dirichlet p hp7] at h
  exact h

/-- P1 на ветви 3 mod 8: `γ_{10,5} = 3h₁` (χ₂ = −1). -/
private lemma gamma_ten_five_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (gamma p 10 5 : ℚ) = 3 * OctalClose.h1 p := by
  have h := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  rw [h, hc2]
  ring

/-- P1 на ветви 7 mod 8: `γ_{10,5} = h₁` (χ₂ = +1). -/
private lemma gamma_ten_five_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (gamma p 10 5 : ℚ) = OctalClose.h1 p := by
  have h := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
  have hc2 : (chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  rw [h, hc2]
  ring

-- ============================================================
-- §1. b = 10: γ₁ на ветви 3 mod 8 — БЕЗУСЛОВНО (без ord!)
-- ============================================================

/-- **3 mod 8: `2γ_{10,1} = (1+χ₅)h₁`** — БЕЗУСЛОВНО, из W и структуры (без `ord`). -/
private lemma two_gamma_ten_one_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    2 * (gamma p 10 1 : ℚ) = (1 + (chi p 5 : ℚ)) * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hW := half_ten_h1 p hp7
  have hWt := Eb10SevenMod8.W_telescope p hp2
  rw [hWt] at hW
  have h3 := GammaSets.gamma_ten_three_eq_one_3mod8 p hp8
  have h4 := GammaSets.gamma_ten_four_eq_3mod8 p hp8
  have h5 := gamma_ten_five_3mod8 p hp8 hp7
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = -(chi p 5 : ℚ) := by
    rw [BerndtPilot3.chi_ten_eq_mul_q p, hc2]
    ring
  have h := hW
  rw [h3, h4, h5, hc10] at h
  nlinarith [h]

/-- **3 mod 8: `γ_{10,1} = (1+χ₅)h₁/2` — БЕЗУСЛОВНО** (точка `EB10 1` без `ord`;
усиление `eb10_attack`, где Th.1/Th.2 требовали условия на `orderOf 10`). -/
theorem gamma_ten_one_3mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (gamma p 10 1 : ℚ) = (1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2 := by
  have h := two_gamma_ten_one_3mod8 p hp8 hp7
  linarith [h]

/-- **7 mod 8: `γ_{10,1} = h₁ − h₅/2`** (`eb10_7m8`, ре-экспорт). -/
theorem gamma_ten_one_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (gamma p 10 1 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 2 :=
  Eb10SevenMod8.gamma_ten_one_7mod8 p hp8 hp7

/-- γ₁ b = 10 одним утверждением: обе ветви, без ord-гипотез. -/
theorem gamma_ten_one_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    ((p % 8 = 3) → (gamma p 10 1 : ℚ) = (1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2) ∧
      ((p % 8 = 7) → (gamma p 10 1 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 2) :=
  ⟨fun h3 => gamma_ten_one_3mod8_uncond p h3 hp7,
    fun h7 => gamma_ten_one_7mod8_uncond p h7 hp7⟩

-- ============================================================
-- §2. b = 10: K51 ЗАКРЫТ — γ_{10,2} = γ_{5,1} = ((5−χ₅)h₁ − h₅)/4 (все ветви)
-- ============================================================

/-- **3 mod 8: `γ_{10,2} = ((5−χ₅)h₁ − h₅)/4`** — БЕЗУСЛОВНО (K51 закрыт). -/
theorem gamma_ten_two_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (gamma p 10 2 : ℚ) =
      ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have hg1 := two_gamma_ten_one_3mod8 p hp8 hp7
  have hg1' : (gamma p 10 1 : ℚ) =
      (1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2 := by
    linarith [hg1]
  have h4 := GammaSets.gamma_ten_four_eq_3mod8 p hp8
  have hd := Eb10SevenMod8.two_gamma_ten_two_sub_four p hp7
  have h5 := gamma_ten_five_3mod8 p hp8 hp7
  have hstep : 2 * (gamma p 10 2 : ℚ)
      = (gamma p 10 5 : ℚ) - (gamma p 10 1 : ℚ) - OctalClose.h2 p / 2 := by
    nlinarith [h4, hd]
  rw [h5, hg1'] at hstep
  have hfin : 4 * (gamma p 10 2 : ℚ)
      = (5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p := by
    nlinarith [hstep]
  linarith [hfin]

/-- **7 mod 8: `γ_{10,2} = ((5−χ₅)h₁ − h₅)/4`** — БЕЗУСЛОВНО (K51 закрыт). -/
theorem gamma_ten_two_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (gamma p 10 2 : ℚ) =
      ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hW := half_ten_h1 p hp7
  have hWt := Eb10SevenMod8.W_telescope p hp2
  rw [hWt] at hW
  have h3 := GammaSets.gamma_ten_three_eq_7mod8 p hp8
  have h4 := GammaSets.gamma_ten_four_eq_7mod8 p hp8
  have h5 := gamma_ten_five_7mod8 p hp8 hp7
  have hg1 := Eb10SevenMod8.gamma_ten_one_7mod8 p hp8 hp7
  have hc2 : (chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = (chi p 5 : ℚ) := by
    rw [BerndtPilot3.chi_ten_eq_mul_q p, hc2, one_mul]
  have h := hW
  rw [h3, h4, h5, hc10] at h
  have hstep : 4 * (gamma p 10 2 : ℚ)
      = (3 - (chi p 5 : ℚ)) * OctalClose.h1 p + 2 * (gamma p 10 1 : ℚ) := by
    nlinarith [h]
  rw [hg1] at hstep
  have hfin : 4 * (gamma p 10 2 : ℚ)
      = (5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p := by
    nlinarith [hstep]
  linarith [hfin]

/-- **🏆 K51 ЗАКРЫТ: `γ_{10,2} = ((5−χ₅)h₁ − h₅)/4` для всех `p ≡ 3 (mod 4)`, `p ≥ 7`**
(ни `EblockB1_b5`, ни `ord`-гипотез; обе ветви mod 8). -/
theorem gamma_ten_two_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 10 2 : ℚ) =
      ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  by_cases h3 : p % 8 = 3
  · exact gamma_ten_two_3mod8 p h3 hp7
  · exact gamma_ten_two_7mod8 p
      (OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3) hp7

/-- **База 5, k = 1 — БЕЗУСЛОВНО** (редукция (B4) + K51):
`γ_{5,1} = ((5−χ₅)h₁ − h₅)/4`. -/
theorem gamma_five_one_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 5 1 : ℚ) =
      ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have h := gamma_ten_two_uncond p hp7
  have hred : (gamma p 10 2 : ℚ) = (gamma p 5 1 : ℚ) := by
    exact_mod_cast BerndtPilot3.gamma_ten_two_reduce p
  rw [hred] at h
  exact h

/-- **База 5, k = 2 — БЕЗУСЛОВНО** (мост `B_{χψ₅} = −h₅`):
`γ_{5,2} = ((5−χ₅)h₁ + h₅)/4`. -/
theorem gamma_five_two_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 5 2 : ℚ) =
      ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 := by
  have hd := Eb10SevenMod8.two_gamma_ten_two_sub_four p hp7
  have hred4 : (gamma p 10 4 : ℚ) = (gamma p 5 2 : ℚ) := by
    exact_mod_cast BerndtPilot3.gamma_ten_four_reduce p
  have hred2 : (gamma p 10 2 : ℚ) = (gamma p 5 1 : ℚ) := by
    exact_mod_cast BerndtPilot3.gamma_ten_two_reduce p
  rw [hred4, hred2] at hd
  have hstep : (gamma p 5 1 : ℚ) - (gamma p 5 2 : ℚ) = -OctalClose.h2 p / 2 := by
    linarith [hd]
  have h1 := gamma_five_one_uncond p hp7
  linarith [hstep, h1]

-- ============================================================
-- §3. b = 10: ПОЛНЫЕ НАБОРЫ — БЕЗУСЛОВНО (все ветви)
-- ============================================================

/-- **ПОЛНЫЙ набор b = 10, ветвь 3 mod 8 — БЕЗУСЛОВНО** (форма в χ₅; γ₁ = γ₃;
γ₂/γ₄ — из K51-закрытия). -/
theorem gamma_set_b10_3mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    GammaSetB10 p ((1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2)
      (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4)
      ((1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2)
      (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4) := by
  have hg1 := gamma_ten_one_3mod8_uncond p hp8 hp7
  have hg2 := gamma_ten_two_3mod8 p hp8 hp7
  have hg3 := GammaSets.gamma_ten_three_eq_one_3mod8 p hp8
  have hg5 := gamma_ten_five_3mod8 p hp8 hp7
  have h4 := GammaSets.gamma_ten_four_eq_3mod8 p hp8
  have hg4 : (gamma p 10 4 : ℚ)
      = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 := by
    rw [h4, hg5, hg1, hg2]
    ring
  exact ⟨hg1, hg2, hg3.trans hg1, hg4⟩

/-- **ПОЛНЫЙ набор b = 10, ветвь 7 mod 8 — БЕЗУСЛОВНО** (γ₁ — `eb10_7m8`;
γ₂ — K51-закрытие; γ₃/γ₄ — структурно). -/
theorem gamma_set_b10_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) :
    GammaSetB10 p (OctalClose.h1 p - OctalClose.h2 p / 2)
      (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4)
      (OctalClose.h1 p + OctalClose.h2 p / 2)
      (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4) := by
  have hg1 := Eb10SevenMod8.gamma_ten_one_7mod8 p hp8 hp7
  have hg2 := gamma_ten_two_7mod8 p hp8 hp7
  have hg5 := gamma_ten_five_7mod8 p hp8 hp7
  have h4 := GammaSets.gamma_ten_four_eq_7mod8 p hp8
  have hg4 : (gamma p 10 4 : ℚ)
      = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 := by
    rw [h4, hg1, hg2, hg5]
    ring
  have h3 := GammaSets.gamma_ten_three_eq_7mod8 p hp8
  have hg3 : (gamma p 10 3 : ℚ) = OctalClose.h1 p + OctalClose.h2 p / 2 := by
    rw [h3, hg4, hg2, hg1]
    ring
  exact ⟨hg1, hg2, hg3, hg4⟩

/-- **🏆 №91, b = 10 — ЗАКРЫТО**: полный γ-набор на обеих ветвях, одним утверждением
(без точек и без `ord`-гипотез). -/
theorem gamma_set_b10_all (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    ((p % 8 = 3) →
        GammaSetB10 p ((1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2)
          (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4)
          ((1 + (chi p 5 : ℚ)) * OctalClose.h1 p / 2)
          (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4)) ∧
      ((p % 8 = 7) →
        GammaSetB10 p (OctalClose.h1 p - OctalClose.h2 p / 2)
          (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4)
          (OctalClose.h1 p + OctalClose.h2 p / 2)
          (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4)) :=
  ⟨fun h => gamma_set_b10_3mod8_uncond p hp7 h,
    fun h => gamma_set_b10_7mod8_uncond p hp7 h⟩

-- ============================================================
-- §4. b = 10: ЧЕТЫРЕ СТАТЕЙНЫЕ ВЕТВИ — БЕЗ ТОЧЕК (апгрейд `gamma_sets`)
-- ============================================================

/-- Ветвь Th.1 (3 mod 8), **без точек**: (0, 3h₁/2−h₅/4, 0, 3h₁/2+h₅/4). -/
theorem gamma_set_b10_th1_3mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GammaSetB10 p 0 (3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4) 0
      (3 * OctalClose.h1 p / 2 + OctalClose.h2 p / 4) := by
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th1_three p hp8 hord]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := gamma_set_b10_3mod8_uncond p hp7 hp8
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hc5]; ring
  · rw [h2, hc5]; ring
  · rw [h3, hc5]; ring
  · rw [h4, hc5]; ring

/-- Ветвь Th.2 (3 mod 8), **без точек**: (h₁, h₁−h₅/4, h₁, h₁+h₅/4). -/
theorem gamma_set_b10_th2_3mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    GammaSetB10 p (OctalClose.h1 p) (OctalClose.h1 p - OctalClose.h2 p / 4)
      (OctalClose.h1 p) (OctalClose.h1 p + OctalClose.h2 p / 4) := by
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th2_three p hp8 hord]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := gamma_set_b10_3mod8_uncond p hp7 hp8
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hc5]; ring
  · rw [h2, hc5]; ring
  · rw [h3, hc5]; ring
  · rw [h4, hc5]; ring

/-- Ветвь Th.1 (7 mod 8), **без точек**: (h₁−h₅/2, h₁−h₅/4, h₁+h₅/2, h₁+h₅/4). -/
theorem gamma_set_b10_th1_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GammaSetB10 p (OctalClose.h1 p - OctalClose.h2 p / 2)
      (OctalClose.h1 p - OctalClose.h2 p / 4)
      (OctalClose.h1 p + OctalClose.h2 p / 2)
      (OctalClose.h1 p + OctalClose.h2 p / 4) := by
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th1_seven p hp8 hord]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := gamma_set_b10_7mod8_uncond p hp7 hp8
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h1
  · rw [h2, hc5]; ring
  · exact h3
  · rw [h4, hc5]; ring

/-- Ветвь Th.2 (7 mod 8), **без точек**: (h₁−h₅/2, 3h₁/2−h₅/4, h₁+h₅/2, 3h₁/2+h₅/4). -/
theorem gamma_set_b10_th2_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    GammaSetB10 p (OctalClose.h1 p - OctalClose.h2 p / 2)
      (3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4)
      (OctalClose.h1 p + OctalClose.h2 p / 2)
      (3 * OctalClose.h1 p / 2 + OctalClose.h2 p / 4) := by
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th2_seven p hp8 hord]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := gamma_set_b10_7mod8_uncond p hp7 hp8
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h1
  · rw [h2, hc5]; ring
  · exact h3
  · rw [h4, hc5]; ring

-- ============================================================
-- §5. b = 8: ПОЛНЫЙ НАБОР — БЕЗУСЛОВНО, ОБЕ ВЕТВИ
-- ============================================================

/-- **Спайк-8 (единый скаляр), обе ветви — БЕЗУСЛОВНО** (`berndt_pilot12`). -/
theorem gamma_eight_one_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 8 1 : ℚ) = ((5 - (chi p 8 : ℚ)) * K2pTh3.h1 p - K2pTh3.h2 p) / 4 := by
  have h := BerndtPilot12.spike_unconditional p hp7
  simpa [BerndtPilot11.EBlockB8Spike] using h

/-- **ПОЛНЫЙ набор b = 8, ветвь 3 mod 8 (H8) — БЕЗУСЛОВНО**:
`γ₁ = (6h₁−h₂)/4`, `γ₃ = (6h₁+h₂)/4` (`h₂ = h(−2p)`; H8-ветвь закрыта
`berndt_pilot12.spike_unconditional` + `spike_three_form`). -/
theorem gamma_set_b8_3mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    GammaSetB8 p ((6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4)
      ((6 * OctalClose.h1 p + BerndtPilot2.h2 p) / 4) := by
  have hg1 : (gamma p 8 1 : ℚ) =
      (6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4 := by
    have h := BerndtPilot11.spike_three_form p hp8 (BerndtPilot12.spike_unconditional p hp7)
    simpa using h
  exact GammaSets.gamma_set_b8_3mod8_of_gamma_one p hp8 hp7 hg1

/-- **ПОЛНЫЙ набор b = 8, ветвь 7 mod 8 — БЕЗУСЛОВНО** (`eb8_crt` + `gamma_sets`,
ре-экспорт). -/
theorem gamma_set_b8_7mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) :
    GammaSetB8 p (K2pTh3.h1 p - K2pTh3.h2 p / 4) (K2pTh3.h1 p + K2pTh3.h2 p / 4) :=
  GammaSets.gamma_set_b8_7mod8_uncond p hp8 hp7

/-- **🏆 №91, b = 8 — ЗАКРЫТО**: полный набор на обеих ветвях, одним утверждением. -/
theorem gamma_set_b8_all (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    ((p % 8 = 3) →
        GammaSetB8 p ((6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4)
          ((6 * OctalClose.h1 p + BerndtPilot2.h2 p) / 4)) ∧
      ((p % 8 = 7) →
        GammaSetB8 p (K2pTh3.h1 p - K2pTh3.h2 p / 4)
          (K2pTh3.h1 p + K2pTh3.h2 p / 4)) :=
  ⟨fun h => gamma_set_b8_3mod8_uncond p hp7 h,
    fun h => gamma_set_b8_7mod8_uncond p hp7 h⟩

-- ============================================================
-- §6. ВИТРИНЫ (ядро Lean; точки-инстансы не нужны!)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 83) := ⟨by norm_num⟩
local instance : Fact (83 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА: b = 10, p = 67 (3 mod 8, Th.1) — БЕЗ точек: (0, −3, 0, 6). -/
theorem gamma_set_b10_sixtyseven_uncond : GammaSetB10 67 0 (-3) 0 6 := by
  have h := gamma_set_b10_th1_3mod8_uncond 67 (by norm_num) (by norm_num)
    OctalUltimate.orderOf_10_sixtyseven
  have h1v : OctalClose.h1 67 = 1 := BerndtPilot3.h1_val_sixtyseven
  have h2v : OctalClose.h2 67 = 18 := BerndtPilot3.h5_val_sixtyseven
  rw [h1v, h2v] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.1
  · rw [h.2.1]; norm_num
  · exact h.2.2.1
  · rw [h.2.2.2]; norm_num

/-- ВИТРИНА: b = 10, p = 19 (3 mod 8, Th.2) — БЕЗ точек: (1, −1, 1, 3). -/
theorem gamma_set_b10_nineteen_uncond : GammaSetB10 19 1 (-1) 1 3 := by
  have h := gamma_set_b10_th2_3mod8_uncond 19 (by norm_num) (by norm_num)
    (by simpa using OctalClose.orderOf_10_nineteen)
  have h1v : OctalClose.h1 19 = 1 := BerndtPilot3.h1_val_nineteen
  have h2v : OctalClose.h2 19 = 8 := BerndtPilot3.h5_val_nineteen
  rw [h1v, h2v] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.1
  · rw [h.2.1]; norm_num
  · exact h.2.2.1
  · rw [h.2.2.2]; norm_num

/-- ВИТРИНА: b = 10, p = 7 (7 mod 8, Th.2) — БЕЗ точек: (0, 1, 2, 2). -/
theorem gamma_set_b10_seven_uncond : GammaSetB10 7 0 1 2 2 := by
  have h := gamma_set_b10_th2_7mod8_uncond 7 (by norm_num) (by norm_num)
    (by simpa using OctalClose.orderOf_10_seven)
  have h1v : OctalClose.h1 7 = 1 := BerndtPilot3.h1_val_seven
  have h2v : OctalClose.h2 7 = 2 := BerndtPilot3.h5_val_seven
  rw [h1v, h2v] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; norm_num
  · rw [h.2.1]; norm_num
  · rw [h.2.2.1]; norm_num
  · rw [h.2.2.2]; norm_num

/-- ВИТРИНА: b = 8, p = 83 (3 mod 8, H8) — НОВОЕ безусловное закрытие: (2, 7). -/
theorem gamma_set_b8_eightythree_uncond : GammaSetB8 83 2 7 := by
  have h := gamma_set_b8_3mod8_uncond 83 (by norm_num) (by norm_num)
  have h1v : OctalClose.h1 83 = 3 := BerndtPilot12.h1_eightythree_cl
  have h2v : BerndtPilot2.h2 83 = 10 := BerndtPilot12.h2_eightythree
  rw [h1v, h2v] at h
  refine ⟨?_, ?_⟩
  · rw [h.1]; norm_num
  · rw [h.2]; norm_num

end Showcases

-- ============================================================
-- §7. АУДИТ ЯДРА
-- ============================================================

#print axioms N91Final.gamma_ten_one_3mod8_uncond
#print axioms N91Final.gamma_ten_two_uncond
#print axioms N91Final.gamma_five_one_uncond
#print axioms N91Final.gamma_five_two_uncond
#print axioms N91Final.gamma_set_b10_3mod8_uncond
#print axioms N91Final.gamma_set_b10_7mod8_uncond
#print axioms N91Final.gamma_set_b10_all
#print axioms N91Final.gamma_set_b8_3mod8_uncond
#print axioms N91Final.gamma_set_b8_7mod8_uncond
#print axioms N91Final.gamma_set_b10_sixtyseven_uncond

end N91Final
