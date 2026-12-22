import berndt_pilot12
import eb10_7m8
import gamma_sets
import berndt_pilot10

/-!
# berndt_pilot13.lean — BERNDT-LEAN-13: кирпич №13 — «EB-ЛИНИЯ ЗАКРЫТА»

Тринадцатый Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304) и SUZ'95 (Szmidt–Urbanowicz–Zagier, Acta Arith. **71** (1995), Eq. (6)).

## Итог кирпича

**Все шесть точек `EBAssembly` (EB5 1/2, EB8 1/3, EB10 1/3) — БЕЗУСЛОВНЫЕ теоремы**
для всех простых `p ≡ 3 (mod 4)`, `p ≥ 7`. Это закрывает LEANIFY №52 (кирпич 12), **№90**
и **№91** в полном объёме: полные γ-наборы b = 8 и b = 10 и оба входа Берндта
(`BerndtTh81_b10`, `BerndtTh71_b8`) безусловны.

## Что сделано (сверх кирпича 12 и ночных закрытий)

Ночью были закрыты: `EB8 1` (обе ветви, кирпич 12), `EB10 1` на 7 mod 8 (`eb10_7m8`)
и ветви 3 mod 8 `EB10 1` (`eb10_attack`, но **с ord-гипотезами** Th.1/Th.2).
Остатком были EB5 1/2 и EB10 3 (точка `K51` + алгебра).

1. **§1 — W-идентичность и БЕЗУСЛОВНОЕ γ₁ на 3 mod 8 (без ord-гипотез!).**
   Телескоп `W = Σ_{k<5}(9−2k)δ_k` вместе со структурными тождествами 3-mod-8
   (`γ₃ = γ₁`, `δ₄ = 2δ₀+δ₁`) сворачивается в `W = 2γ₁ + 3γ₅`. Вместе с безусловными
   `W = (10−χ₁₀)h₁` (`half_ten_dirichlet`) и `γ₅ = (2−χ₂)h₁` это даёт **замкнутое**
   `γ_{10,1} = (1−χ₁₀)h₁/2 = (1+χ₅)h₁/2` — **без** ветвлений Th.1/Th.2 и satz11-сумм.
   Это строго усиливает `eb10_attack` (там нужны были ord-гипотезы) и даёт новые
   инстансы (например p = 11, где ord₁₁(10) = 2 — ни одна из статейных ветвей).

2. **§2 — точка `EB10 1` (K1) безусловно на ОБЕИХ ветвях** (`EBlockB10K1_unconditional`):
   3 mod 8 — новый §1, 7 mod 8 — `eb10_7m8`. Отсюда `EB10 1` (форма кирпича 6).

3. **§3 — полные значения γ набора b = 10 безусловно:** γ₁ (§1/`eb10_7m8`),
   γ₂ = ((5−χ₅)h₁ − h₂)/4, γ₄ = ((5−χ₅)h₁ + h₂)/4 (из нового безусловного (B)
   `2(γ₂−γ₄) = −h₂` `eb10_7m8` + структура), γ₃ = (((3+χ₂+χ₅−χ₁₀)h₁ + (1+χ₂)h₂)/4),
   γ₅ = (2−χ₂)h₁. Все — **без ord-гипотез и без E-блока**.

4. **§4 — EB5 1, EB5 2, EB10 3 — БЕЗУСЛОВНЫЕ точки** (комплексные формы кирпича 6):
   γ_{5,1} = γ_{10,2}, γ_{5,2} = γ_{10,4} (редукции (B4) `berndt_pilot3`) + значения §3;
   упаковка `EblockB1_b5`, `EblockB1_b10` (кирпич 7) через сшивки кирпича 10.

5. **§5 — `EBAssembly_unconditional`** (все 6 точек) и главные входы:
   `main_goals_unconditional : BerndtTh81_b10 p ∧ BerndtTh71_b8 p`.

6. **§6 — δ:** полный δ-профиль b = 10 (все пять δ как функции h₁, h₂, χ) безусловен;
   def-цели Th.1/Th.2 (3 mod 8) закрыты через K51-редукцию `eb10_attack` (теперь K51 —
   теорема); def-цели Th.1/Th.2/Th.3 (7 mod 8) — из главных входов (`berndt_pilot8`).

7. **§7 — витрины:** полные наборы b = 10 для p = 43 (3 mod 8) и p = 71 (7 mod 8),
   новые безусловные инстансы точек (в т.ч. p = 11 — вне статейных ord-ветвей).

0 sorry / 0 axiom / 0 admit / 0 native_decide / 0 unsafe.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 60000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace BerndtPilot13

open GiriFreq

-- ============================================================
-- §1. γ_{10,1} НА 3 MOD 8 — БЕЗУСЛОВНО (БЕЗ ord-ГИПОТЕЗ)
-- ============================================================

/-- **W-телескоп 3 mod 8: `Σ_{k<5}(9−2k)δ_k = 2γ₁ + 3γ₅`.**
Чистая комбинация телескопа (`Eb10SevenMod8.W_telescope`) и структурных
тождеств 3-mod-8 (`γ₃ = γ₁`, `δ₄ = 2δ₀+δ₁` ⇔ `γ₄ = γ₅−γ₁−γ₂`). -/
theorem W_eq_two_gamma_one_add_three_gamma_five (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp2 : p ≠ 2) (hp8 : p % 8 = 3) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 2 * (gamma p 10 1 : ℚ) + 3 * (gamma p 10 5 : ℚ) := by
  have hW := Eb10SevenMod8.W_telescope p hp2
  rw [GammaSets.gamma_ten_three_eq_one_3mod8 p hp8,
    GammaSets.gamma_ten_four_eq_3mod8 p hp8] at hW
  linarith

/-- **γ_{10,1} = (1−χ₁₀)h₁/2 на 3 mod 8 — БЕЗУСЛОВНО и БЕЗ ord-гипотез.**
Из W-идентичности (§1), безусловной половины `half_ten_dirichlet`
(`W = (10−χ₁₀)h₁`) и P1 `γ₅ = (2−χ₂)h₁`: `2γ₁ = (10−χ₁₀)h₁ − 3(2−χ₂)h₁`, а на
3 mod 8 `χ₂ = −1`, т.е. `γ₁ = (1−χ₁₀)h₁/2 = (1+χ₅)h₁/2`.

Это **усиление** `eb10_attack`: там ветви Th.1/Th.2 требовали ord₁₀ = (p−1)/2 / p−1;
здесь — без условий (годится и для p, где ord₁₀ вне статейных ветвей, напр. p = 11). -/
theorem gamma_ten_one_3mod8_w (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    (gamma p 10 1 : ℚ) = (1 - (chi p 10 : ℚ)) * OctalClose.h1 p / 2 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hWtel := W_eq_two_gamma_one_add_three_gamma_five p hp2 hp8
  have hWval := OctalUltimate.half_ten_dirichlet p hp2 (Fact.out : p % 4 = 3)
  rw [← OctalClose.h1_eq_dirichlet p hp7] at hWval
  have hg5 := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
  rw [hWtel, hg5] at hWval
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  rw [hc2] at hWval
  ring_nf at hWval ⊢
  linarith

/-- γ_{10,1} на 3 mod 8 в RHS-форме точки `EB10 1` (K1) — без ord-гипотез. -/
theorem gamma_ten_one_3mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    (gamma p 10 1 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 := by
  have h1v := gamma_ten_one_3mod8_w p hp7 hp8
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
    BerndtPilot3.chi_ten_eq_mul_q p
  rw [hc10, hc2] at h1v ⊢
  ring_nf at h1v ⊢
  linarith

-- ============================================================
-- §2. ТОЧКА EB10 1 (K1) — БЕЗУСЛОВНО, ОБЕ ВЕТВИ
-- ============================================================

/-- **Точка `EB10 1` (K1) на 3 mod 8 — БЕЗУСЛОВНО** (новый W-маршрут §1,
без ord-гипотез, строго сильнее `eb10_attack`). -/
theorem EBlockB10K1_3mod8_uncond (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    DeltaAdv3.EBlockB10K1 p :=
  (DeltaAdv3.eblockB10_iff_gamma_one p hp7).mpr (gamma_ten_one_3mod8_uncond p hp7 hp8)

/-- ⭐ **ТОЧКА `EB10 1` (K1) — БЕЗУСЛОВНО, ОБЕ ВЕТВИ mod 8:** 3 mod 8 — §1 (W-маршрут),
7 mod 8 — `eb10_7m8`. Вместе с этим точка `EB10 1` (= №90) доказана для всех простых
`p ≡ 3 (mod 4)`, `p ≥ 7`; на 3 mod 8 — даже без ord-гипотез. -/
theorem EBlockB10K1_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    DeltaAdv3.EBlockB10K1 p := by
  by_cases h3 : p % 8 = 3
  · exact EBlockB10K1_3mod8_uncond p hp7 h3
  · exact Eb10SevenMod8.EBlockB10K1_7mod8 p
      (OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3) hp7

-- ============================================================
-- §3. ПОЛНЫЕ ЗНАЧЕНИЯ γ b = 10 — БЕЗУСЛОВНО
-- ============================================================

/-- γ_{10,1} в RHS-форме — безусловно (обе ветви). -/
theorem gamma_ten_one_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 10 1 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 := by
  by_cases h3 : p % 8 = 3
  · exact gamma_ten_one_3mod8_uncond p hp7 h3
  · have h7 : p % 8 = 7 :=
      OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3
    have h1v := Eb10SevenMod8.gamma_ten_one_7mod8 p h7 hp7
    have hc2 : (chi p 2 : ℚ) = 1 := by
      rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p h7]
      norm_num
    have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
      BerndtPilot3.chi_ten_eq_mul_q p
    rw [hc10, hc2] at ⊢
    ring_nf at h1v ⊢
    linarith

/-- **γ_{10,2} = ((5−χ₅)h₁ − h₂)/4 на 3 mod 8 — БЕЗУСЛОВНО**: из безусловного (B)
`2(γ₂−γ₄) = −h₂` и структурного `γ₄ = γ₅−γ₁−γ₂`. -/
theorem gamma_ten_two_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) :
    (gamma p 10 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have hB := Eb10SevenMod8.two_gamma_ten_two_sub_four p hp7
  have h4 := GammaSets.gamma_ten_four_eq_3mod8 p hp8
  have h5 := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
  have h1v := gamma_ten_one_3mod8_w p hp7 hp8
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
    BerndtPilot3.chi_ten_eq_mul_q p
  rw [hc2] at h5
  rw [hc10, hc2] at h1v
  ring_nf at hB h4 h5 h1v ⊢
  linarith

/-- **γ_{10,2} = ((5−χ₅)h₁ − h₂)/4 на 7 mod 8 — БЕЗУСЛОВНО**: из W-идентичности
(`2(γ₁+γ₂+γ₃+γ₄)+γ₅ = (10−χ₁₀)h₁`), (A) `γ₁−γ₃ = −h₂` и (B) `2(γ₂−γ₄) = −h₂`. -/
theorem gamma_ten_two_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) :
    (gamma p 10 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hW := Eb10SevenMod8.W_telescope p hp2
  have hWval := OctalUltimate.half_ten_dirichlet p hp2 (Fact.out : p % 4 = 3)
  rw [← OctalClose.h1_eq_dirichlet p hp7] at hWval
  have hA := Eb10SevenMod8.gamma_ten_one_sub_three_of_mod8_seven p hp8 hp7
  have hB := Eb10SevenMod8.two_gamma_ten_two_sub_four p hp7
  have h1v := Eb10SevenMod8.gamma_ten_one_7mod8 p hp8 hp7
  have hg5 := OctalGammaBridge.gamma_ten_five_eq_h1 p hp7
  have hc2 : (chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
    BerndtPilot3.chi_ten_eq_mul_q p
  rw [hc2] at hg5
  rw [hc10, hc2] at hWval
  rw [hW] at hWval
  ring_nf at hg5 hWval
  have hg3 : (gamma p 10 3 : ℚ) = (gamma p 10 1 : ℚ) + OctalClose.h2 p := by
    linarith
  have hg4 : (gamma p 10 4 : ℚ) = (gamma p 10 2 : ℚ) + OctalClose.h2 p / 2 := by
    linarith
  rw [hg3, hg4] at hWval
  ring_nf at hWval ⊢
  linarith

/-- **⭐ γ_{10,2} — БЕЗУСЛОВНО (обе ветви).** Это ровно значение `γ_{5,1}`
(редукция (B4) `γ_{10,2} = γ_{5,1}`), т.е. база закрытия EB5 1. -/
theorem gamma_ten_two_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 10 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  by_cases h3 : p % 8 = 3
  · exact gamma_ten_two_3mod8 p hp7 h3
  · exact gamma_ten_two_7mod8 p hp7
      (OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3)

/-- **γ_{10,3} в RHS-форме — БЕЗУСЛОВНО (обе ветви).** -/
theorem gamma_ten_three_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 10 3 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        + (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 := by
  by_cases h3 : p % 8 = 3
  · have hg3 : (gamma p 10 3 : ℚ) = (gamma p 10 1 : ℚ) :=
      GammaSets.gamma_ten_three_eq_one_3mod8 p h3
    have h1v := gamma_ten_one_3mod8_w p hp7 h3
    have hc2 : (chi p 2 : ℚ) = -1 := by
      rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p h3]
      norm_num
    have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
      BerndtPilot3.chi_ten_eq_mul_q p
    rw [hc10, hc2] at h1v ⊢
    rw [hg3]
    ring_nf at h1v ⊢
    linarith
  · have h7 : p % 8 = 7 :=
      OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3
    have hA := Eb10SevenMod8.gamma_ten_one_sub_three_of_mod8_seven p h7 hp7
    have h1v := Eb10SevenMod8.gamma_ten_one_7mod8 p h7 hp7
    have hc2 : (chi p 2 : ℚ) = 1 := by
      rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p h7]
      norm_num
    have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
      BerndtPilot3.chi_ten_eq_mul_q p
    rw [hc10, hc2] at ⊢
    ring_nf at h1v ⊢
    linarith

/-- **γ_{10,4} = ((5−χ₅)h₁ + h₂)/4 — БЕЗУСЛОВНО** из (B) и γ₂. -/
theorem gamma_ten_four_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 10 4 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 := by
  have hB := Eb10SevenMod8.two_gamma_ten_two_sub_four p hp7
  have h2v := gamma_ten_two_unconditional p hp7
  linarith

/-- γ_{10,5} = (2−χ₂)h₁ — P1 (безусловно, `Oct alGammaBridge`). -/
theorem gamma_ten_five_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 10 5 : ℚ) = (2 - (chi p 2 : ℚ)) * OctalClose.h1 p :=
  OctalGammaBridge.gamma_ten_five_eq_h1 p hp7

-- ============================================================
-- §4. γ_{5,1}, γ_{5,2} (редукции (B4)) И ТОЧКИ EB5 1/2, EB10 3
-- ============================================================

/-- **γ_{5,1} = ((5−χ₅)h₁ − h₂)/4 — БЕЗУСЛОВНО** (K51!): γ_{5,1} = γ_{10,2}. -/
theorem gamma_five_one_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 5 1 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have hred : (gamma p 10 2 : ℚ) = (gamma p 5 1 : ℚ) := by
    exact_mod_cast BerndtPilot3.gamma_ten_two_reduce p
  rw [← hred]
  exact gamma_ten_two_unconditional p hp7

/-- **γ_{5,2} = ((5−χ₅)h₁ + h₂)/4 — БЕЗУСЛОВНО** (K52!): γ_{5,2} = γ_{10,4}. -/
theorem gamma_five_two_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 5 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 := by
  have hred : (gamma p 10 4 : ℚ) = (gamma p 5 2 : ℚ) := by
    exact_mod_cast BerndtPilot3.gamma_ten_four_reduce p
  rw [← hred]
  exact gamma_ten_four_unconditional p hp7

/-- **ТОЧКА `EB5 1` — БЕЗУСЛОВНО** (k = 1; из значения γ_{5,1}). -/
theorem EB5_one_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB5 1 p := by
  have hp4 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp4
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp7
  have hg1 := gamma_five_one_unconditional p hp7
  have hBchi := BerndtPilot7.Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot6.BchiPsi5_zero_eq p hp4
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    BerndtPilot7.chiP_eq_chi_cast p 5
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * p : ℕ) : ZMod 5) = 1 := by
    rw [one_mul]
    exact BerndtPilot7.e5c_eq_one (BerndtPilot7.not_five_dvd_of_ne_five p hp5)
  have hpsi5 : OctalSpike.chiP 5 ((1 * p : ℕ) : ZMod 5) = ((chi p 5 : ℤ) : ℂ) := by
    rw [one_mul, BerndtPilot7.chiP_eq_chi_cast 5 p, ← BerndtPilot7.chi_five_swap p hp2]
  have hA2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := BerndtPilot7.chi_five_sq_C p hp5
  unfold BerndtPilot6.EB5
  rw [hB0, hB5, hBchi, hchi5, hpsi0, hpsi5]
  rw [show (gamma p 5 1 : ℂ) = ((gamma p 5 1 : ℚ) : ℂ) by push_cast; ring]
  rw [hg1]
  push_cast
  rcases BerndtPilot7.eq_one_or_neg_one_of_sq_one hA2 with hA | hA <;>
    · rw [hA]
      ring

/-- **ТОЧКА `EB5 2` — БЕЗУСЛОВНО** (k = 2; из значения γ_{5,2}). -/
theorem EB5_two_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB5 2 p := by
  have hp4 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp4
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp7
  have hg2 := gamma_five_two_unconditional p hp7
  have hBchi := BerndtPilot7.Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot6.BchiPsi5_zero_eq p hp4
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    BerndtPilot7.chiP_eq_chi_cast p 5
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * p : ℕ) : ZMod 5) = 1 := by
    refine BerndtPilot7.e5c_eq_one ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h2 | hp
    · norm_num at h2
    · exact BerndtPilot7.not_five_dvd_of_ne_five p hp5 hp
  have hpsi5 : OctalSpike.chiP 5 ((2 * p : ℕ) : ZMod 5) = -(((chi p 5 : ℤ) : ℂ)) := by
    have hcast : ((2 * p : ℕ) : ZMod 5)
        = ((2 : ℕ) : ZMod 5) * ((p : ℕ) : ZMod 5) := by push_cast; ring
    rw [hcast, map_mul, BerndtPilot5.chiP_five_two, BerndtPilot7.chiP_eq_chi_cast 5 p,
      ← BerndtPilot7.chi_five_swap p hp2]
    ring
  have hA2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := BerndtPilot7.chi_five_sq_C p hp5
  unfold BerndtPilot6.EB5
  rw [hB0, hB5, hBchi, hchi5, hpsi0, hpsi5]
  rw [show (gamma p 5 2 : ℂ) = ((gamma p 5 2 : ℚ) : ℂ) by push_cast; ring]
  rw [hg2]
  push_cast
  rcases BerndtPilot7.eq_one_or_neg_one_of_sq_one hA2 with hA | hA <;>
    · rw [hA]
      ring

/-- **ТОЧКА `EB10 3` — БЕЗУСЛОВНО** (k = 3; из значения γ_{10,3}). -/
theorem EB10_three_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB10 3 p := by
  have hp4 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp4
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp7
  have h3v := gamma_ten_three_unconditional p hp7
  have hBchi := BerndtPilot7.Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi10_zero_eq p hp4
  have hB510 := BerndtPilot5.BchiPsi10_five_eq p hp4
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = ((chi p 2 : ℤ) : ℂ) :=
    BerndtPilot7.chiP_eq_chi_cast p 2
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    BerndtPilot7.chiP_eq_chi_cast p 5
  have hchi10 : OctalSpike.chiP p ((10 : ℕ) : ZMod p) = ((chi p 10 : ℤ) : ℂ) :=
    BerndtPilot7.chiP_eq_chi_cast p 10
  have hchi10m : ((chi p 10 : ℤ) : ℂ) = ((chi p 2 : ℤ) : ℂ) * ((chi p 5 : ℤ) : ℂ) :=
    BerndtPilot7.chi_ten_eq_mul_C p
  have he10 : BerndtPilot5.e10c ((3 * p : ℕ) : ZMod 10) = 1 := by
    show (1 : MulChar (ZMod 10) ℂ) ((3 * p : ℕ) : ZMod 10) = 1
    refine BerndtPilot7.e10c_eq_one ?_ ?_
    · intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
      · norm_num at h3
      · exact BerndtPilot7.not_two_dvd_of_mod_four p hp4 hp
    · intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h3 | hp
      · norm_num at h3
      · exact BerndtPilot7.not_five_dvd_of_ne_five p hp5 hp
  have hpsi : BerndtPilot5.chi5lift10 ((3 * p : ℕ) : ZMod 10)
      = -(((chi p 5 : ℤ) : ℂ)) := by
    have hu : IsUnit (((3 * p : ℕ)) : ZMod 10) := by
      rw [BerndtPilot5.isUnit_zmod_ten_iff]
      constructor
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
        · norm_num at h3
        · exact BerndtPilot7.not_two_dvd_of_mod_four p hp4 hp
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h3 | hp
        · norm_num at h3
        · exact BerndtPilot7.not_five_dvd_of_ne_five p hp5 hp
    rw [BerndtPilot5.chi5lift10_apply hu]
    have hcast : ((3 * p : ℕ) : ZMod 5)
        = ((3 : ℕ) : ZMod 5) * ((p : ℕ) : ZMod 5) := by push_cast; ring
    rw [hcast, map_mul, BerndtPilot7.chiP_five_three, BerndtPilot7.chiP_eq_chi_cast 5 p,
      ← BerndtPilot7.chi_five_swap p hp2]
    ring
  have hA2 : (((chi p 2 : ℤ) : ℂ)) ^ 2 = 1 := BerndtPilot7.chi_two_sq_C p hp2
  have hB2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := BerndtPilot7.chi_five_sq_C p hp5
  unfold BerndtPilot6.EB10
  rw [hchi10, hB0, hB510, hB5, hBchi, hchi2, hchi5, BerndtPilot5.chiP_five_two, he10,
    hpsi]
  rw [show (gamma p 10 3 : ℂ) = ((gamma p 10 3 : ℚ) : ℂ) by push_cast; ring]
  rw [h3v]
  push_cast
  rcases BerndtPilot7.eq_one_or_neg_one_of_sq_one hA2 with hA | hA <;>
    rcases BerndtPilot7.eq_one_or_neg_one_of_sq_one hB2 with hB | hB <;>
    · rw [hchi10m, hA, hB]
      ring

-- ============================================================
-- §5. УПАКОВКА: EblockB1_* И EB-ЛИНИЯ (EBAssembly) — БЕЗУСЛОВНО
-- ============================================================

/-- Полный b = 5-блок `EblockB1_b5` — безусловно (EB5 1 ∧ EB5 2). -/
theorem EblockB1_b5_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot7.EblockB1_b5 p :=
  BerndtPilot10.EblockB1_b5_of_EB5 p (EB5_one_unconditional p hp7)
    (EB5_two_unconditional p hp7)

/-- Второй конъюнкт `EblockB1_b10` (k = 3) — из `EB10 3` (обратная сшивка кирпича 10). -/
theorem eblockB1_b10_three_conjunct (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 10 3 : ℂ) =
      - VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 10 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 10) ℂ) ((3 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_zero p
              + BerndtPilot5.chi5lift10 ((3 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_five p) := by
  have h := EB10_three_unconditional p hp7
  unfold BerndtPilot6.EB10 at h
  rw [BerndtPilot7.chiP_eq_chi_cast p 10] at h
  simpa only [BerndtPilot5.e10c] using h

/-- Полный b = 10-блок `EblockB1_b10` — безусловно (K1 из §2 + k = 3 конъюнкт). -/
theorem EblockB1_b10_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot7.EblockB1_b10 p :=
  ⟨EBlockB10K1_unconditional p hp7, eblockB1_b10_three_conjunct p hp7⟩

/-- Полный b = 8-блок `EblockB1_b8` — безусловно (кирпич 12). -/
theorem EblockB1_b8_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot7.EblockB1_b8 p :=
  BerndtPilot12.eblockB1_b8_unconditional p hp7

/-- ⭐⭐⭐ **EB-ЛИНИЯ ЗАКРЫТА: `EBAssembly` — БЕЗУСЛОВНО** для всех простых
`p ≡ 3 (mod 4)`, `p ≥ 7` (все шесть точек: EB5 1/2, EB8 1/3, EB10 1/3). -/
theorem EBAssembly_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EBAssembly p :=
  (BerndtPilot10.EBAssembly_iff_EblockB1 p).mpr
    ⟨EblockB1_b5_unconditional p hp7, EblockB1_b8_unconditional p hp7,
      EblockB1_b10_unconditional p hp7⟩

/-- Точка `EB5 1` — из безусловной сшивки (пере-экспорт для отчётности). -/
theorem eb5one_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB5 1 p :=
  BerndtPilot10.EB5_one_of_EblockB1_b5 p (EblockB1_b5_unconditional p hp7)

/-- Точка `EB5 2` — из безусловной сшивки. -/
theorem eb5two_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB5 2 p :=
  BerndtPilot10.EB5_two_of_EblockB1_b5 p (EblockB1_b5_unconditional p hp7)

/-- Точка `EB8 1` — безусловно (кирпич 12). -/
theorem eb8one_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB8 1 p :=
  BerndtPilot12.eb8one_unconditional p hp7

/-- Точка `EB8 3` — безусловно (кирпич 12). -/
theorem eb8three_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB8 3 p :=
  BerndtPilot12.eb8three_unconditional p hp7

/-- Точка `EB10 1` — безусловно. -/
theorem eb10one_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB10 1 p :=
  BerndtPilot10.EB10_one_of_EblockB1_b10 p (EblockB1_b10_unconditional p hp7)

/-- Точка `EB10 3` — безусловно. -/
theorem eb10three_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) : BerndtPilot6.EB10 3 p :=
  EB10_three_unconditional p hp7

/-- ⭐ **ГЛАВНЫЕ ВХОДЫ БЕРНДТА — БЕЗУСЛОВНО:** Th 8.1 (b = 10) и Th 7.1 (b = 8)
для всех простых `p ≡ 3 (mod 4)`, `p ≥ 7`. -/
theorem main_goals_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    BerndtPilot3.BerndtTh81_b10 p ∧ BerndtPilot2.BerndtTh71_b8 p :=
  BerndtPilot10.main_goals_of_EBAssembly p hp7 (EBAssembly_unconditional p hp7)

-- ============================================================
-- §6. №91: ПОЛНЫЕ γ-НАБОРЫ И δ-ПРОФИЛЬ b = 10 — БЕЗУСЛОВНО
-- ============================================================

/-- ⭐ **№91: полный γ-набор b = 10 — БЕЗУСЛОВНО** (все четыре координаты). -/
theorem gamma_set_b10_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GammaSets.GammaSetB10 p
      (((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
          - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4)
      (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4)
      (((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
          + (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4)
      (((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4) :=
  ⟨gamma_ten_one_unconditional p hp7, gamma_ten_two_unconditional p hp7,
    gamma_ten_three_unconditional p hp7, gamma_ten_four_unconditional p hp7⟩

private lemma delta_ten_gamma_diff (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (k : ℕ) (hk : k + 1 ≤ 10) :
    (delta p 10 k : ℚ) = (gamma p 10 (k + 1) : ℚ) - (gamma p 10 k : ℚ) := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hZ : delta p 10 k = gamma p 10 (k + 1) - gamma p 10 k := by
    simpa using GiriFreq.delta_eq_gamma_diff p 10 k (by norm_num)
      (GiriOctal.prime_not_dvd_ten p hp2 (Fact.out : p % 4 = 3)) hk
  exact_mod_cast hZ

/-- ⭐ **Полный δ-профиль b = 10 — БЕЗУСЛОВНО**: все пять δ выражаются через
h₁, h₂ и χ (без ord-гипотез и без E-блока). -/
theorem delta_ten_profile_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (delta p 10 0 : ℚ)
        = ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
            - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4
      ∧ (delta p 10 1 : ℚ)
        = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4
          - ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
              - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4
      ∧ (delta p 10 2 : ℚ)
        = ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
            + (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4
          - ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4
      ∧ (delta p 10 3 : ℚ)
        = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4
          - ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
              + (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4
      ∧ (delta p 10 4 : ℚ)
        = (2 - (chi p 2 : ℚ)) * OctalClose.h1 p
          - ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 := by
  have d0 := delta_ten_gamma_diff p 0 (by norm_num)
  have d1 := delta_ten_gamma_diff p 1 (by norm_num)
  have d2 := delta_ten_gamma_diff p 2 (by norm_num)
  have d3 := delta_ten_gamma_diff p 3 (by norm_num)
  have d4 := delta_ten_gamma_diff p 4 (by norm_num)
  rw [d0, GiriFreq.gamma_zero p 10, d1, d2, d3, d4,
    gamma_ten_one_unconditional p hp7, gamma_ten_two_unconditional p hp7,
    gamma_ten_three_unconditional p hp7, gamma_ten_four_unconditional p hp7,
    gamma_ten_five_unconditional p hp7]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- def-цель Th.1 (3 mod 8) — БЕЗУСЛОВНО (K51 теперь теорема; ord-гипотеза остаётся
частью самой def-цели). -/
theorem th1_delta_goal_3mod8_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GiriOctal.th1_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) :=
  Eb10Attack.th1_delta_goal_3mod8_of_K51 p hp7 (EblockB1_b5_unconditional p hp7) hp8 hord

/-- def-цель Th.2 (3 mod 8) — БЕЗУСЛОВНО. -/
theorem th2_delta_goal_3mod8_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    GiriOctal.th2_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) :=
  Eb10Attack.th2_delta_goal_3mod8_of_K51 p hp7 (EblockB1_b5_unconditional p hp7) hp8 hord

/-- def-цель Th.1 (7 mod 8) — БЕЗУСЛОВНО (из главного входа Th 8.1, кирпич 8). -/
theorem th1_delta_goal_7mod8_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GiriOctal.th1_delta_goal_7mod8 p (BerndtPilot3.h1 p) (BerndtPilot3.h5 p) :=
  BerndtPilot8.th1_delta_goal_7mod8_of_BerndtTh81_b10 p (main_goals_unconditional p hp7).1

/-- def-цель Th.2 (7 mod 8) — БЕЗУСЛОВНО. -/
theorem th2_delta_goal_7mod8_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GiriOctal.th2_delta_goal_7mod8 p (BerndtPilot3.h1 p) (BerndtPilot3.h5 p) :=
  BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10 p (main_goals_unconditional p hp7).1

/-- def-цель Th.3 (b = 8) — БЕЗУСЛОВНО (из главного входа Th 7.1, кирпич 2). -/
theorem th3_delta_goal_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GiriOctal.th3_delta_goal p (BerndtPilot2.h1 p) (BerndtPilot2.h2 p) :=
  BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 p (main_goals_unconditional p hp7).2

-- ============================================================
-- §7. ВИТРИНЫ
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance : Fact (43 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 43 (3 mod 8): полный набор b = 10 = (0, −2, 0, 5) — безусловно. -/
theorem gamma_set_b10_fortythree :
    (gamma 43 10 1 : ℚ) = 0 ∧ (gamma 43 10 2 : ℚ) = -2 ∧
      (gamma 43 10 3 : ℚ) = 0 ∧ (gamma 43 10 4 : ℚ) = 5 := by
  obtain ⟨g1, g2, g3, g4⟩ := gamma_set_b10_unconditional 43 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g1]
    simp only [BerndtPilot10.chi_fortythree_two_q, BerndtPilot10.chi_fortythree_five_q,
      BerndtPilot10.chi_fortythree_ten_q, BerndtPilot10.h1_val_fortythree_cl,
      BerndtPilot10.h5_val_fortythree_cl]
    norm_num
  · rw [g2]
    simp only [BerndtPilot10.chi_fortythree_two_q, BerndtPilot10.chi_fortythree_five_q,
      BerndtPilot10.chi_fortythree_ten_q, BerndtPilot10.h1_val_fortythree_cl,
      BerndtPilot10.h5_val_fortythree_cl]
    norm_num
  · rw [g3]
    simp only [BerndtPilot10.chi_fortythree_two_q, BerndtPilot10.chi_fortythree_five_q,
      BerndtPilot10.chi_fortythree_ten_q, BerndtPilot10.h1_val_fortythree_cl,
      BerndtPilot10.h5_val_fortythree_cl]
    norm_num
  · rw [g4]
    simp only [BerndtPilot10.chi_fortythree_two_q, BerndtPilot10.chi_fortythree_five_q,
      BerndtPilot10.chi_fortythree_ten_q, BerndtPilot10.h1_val_fortythree_cl,
      BerndtPilot10.h5_val_fortythree_cl]
    norm_num

/-- ВИТРИНА p = 71 (7 mod 8): полный набор b = 10 = (5, 6, 9, 8) — безусловно. -/
theorem gamma_set_b10_seventyone :
    (gamma 71 10 1 : ℚ) = 5 ∧ (gamma 71 10 2 : ℚ) = 6 ∧
      (gamma 71 10 3 : ℚ) = 9 ∧ (gamma 71 10 4 : ℚ) = 8 := by
  obtain ⟨g1, g2, g3, g4⟩ := gamma_set_b10_unconditional 71 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g1]
    simp only [BerndtPilot10.chi_seventyone_two_q, BerndtPilot10.chi_seventyone_five_q,
      BerndtPilot10.chi_seventyone_ten_q, BerndtPilot10.h1_val_seventyone_cl,
      BerndtPilot10.h5_val_seventyone_cl]
    norm_num
  · rw [g2]
    simp only [BerndtPilot10.chi_seventyone_two_q, BerndtPilot10.chi_seventyone_five_q,
      BerndtPilot10.chi_seventyone_ten_q, BerndtPilot10.h1_val_seventyone_cl,
      BerndtPilot10.h5_val_seventyone_cl]
    norm_num
  · rw [g3]
    simp only [BerndtPilot10.chi_seventyone_two_q, BerndtPilot10.chi_seventyone_five_q,
      BerndtPilot10.chi_seventyone_ten_q, BerndtPilot10.h1_val_seventyone_cl,
      BerndtPilot10.h5_val_seventyone_cl]
    norm_num
  · rw [g4]
    simp only [BerndtPilot10.chi_seventyone_two_q, BerndtPilot10.chi_seventyone_five_q,
      BerndtPilot10.chi_seventyone_ten_q, BerndtPilot10.h1_val_seventyone_cl,
      BerndtPilot10.h5_val_seventyone_cl]
    norm_num

/-- ВИТРИНА: EB-линия на p = 43 — безусловно (все шесть точек). -/
theorem EBAssembly_fortythree : BerndtPilot6.EBAssembly 43 :=
  EBAssembly_unconditional 43 (by norm_num)

/-- ВИТРИНА: главные входы на p = 71 — безусловно (Th 8.1 и Th 7.1). -/
theorem main_goals_seventyone :
    BerndtPilot3.BerndtTh81_b10 71 ∧ BerndtPilot2.BerndtTh71_b8 71 :=
  main_goals_unconditional 71 (by norm_num)

/-- ВИТРИНА p = 11 (3 mod 8; ord₁₁(10) = 2 — НИ статейная ветвь Th.1, НИ Th.2):
точка `EB10 1` безусловна новым W-маршрутом (eb10_attack здесь не применим). -/
theorem EBlockB10K1_eleven_uncond : DeltaAdv3.EBlockB10K1 11 :=
  EBlockB10K1_3mod8_uncond 11 (by norm_num) (by norm_num)

/-- ВИТРИНА p = 11: `EBAssembly` (все шесть точек) — безусловно. -/
theorem EBAssembly_eleven : BerndtPilot6.EBAssembly 11 :=
  EBAssembly_unconditional 11 (by norm_num)

end Showcases

-- ============================================================
-- §8. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms BerndtPilot13.W_eq_two_gamma_one_add_three_gamma_five
#print axioms BerndtPilot13.gamma_ten_one_3mod8_w
#print axioms BerndtPilot13.gamma_ten_one_3mod8_uncond
#print axioms BerndtPilot13.EBlockB10K1_3mod8_uncond
#print axioms BerndtPilot13.EBlockB10K1_unconditional
#print axioms BerndtPilot13.gamma_ten_one_unconditional
#print axioms BerndtPilot13.gamma_ten_two_unconditional
#print axioms BerndtPilot13.gamma_ten_three_unconditional
#print axioms BerndtPilot13.gamma_ten_four_unconditional
#print axioms BerndtPilot13.gamma_five_one_unconditional
#print axioms BerndtPilot13.gamma_five_two_unconditional
#print axioms BerndtPilot13.EB5_one_unconditional
#print axioms BerndtPilot13.EB5_two_unconditional
#print axioms BerndtPilot13.EB10_three_unconditional
#print axioms BerndtPilot13.EblockB1_b5_unconditional
#print axioms BerndtPilot13.EblockB1_b10_unconditional
#print axioms BerndtPilot13.EBAssembly_unconditional
#print axioms BerndtPilot13.main_goals_unconditional
#print axioms BerndtPilot13.gamma_set_b10_unconditional
#print axioms BerndtPilot13.delta_ten_profile_unconditional
#print axioms BerndtPilot13.th1_delta_goal_3mod8_unconditional
#print axioms BerndtPilot13.th1_delta_goal_7mod8_unconditional
#print axioms BerndtPilot13.EBAssembly_fortythree
#print axioms BerndtPilot13.EBlockB10K1_eleven_uncond

end BerndtPilot13
