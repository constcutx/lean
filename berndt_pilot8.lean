import berndt_pilot7

/-!
# berndt_pilot8.lean — BERNDT-LEAN-8: кирпич №8 — ИНТЕГРАЦИЯ

**Восьмой Lean-кирпич формализации интервальных сумм Лежандра по Берндту**
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304; интервалы k/8 — гл. 7, h/10 — гл. 8). Продолжение
`berndt_pilot7.lean` (сборка E-блока) и `berndt_pilot2/3.lean` (δ-формулы из входа).

## Что делает этот файл

Кирпич №7 доказал `BerndtTh71_b8`/`BerndtTh81_b10` из E-блока (B1) и построил
числовые E-блок-инстансы `EblockB1_b5/b8/b10` для p = 7, 67 (ядро Lean, без sorry).
Кирпич №8 — **интеграция** двух линий формализации:

1. **УНИВЕРСАЛЬНЫЕ МОСТЫ** (§1): из входа Берндта `BerndtTh81_b10` (Th 8.1)
   выводятся ВСЕ четыре def-цели Гирстмайра `GiriOctal.th1/th2_delta_goal_*` —
   то есть интерфейс `giri_octal`-целей замкнут на Берндт-вход, а не является
   независимой гипотезой. Для b = 8 аналог `BerndtTh71_b8 ⇒ th3_delta_goal` уже
   доказан в `berndt_pilot2` (`th3_delta_goal_of_b8`).
2. **БЕЗУСЛОВНЫЕ ВИТРИНЫ через EblockB1-инстансы** (§2–§4): E-блок-инстансы кирпича 7
   (p = 7 — ветвь 7 mod 8, p = 67 — ветвь 3 mod 8) прогоняются через полный конвейер
   до конкретных витрин линии Гирстмайра:
   * GiriOctal: `th2_delta_goal_7mod8 7 1 2` (p = 7), `th1_delta_goal_3mod8 67 1 18`
     (p = 67), `th3_delta_goal 7 1 4` (p = 7);
   * OctalClose/OctalUltimate-формы: `Σ(9−2k)δ_{10,k} = 11·h(−7)` (p = 7),
     `Σ(9−2k)δ_{10,k} = 9·h(−67)` (p = 67), следствия Th.3 для p = 7
     (`4(n₁−n₆) = h(−14) = 4`, `n₀+n₁−n₆−n₇ = h(−7) = 1`);
   * δ-векторы: b = 10 (0,1,1,0,−1) при p = 7 и (0,−3,3,6,−3) при p = 67;
     b = 8 Th.3-вектор (0,1,1,−1) при p = 7; b = 8 H8-вектор при p = 67.

## Честный статус

* E-блок (B1) для ОБЩЕГО p не доказан (research-grade: character analogues of
  Poisson summation + Washington/Hasse) — поэтому витрины §2–§4 безусловны
  ТОЛЬКО для p = 7, 67 (там E-блок-инстансы доказаны ядром Lean); для общего p
  цепочка условна ровно на `EblockB1_b8`/`EblockB1_b10`.
* 0 sorry / axiom / admit / native_decide / unsafe.

Сборка (cwd = ath/lean):
  python3 m2_compile.py berndt_pilot8.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace BerndtPilot8

open GiriFreq

-- ============================================================
-- §1. УНИВЕРСАЛЬНЫЕ МОСТЫ: ВХОД БЕРНДТА Th 8.1 ⇒ def-ЦЕЛИ GiriOctal
-- ============================================================

/-- **Th.1 (ветвь 3 mod 8) из входа Берндта Th 8.1.** def-цель Гирстмайра
`GiriOctal.th1_delta_goal_3mod8` следует из `BerndtTh81_b10` (с h₂ = h(−5p)):
δ-формулы Lemma 2 (`delta_ten_th1_three`) и есть эта def-цель. -/
theorem th1_delta_goal_3mod8_of_BerndtTh81_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot3.BerndtTh81_b10 p) :
    GiriOctal.th1_delta_goal_3mod8 p (BerndtPilot3.h1 p) (BerndtPilot3.h5 p) := by
  unfold GiriOctal.th1_delta_goal_3mod8
  intro hp8 hord
  obtain ⟨d0, d1, d2, d3, d4⟩ := BerndtPilot3.delta_ten_th1_three p h hp8 hord
  refine ⟨d0, ?_, ?_, ?_, ?_⟩
  · rw [d1]; ring
  · rw [d2]; ring
  · rw [d3]; ring
  · rw [d4]; ring

/-- **Th.1 (ветвь 7 mod 8) из входа Берндта Th 8.1.** -/
theorem th1_delta_goal_7mod8_of_BerndtTh81_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot3.BerndtTh81_b10 p) :
    GiriOctal.th1_delta_goal_7mod8 p (BerndtPilot3.h1 p) (BerndtPilot3.h5 p) := by
  unfold GiriOctal.th1_delta_goal_7mod8
  intro hp8 hord
  have hd := BerndtPilot3.delta_ten_th1_seven p h hp8 hord
  exact hd

/-- **Th.2 (ветвь 3 mod 8) из входа Берндта Th 8.1.** -/
theorem th2_delta_goal_3mod8_of_BerndtTh81_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot3.BerndtTh81_b10 p) :
    GiriOctal.th2_delta_goal_3mod8 p (BerndtPilot3.h1 p) (BerndtPilot3.h5 p) := by
  unfold GiriOctal.th2_delta_goal_3mod8
  intro hp8 hord
  have hd := BerndtPilot3.delta_ten_th2_three p h hp8 hord
  exact hd

/-- **Th.2 (ветвь 7 mod 8) из входа Берндта Th 8.1.** -/
theorem th2_delta_goal_7mod8_of_BerndtTh81_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot3.BerndtTh81_b10 p) :
    GiriOctal.th2_delta_goal_7mod8 p (BerndtPilot3.h1 p) (BerndtPilot3.h5 p) := by
  unfold GiriOctal.th2_delta_goal_7mod8
  intro hp8 hord
  obtain ⟨d0, d1, d2, d3, d4⟩ := BerndtPilot3.delta_ten_th2_seven p h hp8 hord
  refine ⟨d0, d1, d2, d3, ?_⟩
  rw [d4]; ring

/-- **Th.3 (b = 8, ветвь 7 mod 8) из входа Берндта Th 7.1** — пере-экспорт моста
кирпича 2 (`BerndtPilot2.th3_delta_goal_of_b8`); включён, чтобы §1 был полным
списком мостов «вход Берндта ⇒ def-цель GiriOctal» (b = 8 + b = 10). -/
theorem th3_delta_goal_of_BerndtTh71_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot2.BerndtTh71_b8 p) :
    GiriOctal.th3_delta_goal p (BerndtPilot2.h1 p) (BerndtPilot2.h2 p) :=
  BerndtPilot2.th3_delta_goal_of_b8 p h

-- ============================================================
-- §2. EblockB1-ИНСТАНСЫ КИРПИЧА 7: ВИТРИНЫ GiriOctal (p = 7, 67)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

-- ------ пере-экспорт входов кирпича 7 (E-блок ⇒ Th 7.1/8.1) -----------------

/-- Вход `BerndtTh81_b10 7` из E-блок-инстанса (кирпич 7), p = 7. -/
theorem berndt_b10_seven_via_Eblock : BerndtPilot3.BerndtTh81_b10 7 :=
  BerndtPilot7.BerndtTh81_b10_via_Eblock_seven

/-- Вход `BerndtTh81_b10 67` из E-блок-инстанса (кирпич 7), p = 67. -/
theorem berndt_b10_sixtyseven_via_Eblock : BerndtPilot3.BerndtTh81_b10 67 :=
  BerndtPilot7.BerndtTh81_b10_via_Eblock_sixtyseven

/-- Вход `BerndtTh71_b8 7` из E-блок-инстанса (кирпич 7), p = 7 (ветвь Th.3). -/
theorem berndt_b8_seven_via_Eblock : BerndtPilot2.BerndtTh71_b8 7 :=
  BerndtPilot7.BerndtTh71_b8_via_Eblock_seven

/-- Вход `BerndtTh71_b8 67` из E-блок-инстанса (кирпич 7), p = 67 (H8-ветвь). -/
theorem berndt_b8_sixtyseven_via_Eblock : BerndtPilot2.BerndtTh71_b8 67 :=
  BerndtPilot7.BerndtTh71_b8_via_Eblock_sixtyseven

-- ------ GiriOctal: def-цели через EblockB1-инстансы --------------------------

/-- ВИТРИНА GiriOctal (p = 7, ветвь Th.2, 7 mod 8): `th2_delta_goal_7mod8 7 1 2`
(δ₁₀ = (0,1,1,0,−1), h₁ = 1, h₂ = 2) — из E-блок-инстанса `EblockB1_b10 7`
кирпича 7, без `decide` по δ. Независимый маршрут к `OctalClose.th2_delta_goal_seven`. -/
theorem th2_delta_goal_7mod8_seven_via_Eblock :
    GiriOctal.th2_delta_goal_7mod8 7 1 2 := by
  have h := th2_delta_goal_7mod8_of_BerndtTh81_b10 7 berndt_b10_seven_via_Eblock
  rw [← BerndtPilot3.h1_val_seven, ← BerndtPilot3.h5_val_seven]
  exact h

/-- ВИТРИНА GiriOctal (p = 67, ветвь Th.1, 3 mod 8): `th1_delta_goal_3mod8 67 1 18`
(δ₁₀ = (0,−3,3,6,−3), h₁ = 1, h₂ = h(−335) = 18) — из E-блок-инстанса
`EblockB1_b10 67`; НОВАЯ def-цель-витрина (в форме `GiriOctal` ранее не встречалась). -/
theorem th1_delta_goal_3mod8_sixtyseven_via_Eblock :
    GiriOctal.th1_delta_goal_3mod8 67 1 18 := by
  have h := th1_delta_goal_3mod8_of_BerndtTh81_b10 67 berndt_b10_sixtyseven_via_Eblock
  simpa only [BerndtPilot3.h1_val_sixtyseven, BerndtPilot3.h5_val_sixtyseven] using h

/-- ВИТРИНА GiriOctal (p = 7, Th.3): `th3_delta_goal 7 1 4` (δ₈ = (0,1,1,−1),
h₂ = h(−14) = 4) — из E-блок-инстанса `EblockB1_b8 7`. Замечание: гипотеза
`orderOf (8 : ZMod 7) = 3` внутри def-цели ЛОЖНА (ord_7(8) = 1), но def-цель —
импликация, и её содержательная часть (равенства δ) доказана; потому витрина
честно помечается как «профиль, не ветвь». -/
theorem th3_delta_goal_seven_via_Eblock :
    GiriOctal.th3_delta_goal 7 1 4 := by
  have h := th3_delta_goal_of_BerndtTh71_b8 7 berndt_b8_seven_via_Eblock
  rw [← BerndtPilot2.h1_val_seven, ← BerndtPilot2.h2_val_seven]
  exact h

-- ------ δ-векторы витрин ------------------------------------------------------

/-- ВИТРИНА: δ-вектор b = 10 при p = 7 из E-блока — (0, 1, 1, 0, −1). -/
theorem delta_ten_th2_seven_via_Eblock :
    (delta 7 10 0 : ℚ) = 0 ∧ (delta 7 10 1 : ℚ) = 1 ∧
      (delta 7 10 2 : ℚ) = 1 ∧ (delta 7 10 3 : ℚ) = 0 ∧
      (delta 7 10 4 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ :=
    BerndtPilot3.delta_ten_th2_seven 7 berndt_b10_seven_via_Eblock (by norm_num)
      OctalClose.orderOf_10_seven
  simp only [BerndtPilot3.h1_val_seven, BerndtPilot3.h5_val_seven] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2,
    by exact_mod_cast d3, by exact_mod_cast d4⟩
/-- ВИТРИНА: δ-вектор b = 10 при p = 67 из E-блока — (0, −3, 3, 6, −3). -/
theorem delta_ten_th1_three_sixtyseven_via_Eblock :
    (delta 67 10 0 : ℚ) = 0 ∧ (delta 67 10 1 : ℚ) = -3 ∧
      (delta 67 10 2 : ℚ) = 3 ∧ (delta 67 10 3 : ℚ) = 6 ∧
      (delta 67 10 4 : ℚ) = -3 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ :=
    BerndtPilot3.delta_ten_th1_three 67 berndt_b10_sixtyseven_via_Eblock (by norm_num)
      OctalUltimate.orderOf_10_sixtyseven
  simp only [BerndtPilot3.h1_val_sixtyseven, BerndtPilot3.h5_val_sixtyseven] at d0 d1 d2 d3 d4
  norm_num at d0 d1 d2 d3 d4
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2,
    by exact_mod_cast d3, by exact_mod_cast d4⟩

/-- ВИТРИНА: Th.3-вектор b = 8 при p = 7 из E-блока — (0, 1, 1, −1). -/
theorem delta_eight_th3_seven_via_Eblock :
    (delta 7 8 0 : ℚ) = 0 ∧ (delta 7 8 1 : ℚ) = 1 ∧
      (delta 7 8 2 : ℚ) = 1 ∧ (delta 7 8 3 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3⟩ :=
    BerndtPilot2.delta_eight_th3 7 berndt_b8_seven_via_Eblock (by norm_num)
  simp only [BerndtPilot2.h1_val_seven, BerndtPilot2.h2_val_seven] at d0 d1 d2 d3
  norm_num at d0 d1 d2 d3
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2,
    by exact_mod_cast d3⟩

/-- ВИТРИНА: H8-вектор b = 8 при p = 67 из E-блока (общая форма через
h₁ = h(−67), h₂ = h(−134); численные h₂(67) здесь не требуются). -/
theorem delta_eight_h8_sixtyseven_via_Eblock :
    (delta 67 8 0 : ℚ) = (6 * BerndtPilot2.h1 67 - BerndtPilot2.h2 67) / 4 ∧
      (delta 67 8 1 : ℚ) = (-6 * BerndtPilot2.h1 67 + BerndtPilot2.h2 67) / 4 ∧
      (delta 67 8 2 : ℚ) = (6 * BerndtPilot2.h1 67 + BerndtPilot2.h2 67) / 4 ∧
      (delta 67 8 3 : ℚ) = (6 * BerndtPilot2.h1 67 - BerndtPilot2.h2 67) / 4 :=
  BerndtPilot2.delta_eight_h8 67 berndt_b8_sixtyseven_via_Eblock (by norm_num) (by norm_num)

-- ------ следствия: витрины OctalClose / OctalUltimate -------------------------

/-- ВИТРИНА OctalUltimate-типа (p = 7, Th.2): `Σ(9−2k)δ_{10,k} = 11·h(−7)` —
из E-блок-инстанса (независимо от безусловной `OctalUltimate.sum11_ten_seven`). -/
theorem sum11_ten_seven_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 7 10 k : ℚ))
      = 11 * OctalClose.h1 7 := by
  have h := GiriOctal.sum11_th2_7mod8 7 th2_delta_goal_7mod8_seven_via_Eblock
    (by norm_num) OctalClose.orderOf_10_seven
  rw [h, OctalClose.h1_seven]

/-- ВИТРИНА OctalUltimate-типа (p = 67, Th.1): `Σ(9−2k)δ_{10,k} = 9·h(−67)` —
из E-блок-инстанса (независимо от `OctalUltimate.sum9_ten_sixtyseven`). -/
theorem sum9_ten_sixtyseven_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 67 10 k : ℚ))
      = 9 * OctalClose.h1 67 := by
  have h := GiriOctal.sum9_th1_3mod8 67 th1_delta_goal_3mod8_sixtyseven_via_Eblock
    (by norm_num) OctalUltimate.orderOf_10_sixtyseven
  rw [h, OctalUltimate.h1_sixtyseven]

/-- ВИТРИНА OctalUltimate-типа (p = 7, Th.3): следствия статьи
`4(n₁−n₆) = h(−14) = 4`, `n₀+n₁−n₆−n₇ = h(−7) = 1` — из E-блок-инстанса
(ср. `BerndtPilot2.th3_consequences_seven` с `decide`-инстансом). -/
theorem th3_consequences_seven_via_Eblock :
    4 * ((ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)) = 4 ∧
      ((ncount 7 8 0 : ℚ) + (ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)
        - (ncount 7 8 7 : ℚ)) = 1 := by
  obtain ⟨c1, c2⟩ :=
    BerndtPilot2.th3_consequences_of_b8 7 berndt_b8_seven_via_Eblock (by norm_num)
  exact ⟨calc 4 * ((ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)) = BerndtPilot2.h2 7 := c1
           _ = 4 := BerndtPilot2.h2_val_seven,
         calc ((ncount 7 8 0 : ℚ) + (ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)
              - (ncount 7 8 7 : ℚ)) = BerndtPilot2.h1 7 := c2
           _ = 1 := BerndtPilot2.h1_val_seven⟩

-- ------ §2b. Расширение покрытия: витрины GiriOctal для p = 19, 23, 31 --------
-- (через уже доказанные Berndt-инстансы кирпичей 2–3: `berndt_b10_nineteen`,
--  `berndt_b10_thirtyone`, `berndt_b8_twentythree`; здесь — маршрут через
--  универсальные мосты §1 — единый интерфейс GiriOctal, ср. `decide`-витрины
--  `OctalClose.th2_delta_goal_nineteen`/`th1_delta_goal_thirtyone` и
--  `OctalUltimate.th3_delta_goal_twentythree`.)

/-- ВИТРИНА GiriOctal (p = 19, Th.2, 3 mod 8): `th2_delta_goal_3mod8 19 1 8` —
через `BerndtTh81_b10 19` (числовой инстанс кирпича 3) и мост §1. -/
theorem th2_delta_goal_3mod8_nineteen_via_Berndt :
    GiriOctal.th2_delta_goal_3mod8 19 1 8 := by
  have h := th2_delta_goal_3mod8_of_BerndtTh81_b10 19 BerndtPilot3.berndt_b10_nineteen
  simpa only [BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen] using h

/-- ВИТРИНА GiriOctal (p = 31, Th.1, 7 mod 8): `th1_delta_goal_7mod8 31 3 4`. -/
theorem th1_delta_goal_7mod8_thirtyone_via_Berndt :
    GiriOctal.th1_delta_goal_7mod8 31 3 4 := by
  have h := th1_delta_goal_7mod8_of_BerndtTh81_b10 31 BerndtPilot3.berndt_b10_thirtyone
  simpa only [BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone] using h

/-- ВИТРИНА GiriOctal (p = 23, Th.3): `th3_delta_goal 23 3 4` — через
`BerndtTh71_b8 23` (числовой инстанс кирпича 2) и мост §1. -/
theorem th3_delta_goal_twentythree_via_Berndt :
    GiriOctal.th3_delta_goal 23 3 4 := by
  have h := th3_delta_goal_of_BerndtTh71_b8 23 BerndtPilot2.berndt_b8_twentythree
  simpa only [BerndtPilot2.h1_val_twentythree, BerndtPilot2.h2_val_twentythree] using h

/-- ВИТРИНА (p = 19, Th.2): `Σ(9−2k)δ_{10,k} = 11·h(−19)`. -/
theorem sum11_ten_nineteen_via_Berndt :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 19 10 k : ℚ))
      = 11 * OctalClose.h1 19 := by
  have h := GiriOctal.sum11_th2_3mod8 19 th2_delta_goal_3mod8_nineteen_via_Berndt
    (by norm_num) OctalClose.orderOf_10_nineteen
  rw [h, OctalClose.h1_nineteen]

/-- ВИТРИНА (p = 31, Th.1): `Σ(9−2k)δ_{10,k} = 9·h(−31)`. -/
theorem sum9_ten_thirtyone_via_Berndt :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 31 10 k : ℚ))
      = 9 * OctalClose.h1 31 := by
  have h := GiriOctal.sum9_th1_7mod8 31 th1_delta_goal_7mod8_thirtyone_via_Berndt
    (by norm_num) BerndtPilot3.hord_ten_thirtyone
  rw [h, OctalClose.h1_thirtyone]

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms BerndtPilot8.th1_delta_goal_3mod8_of_BerndtTh81_b10
#print axioms BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10
#print axioms BerndtPilot8.th2_delta_goal_7mod8_seven_via_Eblock
#print axioms BerndtPilot8.th1_delta_goal_3mod8_sixtyseven_via_Eblock
#print axioms BerndtPilot8.sum11_ten_seven_via_Eblock
#print axioms BerndtPilot8.th3_delta_goal_seven_via_Eblock
#print axioms BerndtPilot8.th3_consequences_seven_via_Eblock

end BerndtPilot8
