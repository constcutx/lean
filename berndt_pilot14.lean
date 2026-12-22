import berndt_pilot13
import octal_close
import octal_ultimate
import gamma_sets

/-!
# berndt_pilot14.lean — BERNDT-LEAN-14: кирпич №14 — «EB-ЛИНИЯ ЗАМКНУТА НА ПОТРЕБИТЕЛЕЙ»

Четырнадцатый Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304) и SUZ'95 (Szmidt–Urbanowicz–Zagier, Acta Arith. **71** (1995), Eq. (6)).

## Итог кирпича

Кирпич 13 закрыл **EB-линию**: все шесть точек `EBAssembly` (EB5 1/2, EB8 1/3, EB10 1/3)
и главные входы `BerndtTh81_b10`, `BerndtTh71_b8` стали безусловными теоремами. Отчёт 13
и `n91_final.md` оставили ровно один хвост: **интеграция** — снять гипотезы def-целей
`GiriOctal.th1/th2/th3_delta_goal` и `GiriOctal.sum_bridge_goal_3mod8` в потребителях
(Гирстмайр, Satz 11, следствия Th.3 статьи). Этот кирпич закрывает хвост: **все
частотные следствия линии Берндта — безусловны**, для всех простых `p ≡ 3 (mod 4)`,
`p ≥ 7` (в рамках ord-условий самих статейных теорем).

## Что сделано (сверх кирпича 13)

1. **§1 — def-цели Гирстмайра с числами классов — БЕЗУСЛОВНО** (в потребительской
   форме, h₁ = `OctalClose.h1` = h(−p), h₂ = `OctalClose.h2` = h(−5p), h₂ = `h2K2` = h(−2p)):
   `th1/th2_delta_goal_3mod8_classNumber`, `th1/th2_delta_goal_7mod8_classNumber`,
   `th3_delta_goal_classNumber` — прямые обёртки `BerndtPilot13.*_unconditional`
   (согласование имён `BerndtPilot2/3.h*` ↔ `OctalClose.h*` — definitional, abbrev).

2. **§2 — Σ-следствия статейных профилей (9h₁ / 11h₁ / 7h₁) — БЕЗУСЛОВНО**:
   без посылки «hgoal» (она доказана в §1): `sum9_th1_3mod8_classNumber`,
   `sum9_th1_7mod8_classNumber`, `sum11_th2_3mod8_classNumber`,
   `sum11_th2_7mod8_classNumber`, `sum7_th3_classNumber`.

3. **§3 — мосты Сатца 11 (сумма цифр полупериода) — БЕЗУСЛОВНО** для всех четырёх
   статейных ветвей базы 10 и ветви Th.3 базы 8:
   `2·Σ_{k<10} k·n_{10,k} = 9T − 9h₁` (Th.1, обе ветви p mod 8),
   `2·Σ_{k<10} k·n_{10,k} = 9T − 11h₁` (Th.2, обе ветви),
   `2·Σ_{k<8} k·n_{8,k} = 7T − 7h₁` (Th.3, 7 mod 8), где `T = (p−1)/2`.
   Это ровно безусловная форма def-цели §8 `GiriOctal.sum_bridge_goal_3mod8`
   (ранее — условной на δ-профиль; ср. `OctalClose.sum_bridge_goal_3mod8_proved`).

4. **§4 — следствия Th.3 статьи — БЕЗУСЛОВНО** (`th3_consequences_unconditional`):
   `4(n₁−n₆) = h(−2p) ∧ n₀+n₁−n₆−n₇ = h(−p)` — без посылки `th3_delta_goal`
   (условная версия — `OctalUltimate.th3_consequences_classNumber`).

5. **§5 — витрины ядром:** p = 67 (Th.1, 3 mod 8), p = 31 (Th.1, 7 mod 8),
   p = 7 (Th.2, 7 mod 8), p = 23 (Th.3): значения мостов 288, 108, 16, 56.

0 sorry / 0 axiom / 0 admit / 0 native_decide / 0 unsafe.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace BerndtPilot14

open GiriFreq

-- ============================================================
-- §1. DEF-ЦЕЛИ ГИРСТМАЙРА С ЧИСЛАМИ КЛАССОВ — БЕЗУСЛОВНО
-- ============================================================

/-- **def-цель Th.1 (3 mod 8) — БЕЗУСЛОВНО**, h₁ = h(−p), h₂ = h(−5p):
`δ₀ = 0, δ₁ = δ₄ = 3h₁/2 − h₂/4, δ₂ = −δ₁, δ₃ = 3h₁/2 + h₂/4`.
Обёртка `BerndtPilot13.th1_delta_goal_3mod8_unconditional` в потребительской
форме `OctalClose.h1/h2`. -/
theorem th1_delta_goal_3mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GiriOctal.th1_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) :=
  BerndtPilot13.th1_delta_goal_3mod8_unconditional p hp7 hp8 hord

/-- **def-цель Th.2 (3 mod 8) — БЕЗУСЛОВНО** (10 — первообразный корень):
`δ₀ = h₁, δ₁ = −h₂/4, δ₂ = δ₃ = h₂/4, δ₄ = 2h₁ − h₂/4`. -/
theorem th2_delta_goal_3mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    GiriOctal.th2_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) :=
  BerndtPilot13.th2_delta_goal_3mod8_unconditional p hp7 hp8 hord

/-- **def-цель Th.1 (7 mod 8) — БЕЗУСЛОВНО**:
`δ₀ = h₁ − h₂/2, δ₁ = h₂/4, δ₂ = 3h₂/4, δ₃ = δ₄ = −h₂/4`. -/
theorem th1_delta_goal_7mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GiriOctal.th1_delta_goal_7mod8 p (OctalClose.h1 p) (OctalClose.h2 p) :=
  BerndtPilot13.th1_delta_goal_7mod8_unconditional p hp7

/-- **def-цель Th.2 (7 mod 8) — БЕЗУСЛОВНО**:
`δ₀ = h₁ − h₂/2, δ₁ = h₁/2 + h₂/4, δ₂ = −h₁/2 + 3h₂/4, δ₃ = h₁/2 − h₂/4, δ₄ = −δ₁`. -/
theorem th2_delta_goal_7mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GiriOctal.th2_delta_goal_7mod8 p (OctalClose.h1 p) (OctalClose.h2 p) :=
  BerndtPilot13.th2_delta_goal_7mod8_unconditional p hp7

/-- **def-цель Th.3 (8-ричные, 7 mod 8) — БЕЗУСЛОВНО**, h₂ = h(−2p) = h(−8p):
`δ₀ = h₁ − h₂/4, δ₁ = δ₂ = h₂/4, δ₃ = −h₂/4`. -/
theorem th3_delta_goal_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GiriOctal.th3_delta_goal p (OctalClose.h1 p) (OctalUltimate.h2K2 p) :=
  BerndtPilot13.th3_delta_goal_unconditional p hp7

-- ============================================================
-- §2. Σ-СЛЕДСТВИЯ ПРОФИЛЕЙ (9h₁ / 11h₁ / 7h₁) — БЕЗУСЛОВНО
-- ============================================================

/-- **Th.1 (3 mod 8): `Σ_{k<5}(9−2k)δ_{10,k} = 9·h(−p)` — БЕЗУСЛОВНО**
(посылка δ-профиля снята теоремой §1). -/
theorem sum9_th1_3mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 9 * OctalClose.h1 p :=
  GiriOctal.sum9_th1_3mod8 p
    (th1_delta_goal_3mod8_classNumber p hp7 hp8 hord) hp8 hord

/-- **Th.1 (7 mod 8): `Σ_{k<5}(9−2k)δ_{10,k} = 9·h(−p)` — БЕЗУСЛОВНО.** -/
theorem sum9_th1_7mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 9 * OctalClose.h1 p :=
  GiriOctal.sum9_th1_7mod8 p
    (th1_delta_goal_7mod8_classNumber p hp7) hp8 hord

/-- **Th.2 (3 mod 8): `Σ_{k<5}(9−2k)δ_{10,k} = 11·h(−p)` — БЕЗУСЛОВНО.** -/
theorem sum11_th2_3mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 11 * OctalClose.h1 p :=
  GiriOctal.sum11_th2_3mod8 p
    (th2_delta_goal_3mod8_classNumber p hp7 hp8 hord) hp8 hord

/-- **Th.2 (7 mod 8): `Σ_{k<5}(9−2k)δ_{10,k} = 11·h(−p)` — БЕЗУСЛОВНО.** -/
theorem sum11_th2_7mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 11 * OctalClose.h1 p :=
  GiriOctal.sum11_th2_7mod8 p
    (th2_delta_goal_7mod8_classNumber p hp7) hp8 hord

/-- **Th.3 (8-ричные): `Σ_{k<4}(7−2k)δ_{8,k} = 7·h(−p)` — БЕЗУСЛОВНО.** -/
theorem sum7_th3_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ))
      = 7 * OctalClose.h1 p :=
  GiriOctal.sum7_th3 p (th3_delta_goal_classNumber p hp7) hp8 hord

-- ============================================================
-- §3. МОСТЫ САТЦА 11 (СУММА ЦИФР ПОЛУПЕРИОДА) — БЕЗУСЛОВНО
-- ============================================================
-- Тождество `GiriOctal.two_mul_sum_ncount_ten/eight` (безусловное) связывает
-- Σ k·n_k с Σ(9−2k)δ_k; подстановка теорем §2 снимает последнюю гипотезу
-- def-цели §8 `GiriOctal.sum_bridge_goal_3mod8`.

/-- **Сатц 11, b = 10, Th.1 (3 mod 8): `2·Σ_{k<10} k·n_{10,k} = 9T − 9·h(−p)`,
T = (p−1)/2 — БЕЗУСЛОВНО.** Безусловная форма def-цели `sum_bridge_goal_3mod8`. -/
theorem satz11_ten_th1_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount p 10 k : ℚ))
      = 9 * (((p - 1) / 2 : ℕ) : ℚ) - 9 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hZ := GiriOctal.two_mul_sum_ncount_ten p hp2 (Fact.out : p % 4 = 3)
  have h9 := sum9_th1_3mod8_classNumber p hp7 hp8 hord
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hc
  rw [h9] at hc
  exact hc

/-- **Сатц 11, b = 10, Th.1 (7 mod 8): `2·Σ_{k<10} k·n_{10,k} = 9T − 9·h(−p)` — БЕЗУСЛОВНО.** -/
theorem satz11_ten_th1_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount p 10 k : ℚ))
      = 9 * (((p - 1) / 2 : ℕ) : ℚ) - 9 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hZ := GiriOctal.two_mul_sum_ncount_ten p hp2 (Fact.out : p % 4 = 3)
  have h9 := sum9_th1_7mod8_classNumber p hp7 hp8 hord
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hc
  rw [h9] at hc
  exact hc

/-- **Сатц 11, b = 10, Th.2 (3 mod 8): `2·Σ_{k<10} k·n_{10,k} = 9T − 11·h(−p)` — БЕЗУСЛОВНО.** -/
theorem satz11_ten_th2_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount p 10 k : ℚ))
      = 9 * (((p - 1) / 2 : ℕ) : ℚ) - 11 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hZ := GiriOctal.two_mul_sum_ncount_ten p hp2 (Fact.out : p % 4 = 3)
  have h11 := sum11_th2_3mod8_classNumber p hp7 hp8 hord
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hc
  rw [h11] at hc
  exact hc

/-- **Сатц 11, b = 10, Th.2 (7 mod 8): `2·Σ_{k<10} k·n_{10,k} = 9T − 11·h(−p)` — БЕЗУСЛОВНО.** -/
theorem satz11_ten_th2_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount p 10 k : ℚ))
      = 9 * (((p - 1) / 2 : ℕ) : ℚ) - 11 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hZ := GiriOctal.two_mul_sum_ncount_ten p hp2 (Fact.out : p % 4 = 3)
  have h11 := sum11_th2_7mod8_classNumber p hp7 hp8 hord
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hc
  rw [h11] at hc
  exact hc

/-- **Сатц 11, b = 8, Th.3: `2·Σ_{k<8} k·n_{8,k} = 7T − 7·h(−p)`, T = (p−1)/2 — БЕЗУСЛОВНО.** -/
theorem satz11_eight_th3 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    2 * (∑ k ∈ Finset.range 8, (k : ℚ) * (ncount p 8 k : ℚ))
      = 7 * (((p - 1) / 2 : ℕ) : ℚ) - 7 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hZ := GiriOctal.two_mul_sum_ncount_eight p hp2 (Fact.out : p % 4 = 3)
  have h7 := sum7_th3_classNumber p hp7 hp8 hord
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hc
  rw [h7] at hc
  exact hc

-- ============================================================
-- §4. СЛЕДСТВИЯ Th.3 СТАТЬИ — БЕЗУСЛОВНО
-- ============================================================

/-- ⭐ **Следствия Th.3 статьи — БЕЗУСЛОВНО** (посылка δ-профиля снята §1):
`4(n₁−n₆) = h(−2p) ∧ n₀+n₁−n₆−n₇ = h(−p)`. Условная версия —
`OctalUltimate.th3_consequences_classNumber`. -/
theorem th3_consequences_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = OctalUltimate.h2K2 p ∧
      ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
        - (ncount p 8 7 : ℚ)) = OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hg := th3_delta_goal_classNumber p hp7
  have hc := hg hp8 hord
  exact GiriOctal.th3_consequences p hp2 (Fact.out : p % 4 = 3) hc.1 hc.2.1

-- ============================================================
-- §5. ВИТРИНЫ (ЯДРО LEAN; h-ЗНАЧЕНИЯ — ИЗ НАШИХ ТЕОРЕМ)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 67 (Th.1, 3 mod 8): `Σ(9−2k)δ = 9 = 9·h(−67)` — безусловно. -/
theorem sum9_th1_sixtyseven :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 67 10 k : ℚ)) = 9 * 1 := by
  have h := sum9_th1_3mod8_classNumber 67 (by norm_num) (by norm_num)
    OctalUltimate.orderOf_10_sixtyseven
  have h1v : OctalClose.h1 67 = 1 := BerndtPilot3.h1_val_sixtyseven
  rw [h, h1v]

/-- ВИТРИНА p = 67 (Th.1, 3 mod 8): мост Сатца 11: `2·Σ k·n_{10,k} = 9·33 − 9·1 = 288`. -/
theorem satz11_ten_th1_sixtyseven :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount 67 10 k : ℚ)) = 288 := by
  have h := satz11_ten_th1_3mod8 67 (by norm_num) (by norm_num)
    OctalUltimate.orderOf_10_sixtyseven
  have h1v : OctalClose.h1 67 = 1 := BerndtPilot3.h1_val_sixtyseven
  rw [h, h1v]
  norm_num

/-- ВИТРИНА p = 31 (Th.1, 7 mod 8): мост Сатца 11: `2·Σ k·n_{10,k} = 9·15 − 9·3 = 108`. -/
theorem satz11_ten_th1_thirtyone :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount 31 10 k : ℚ)) = 108 := by
  have hord : orderOf (10 : ZMod 31) = (31 - 1) / 2 := by
    rw [GiriLinked.giri_orderOf_10_31]
  have h := satz11_ten_th1_7mod8 31 (by norm_num) (by norm_num) hord
  have h1v : OctalClose.h1 31 = 3 := by
    rw [OctalClose.h1_eq_hMinus 31 (by norm_num), GiriLinked.p31_hMinus_value]
    norm_num
  rw [h, h1v]
  norm_num

/-- ВИТРИНА p = 7 (Th.2, 7 mod 8): мост Сатца 11: `2·Σ k·n_{10,k} = 9·3 − 11·1 = 16`. -/
theorem satz11_ten_th2_seven :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount 7 10 k : ℚ)) = 16 := by
  have h := satz11_ten_th2_7mod8 7 (by norm_num) (by norm_num)
    OctalClose.orderOf_10_seven
  have h1v : OctalClose.h1 7 = 1 := BerndtPilot3.h1_val_seven
  rw [h, h1v]
  norm_num

/-- ВИТРИНА p = 23 (Th.3): мост Сатца 11: `2·Σ k·n_{8,k} = 7·11 − 7·3 = 56`. -/
theorem satz11_eight_twentythree :
    2 * (∑ k ∈ Finset.range 8, (k : ℚ) * (ncount 23 8 k : ℚ)) = 56 := by
  have h := satz11_eight_th3 23 (by norm_num) (by norm_num)
    OctalUltimate.orderOf_8_twentythree
  have h1v : OctalClose.h1 23 = 3 := BerndtPilot9.h1_val_twentythree_cl
  rw [h, h1v]
  norm_num

end Showcases

-- ============================================================
-- §6. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms BerndtPilot14.th1_delta_goal_3mod8_classNumber
#print axioms BerndtPilot14.th2_delta_goal_3mod8_classNumber
#print axioms BerndtPilot14.th1_delta_goal_7mod8_classNumber
#print axioms BerndtPilot14.th2_delta_goal_7mod8_classNumber
#print axioms BerndtPilot14.th3_delta_goal_classNumber
#print axioms BerndtPilot14.sum9_th1_3mod8_classNumber
#print axioms BerndtPilot14.sum9_th1_7mod8_classNumber
#print axioms BerndtPilot14.sum11_th2_3mod8_classNumber
#print axioms BerndtPilot14.sum11_th2_7mod8_classNumber
#print axioms BerndtPilot14.sum7_th3_classNumber
#print axioms BerndtPilot14.satz11_ten_th1_3mod8
#print axioms BerndtPilot14.satz11_ten_th1_7mod8
#print axioms BerndtPilot14.satz11_ten_th2_3mod8
#print axioms BerndtPilot14.satz11_ten_th2_7mod8
#print axioms BerndtPilot14.satz11_eight_th3
#print axioms BerndtPilot14.th3_consequences_unconditional
#print axioms BerndtPilot14.satz11_ten_th1_sixtyseven
#print axioms BerndtPilot14.satz11_eight_twentythree

end BerndtPilot14
