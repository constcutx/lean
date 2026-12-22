import berndt_pilot
import octal_quarter2
import octal_ultimate

/-!
# berndt_pilot2.lean — BERNDT-LEAN-2: кирпич №2 — вход Th 7.1 (b = 8) и δ-вектор H8/Th.3

Второй Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22** (1976),
261–304; интервалы k/8 — гл. 7). Продолжение `berndt_pilot.lean`; это ЛЕММА 2
из «плана следующих 2 лемм» отчёта `ath/research/berndt_lean1_report.md` §5
(шаги 4–5 плана §6 обзора `ath/research/berndt_interval_sums.md`).

## Что формализовано (0 sorry/axiom/admit)

* `h1`, `h2` — числа классов h(−p) (ℚ-форма `OctalClose.h1`) и
  h(−2p) = h(−8p) (ℚ-форма `OctalUltimate.h2K2`); мосты `h1_eq_classNumber`,
  `h2_eq_hMinus2P` (развёртка 🏆 `K2pFinal.main_theorem_K2p`, h₂ = −S2/(8p));
* `BerndtTh71_b8` — ИМЕНОВАННЫЙ ВХОД Берндта (Th 7.1, интервалы k/8) для всех
  простых p ≡ 3 (mod 4): система четырёх γ_{8,k} в двух ветвях p mod 8:
  - ветвь p ≡ 3 (mod 8) — наша H8-ветвь (в статье отсутствует, эмпирическая находка
    OCT-DELTA; 76/76 простых 7 < p < 2000, домен p ≥ 11: при p = 3 формулы ложны);
  - ветвь p ≡ 7 (mod 8) — дословная специализация Th 7.1 = Th.3 Гирстмайра
    (78/78 простых p < 2000);
* из входа доказаны оба δ-вектора:
  - `delta_eight_h8`  — (6h₁−h₂)/4, (−6h₁+h₂)/4, (6h₁+h₂)/4, (6h₁−h₂)/4;
  - `delta_eight_th3` — h₁−h₂/4, h₂/4, h₂/4, −h₂/4;
* покоординатные δ-леммы показывают МИНИМАЛЬНОСТЬ входа: он нужен лишь для γ₁, γ₃;
  γ₂ берётся из нашей P2 (`OctalQuarter2.gamma_eight_two_*`, δ₁ = γ₂−γ₁ и δ₂ = γ₃−γ₂),
  γ₄ — из нашей P1 (`OctalQuarter.gamma_eight_four_*`, δ₃ = γ₄−γ₃); δ₀ = γ₁ — чисто вход;
* `th3_delta_goal_of_b8` — из входа следует прежняя def-цель `GiriOctal.th3_delta_goal`:
  открываются все её следствия (`sum7_of_b8`: Σ(7−2k)δ_{8,k} = 7·h(−p));
* `th3_consequences_of_b8` — следствия статьи 4(n₁−n₆) = h(−2p), n₀+n₁−n₆−n₇ = h(−p)
  (через нашу структурную `GiriOctal.th3_consequences`);
* витрины p = 7, 11, 19, 23, 31: вход `BerndtTh71_b8 p` для этих p ДОКАЗАН
  (числа γ_{8,k}, δ_{8,k}, h₁, h₂ сверены питоном заранее — см. отчёт), из него
  получены конкретные δ-векторы и независимо перепроверены ядром (`decide`).

## Честный остаток

`BerndtTh71_b8` — гипотеза-вход (аналог `SUZ95Eq6`/`th3_delta_goal`): сама теорема
Берндта 7.1 (интервальные суммы через character analogues of Poisson summation /
Washington Cor. 4.6, Th. 4.9, Th. 4.17) не формализована. H8-ветвь — наша
эмпирическая находка (требует берндтовского доказательства). Класс-числовые входы
h₁, h₂ — безусловны (наши `ParamFullClose`, `K2pFinal`).

Численная перепроверка (питон, точная арифметика, ДО Lean): формулы обеих ветвей —
0 расхождений на всех простых 7 ≤ p < 2000 (76 в ветви 3 mod 8 + 78 в ветви 7 mod 8).

Сборка (cwd = ath/lean):
  python3 m2_compile.py berndt_pilot2.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace BerndtPilot2

open GiriFreq

-- ============================================================
-- §0. ЧИСЛА КЛАССОВ h₁ = h(−p), h₂ = h(−2p): ЯВНЫЕ ФОРМЫ И МОСТЫ
-- ============================================================

/-- h₁(p) = h(−p) — число классов ℚ(√−p) (ℚ-форма `OctalClose.h1`). -/
abbrev h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ := OctalClose.h1 p

/-- h₂(p) = h(−2p) = h(−8p) — число классов ℚ(√−2p) (ℚ-форма `OctalUltimate.h2K2`;
внутри — конвейер 🏆 `K2pFinal.main_theorem_K2p`). -/
abbrev h2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ := OctalUltimate.h2K2 p

/-- **МОСТ h₁**: h₁(p) = classNumber ℚ(√−p) — развёртка определения. -/
theorem h1_eq_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    h1 p = ((NumberField.classNumber (ParamGround.KP p) : ℤ) : ℚ) := rfl

/-- **МОСТ h₂**: h₂(p) = h(−2p) = `K2pFinal.hMinus2P` = −S2/(8p),
S2 = Σ_{a mod 8p} χ_{−8p}(a)·a — развёртка 🏆 `K2pFinal.main_theorem_K2p`
(classNumber ℚ(√−2p) = h(−2p)). -/
theorem h2_eq_hMinus2P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (h2 p : ℂ) = K2pFinal.hMinus2P p
      (K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)) :=
  OctalUltimate.h2K2_eq_hMinus2P p

-- ============================================================
-- §1. ВХОД БЕРНДТА: Th 7.1 ДЛЯ b = 8 (СИСТЕМА γ_{8,k})
-- ============================================================

/-- **ВХОД БЕРНДТА (Th 7.1, интервалы k/8)** для всех простых p ≡ 3 (mod 4):
система из четырёх γ_{8,k} в двух ветвях p mod 8, через h₁ = h(−p), h₂ = h(−2p):

* **ветвь p ≡ 3 (mod 8)** — наша H8-ветвь (в статье Берндта / специализации Гирстмайра
  отсутствует; эмпирическая находка OCT-DELTA, 76/76 простых 7 < p < 2000; при p = 3
  формулы не выполняются, домен p ≥ 11):
  `γ₁ = (6h₁−h₂)/4, γ₂ = 0, γ₃ = (6h₁+h₂)/4, γ₄ = 3h₁`;
* **ветвь p ≡ 7 (mod 8)** — дословная специализация Th 7.1 (совпадает с Th.3
  Гирстмайра; 78/78 простых p < 2000):
  `γ₁ = h₁−h₂/4, γ₂ = h₁, γ₃ = h₁+h₂/4, γ₄ = h₁`.

Честная оговорка: компоненты γ_{8,2}, γ_{8,4} в обеих ветвях УЖЕ доказаны нами
(P2 `OctalQuarter2.gamma_eight_two_*`; P1 `OctalQuarter.gamma_eight_four_*`), так что
вход реально нужен лишь для γ_{8,1}, γ_{8,3}; система выписана целиком для точного
соответствия формулировке теоремы Берндта. -/
def BerndtTh71_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (p % 8 = 3 →
    (gamma p 8 1 : ℚ) = (6 * h1 p - h2 p) / 4 ∧
      (gamma p 8 2 : ℚ) = 0 ∧
      (gamma p 8 3 : ℚ) = (6 * h1 p + h2 p) / 4 ∧
      (gamma p 8 4 : ℚ) = 3 * h1 p) ∧
  (p % 8 = 7 →
    (gamma p 8 1 : ℚ) = h1 p - h2 p / 4 ∧
      (gamma p 8 2 : ℚ) = h1 p ∧
      (gamma p 8 3 : ℚ) = h1 p + h2 p / 4 ∧
      (gamma p 8 4 : ℚ) = h1 p)

-- ============================================================
-- §2. ТЕЛЕСКОП γ: δ_{8,k} = γ_{8,k+1} − γ_{8,k}
-- ============================================================

/-- Телескоп для b = 8 (в ℚ): `δ_{8,k} = γ_{8,k+1} − γ_{8,k}` (k+1 ≤ 8, p ≠ 2). -/
lemma delta_eight_cast (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (hk : k + 1 ≤ 8) :
    (delta p 8 k : ℚ) = (gamma p 8 (k + 1) : ℚ) - (gamma p 8 k : ℚ) := by
  have hpb : ¬ p ∣ 8 := GiriOctal.prime_not_dvd_eight p hp2
  have h := delta_eq_gamma_diff p 8 k (by norm_num) hpb hk
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  exact h'

-- ============================================================
-- §3. ПОКООРДИНАТНЫЕ δ: ВХОД НУЖЕН ТОЛЬКО ДЛЯ γ₁, γ₃ (γ₂, γ₄ — НАШИ P1/P2)
-- ============================================================

/-- δ₀ = γ₁ (вход H8; P1/P2 не нужны). -/
theorem delta_eight_zero_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3)
    (hg1 : (gamma p 8 1 : ℚ) = (6 * h1 p - h2 p) / 4) :
    (delta p 8 0 : ℚ) = (6 * h1 p - h2 p) / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have h0 : (gamma p 8 0 : ℚ) = 0 := by rw [gamma_zero p 8]; norm_num
  rw [delta_eight_cast p hp2 (k := 0) (by norm_num), h0, hg1]
  ring

/-- δ₁ = γ₂ − γ₁ = −γ₁ (γ₂ = 0 — НАША P2 `gamma_eight_two_3mod8`). -/
theorem delta_eight_one_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3)
    (hg1 : (gamma p 8 1 : ℚ) = (6 * h1 p - h2 p) / 4) :
    (delta p 8 1 : ℚ) = (-6 * h1 p + h2 p) / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hP2 : (gamma p 8 2 : ℚ) = 0 := by
    have h := OctalQuarter2.gamma_eight_two_3mod8 p hp8
    exact_mod_cast h
  rw [delta_eight_cast p hp2 (k := 1) (by norm_num), hP2, hg1]
  ring

/-- δ₂ = γ₃ − γ₂ = γ₃ (γ₂ = 0 — НАША P2). -/
theorem delta_eight_two_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3)
    (hg3 : (gamma p 8 3 : ℚ) = (6 * h1 p + h2 p) / 4) :
    (delta p 8 2 : ℚ) = (6 * h1 p + h2 p) / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hP2 : (gamma p 8 2 : ℚ) = 0 := by
    have h := OctalQuarter2.gamma_eight_two_3mod8 p hp8
    exact_mod_cast h
  rw [delta_eight_cast p hp2 (k := 2) (by norm_num), hP2, hg3]
  ring

/-- δ₃ = γ₄ − γ₃ (γ₄ = 3h₁ — НАША P1 `gamma_eight_four_3mod8`). -/
theorem delta_eight_three_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p)
    (hg3 : (gamma p 8 3 : ℚ) = (6 * h1 p + h2 p) / 4) :
    (delta p 8 3 : ℚ) = (6 * h1 p - h2 p) / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hP1 : (gamma p 8 4 : ℚ) = 3 * h1 p :=
    OctalQuarter.gamma_eight_four_3mod8 p hp8 hp7
  rw [delta_eight_cast p hp2 (k := 3) (by norm_num), hP1, hg3]
  ring

/-- δ₀ = γ₁ (вход Th.3, ветвь 7 mod 8). -/
theorem delta_eight_zero_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7)
    (hg1 : (gamma p 8 1 : ℚ) = h1 p - h2 p / 4) :
    (delta p 8 0 : ℚ) = h1 p - h2 p / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have h0 : (gamma p 8 0 : ℚ) = 0 := by rw [gamma_zero p 8]; norm_num
  rw [delta_eight_cast p hp2 (k := 0) (by norm_num), h0, hg1]
  ring

/-- δ₁ = γ₂ − γ₁ = h₂/4 (γ₂ = h₁ — НАША P2 `gamma_eight_two_7mod8`). -/
theorem delta_eight_one_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hg1 : (gamma p 8 1 : ℚ) = h1 p - h2 p / 4) :
    (delta p 8 1 : ℚ) = h2 p / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hP2 : (gamma p 8 2 : ℚ) = h1 p :=
    OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7
  rw [delta_eight_cast p hp2 (k := 1) (by norm_num), hP2, hg1]
  ring

/-- δ₂ = γ₃ − γ₂ = h₂/4 (γ₂ = h₁ — НАША P2). -/
theorem delta_eight_two_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hg3 : (gamma p 8 3 : ℚ) = h1 p + h2 p / 4) :
    (delta p 8 2 : ℚ) = h2 p / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hP2 : (gamma p 8 2 : ℚ) = h1 p :=
    OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7
  rw [delta_eight_cast p hp2 (k := 2) (by norm_num), hP2, hg3]
  ring

/-- δ₃ = γ₄ − γ₃ = −h₂/4 (γ₄ = h₁ — НАША P1 `gamma_eight_four_7mod8`). -/
theorem delta_eight_three_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hg3 : (gamma p 8 3 : ℚ) = h1 p + h2 p / 4) :
    (delta p 8 3 : ℚ) = -(h2 p / 4) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hP1 : (gamma p 8 4 : ℚ) = h1 p :=
    OctalQuarter.gamma_eight_four_7mod8 p hp8 hp7
  rw [delta_eight_cast p hp2 (k := 3) (by norm_num), hP1, hg3]
  ring

-- ============================================================
-- §4. δ-ВЕКТОРЫ ИЗ ВХОДА БЕРНДТА
-- ============================================================

/-- **H8-вектор δ** (ветвь p ≡ 3 (mod 8)) из входа `BerndtTh71_b8`
(вход нужен для γ₁, γ₃; γ₂, γ₄ — P1/P2). -/
theorem delta_eight_h8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh71_b8 p) (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (delta p 8 0 : ℚ) = (6 * h1 p - h2 p) / 4 ∧
      (delta p 8 1 : ℚ) = (-6 * h1 p + h2 p) / 4 ∧
      (delta p 8 2 : ℚ) = (6 * h1 p + h2 p) / 4 ∧
      (delta p 8 3 : ℚ) = (6 * h1 p - h2 p) / 4 := by
  obtain ⟨hg1, _, hg3, _⟩ := h.1 hp8
  exact ⟨delta_eight_zero_3mod8 p hp8 hg1, delta_eight_one_3mod8 p hp8 hg1,
    delta_eight_two_3mod8 p hp8 hg3, delta_eight_three_3mod8 p hp8 hp7 hg3⟩

/-- **Th.3-вектор δ** (ветвь p ≡ 7 (mod 8)) из входа `BerndtTh71_b8`. -/
theorem delta_eight_th3 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh71_b8 p) (hp8 : p % 8 = 7) :
    (delta p 8 0 : ℚ) = h1 p - h2 p / 4 ∧
      (delta p 8 1 : ℚ) = h2 p / 4 ∧
      (delta p 8 2 : ℚ) = h2 p / 4 ∧
      (delta p 8 3 : ℚ) = -(h2 p / 4) := by
  have hp7 : 7 ≤ p := by omega
  obtain ⟨hg1, _, hg3, _⟩ := h.2 hp8
  exact ⟨delta_eight_zero_7mod8 p hp8 hg1, delta_eight_one_7mod8 p hp8 hp7 hg1,
    delta_eight_two_7mod8 p hp8 hp7 hg3, delta_eight_three_7mod8 p hp8 hp7 hg3⟩

-- ============================================================
-- §5. СЛЕДСТВИЯ: def-ЦЕЛЬ Th.3, SUМ7, СЛЕДСТВИЯ СТАТЬИ
-- ============================================================

/-- **Из входа Берндта — прежняя def-цель** `GiriOctal.th3_delta_goal` (ветвь 7 mod 8):
открывает все её следствия (`sum7_th3`, `th3_consequences`, мосты `OctalUltimate`). -/
theorem th3_delta_goal_of_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh71_b8 p) :
    GiriOctal.th3_delta_goal p (h1 p) (h2 p) := by
  intro hp8 _
  exact delta_eight_th3 p h hp8

/-- **Σ_{k<4}(7−2k)δ_{8,k} = 7·h(−p)** из входа (через Гирстмайра `sum7_th3`;
безусловная версия — `OctalUltimate.sum7_eight_classNumber`). -/
theorem sum7_of_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh71_b8 p) (hp8 : p % 8 = 7)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ)) = 7 * h1 p :=
  GiriOctal.sum7_th3 p (th3_delta_goal_of_b8 p h) hp8 hord

/-- **Следствия статьи (Th.3)** из входа: `4(n₁−n₆) = h(−2p)` и
`n₀+n₁−n₆−n₇ = h(−p)` (наша структурная `GiriOctal.th3_consequences`). -/
theorem th3_consequences_of_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtTh71_b8 p) (hp8 : p % 8 = 7) :
    4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = h2 p ∧
      ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
        - (ncount p 8 7 : ℚ)) = h1 p := by
  obtain ⟨d0, d1, _, _⟩ := delta_eight_th3 p h hp8
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hp4 : p % 4 = 3 := Fact.out
  exact GiriOctal.th3_consequences p hp2 hp4 d0 d1

-- ============================================================
-- §6. ВИТРИНЫ p = 7, 11, 19, 23, 31 (числа сверены питоном заранее)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩

-- ------ числовые входы: h₁ = h(−p), h₂ = h(−2p) ----------------------------

/-- h₁: 1, 1, 1, 3, 3 (p = 7, 11, 19, 23, 31) — наши теоремы о числах классов. -/
theorem h1_val_seven : h1 7 = 1 := OctalClose.h1_seven
theorem h1_val_eleven : h1 11 = 1 := OctalClose.h1_eleven
theorem h1_val_nineteen : h1 19 = 1 := OctalClose.h1_nineteen
theorem h1_val_twentythree : h1 23 = 3 := OctalUltimate.h1_twentythree
theorem h1_val_thirtyone : h1 31 = 3 := OctalClose.h1_thirtyone

/-- h₂(7) = h(−14) = h(−56) = 4 = −S2/56 (S2 = −224, `K2pFinal.hMinus2P_seven`). -/
theorem h2_val_seven : h2 7 = 4 := by
  show ((NumberField.classNumber (K2pGround.K2P 7) : ℕ) : ℚ) = 4
  have hC : (NumberField.classNumber (K2pGround.K2P 7) : ℂ) = 4 := by
    rw [K2pFinal.main_theorem_K2p (p := 7)]
    have hbridge : K2pFinal.hMinus2P 7
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 7 % 4 = 3)) =
        K2pFinal.hMinus2P 7 (by norm_num) :=
      congrArg (fun (hp2 : (7 : ℕ) ≠ 2) => K2pFinal.hMinus2P 7 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact K2pFinal.hMinus2P_seven
  exact_mod_cast hC

/-- h₂(11) = h(−22) = h(−88) = 2 = −S2/88 (S2 = −176, ядро Lean). -/
theorem h2_val_eleven : h2 11 = 2 := by
  show ((NumberField.classNumber (K2pGround.K2P 11) : ℕ) : ℚ) = 2
  have hC : (NumberField.classNumber (K2pGround.K2P 11) : ℂ) = 2 := by
    rw [K2pFinal.main_theorem_K2p (p := 11)]
    have hbridge : K2pFinal.hMinus2P 11
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 11 % 4 = 3)) =
        K2pFinal.hMinus2P 11 (by norm_num) :=
      congrArg (fun (hp2 : (11 : ℕ) ≠ 2) => K2pFinal.hMinus2P 11 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    unfold K2pFinal.hMinus2P
    rw [K2pFinal.Ssum_chi2p_eq_zsum 11 (by norm_num)]
    have hS : (∑ i ∈ Finset.range (8 * 11),
        K2pGround.chi2p 11 (i : ℤ) * (i : ℤ) : ℤ) = -176 := by decide
    rw [hS]
    norm_num
  exact_mod_cast hC

/-- h₂(19) = h(−38) = h(−152) = 6 = −S2/152 (S2 = −912, `K2pFinal.hMinus2P_nineteen`). -/
theorem h2_val_nineteen : h2 19 = 6 := by
  show ((NumberField.classNumber (K2pGround.K2P 19) : ℕ) : ℚ) = 6
  have hC : (NumberField.classNumber (K2pGround.K2P 19) : ℂ) = 6 := by
    rw [K2pFinal.main_theorem_K2p (p := 19)]
    have hbridge : K2pFinal.hMinus2P 19
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 19 % 4 = 3)) =
        K2pFinal.hMinus2P 19 (by norm_num) :=
      congrArg (fun (hp2 : (19 : ℕ) ≠ 2) => K2pFinal.hMinus2P 19 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact K2pFinal.hMinus2P_nineteen
  exact_mod_cast hC

/-- h₂(23) = h(−46) = h(−184) = 4 (`OctalUltimate.h2K2_twentythree`, S2 = −736). -/
theorem h2_val_twentythree : h2 23 = 4 := OctalUltimate.h2K2_twentythree

/-- h₂(31) = h(−62) = h(−248) = 8 = −S2/248 (S2 = −1984, ядро Lean). -/
theorem h2_val_thirtyone : h2 31 = 8 := by
  show ((NumberField.classNumber (K2pGround.K2P 31) : ℕ) : ℚ) = 8
  have hC : (NumberField.classNumber (K2pGround.K2P 31) : ℂ) = 8 := by
    rw [K2pFinal.main_theorem_K2p (p := 31)]
    have hbridge : K2pFinal.hMinus2P 31
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 31 % 4 = 3)) =
        K2pFinal.hMinus2P 31 (by norm_num) :=
      congrArg (fun (hp2 : (31 : ℕ) ≠ 2) => K2pFinal.hMinus2P 31 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    unfold K2pFinal.hMinus2P
    rw [K2pFinal.Ssum_chi2p_eq_zsum 31 (by norm_num)]
    have hS : (∑ i ∈ Finset.range (8 * 31),
        K2pGround.chi2p 31 (i : ℤ) * (i : ℤ) : ℤ) = -1984 := by decide
    rw [hS]
    norm_num
  exact_mod_cast hC

-- ------ вход Берндта: инстанцируется и ДОКАЗЫВАЕТСЯ для пяти p -------------
-- (γ-значения — ядро Lean на ℤ, затем каст; числа сверены питоном заранее)

/-- ВИТРИНА p = 7 (7 mod 8): `BerndtTh71_b8 7` ДОКАЗАН (γ₈ = (0,1,2,1), h₂ = 4). -/
theorem berndt_b8_seven : BerndtTh71_b8 7 := by
  constructor
  · intro h8; exact absurd h8 (by norm_num)
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1_val_seven, h2_val_seven]; norm_num
      exact_mod_cast (show gamma 7 8 1 = 0 by decide)
    · rw [h1_val_seven]
      exact_mod_cast (show gamma 7 8 2 = 1 by decide)
    · rw [h1_val_seven, h2_val_seven]; norm_num
      exact_mod_cast (show gamma 7 8 3 = 2 by decide)
    · rw [h1_val_seven]
      exact_mod_cast (show gamma 7 8 4 = 1 by decide)

/-- ВИТРИНА p = 11 (3 mod 8, H8): `BerndtTh71_b8 11` ДОКАЗАН (γ₈ = (1,0,2,3)). -/
theorem berndt_b8_eleven : BerndtTh71_b8 11 := by
  constructor
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1_val_eleven, h2_val_eleven]; norm_num
      exact_mod_cast (show gamma 11 8 1 = 1 by decide)
    · exact_mod_cast (show gamma 11 8 2 = 0 by decide)
    · rw [h1_val_eleven, h2_val_eleven]; norm_num
      exact_mod_cast (show gamma 11 8 3 = 2 by decide)
    · rw [h1_val_eleven]; norm_num
      exact_mod_cast (show gamma 11 8 4 = 3 by decide)
  · intro h8; exact absurd h8 (by norm_num)

/-- ВИТРИНА p = 19 (3 mod 8, H8): `BerndtTh71_b8 19` ДОКАЗАН (γ₈ = (0,0,3,3)). -/
theorem berndt_b8_nineteen : BerndtTh71_b8 19 := by
  constructor
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1_val_nineteen, h2_val_nineteen]; norm_num
      exact_mod_cast (show gamma 19 8 1 = 0 by decide)
    · exact_mod_cast (show gamma 19 8 2 = 0 by decide)
    · rw [h1_val_nineteen, h2_val_nineteen]; norm_num
      exact_mod_cast (show gamma 19 8 3 = 3 by decide)
    · rw [h1_val_nineteen]; norm_num
      exact_mod_cast (show gamma 19 8 4 = 3 by decide)
  · intro h8; exact absurd h8 (by norm_num)

/-- ВИТРИНА p = 23 (7 mod 8): `BerndtTh71_b8 23` ДОКАЗАН (γ₈ = (2,3,4,3)). -/
theorem berndt_b8_twentythree : BerndtTh71_b8 23 := by
  constructor
  · intro h8; exact absurd h8 (by norm_num)
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1_val_twentythree, h2_val_twentythree]; norm_num
      exact_mod_cast (show gamma 23 8 1 = 2 by decide)
    · rw [h1_val_twentythree]
      exact_mod_cast (show gamma 23 8 2 = 3 by decide)
    · rw [h1_val_twentythree, h2_val_twentythree]; norm_num
      exact_mod_cast (show gamma 23 8 3 = 4 by decide)
    · rw [h1_val_twentythree]
      exact_mod_cast (show gamma 23 8 4 = 3 by decide)

/-- ВИТРИНА p = 31 (7 mod 8): `BerndtTh71_b8 31` ДОКАЗАН (γ₈ = (1,3,5,3)). -/
theorem berndt_b8_thirtyone : BerndtTh71_b8 31 := by
  constructor
  · intro h8; exact absurd h8 (by norm_num)
  · intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1_val_thirtyone, h2_val_thirtyone]; norm_num
      exact_mod_cast (show gamma 31 8 1 = 1 by decide)
    · rw [h1_val_thirtyone]
      exact_mod_cast (show gamma 31 8 2 = 3 by decide)
    · rw [h1_val_thirtyone, h2_val_thirtyone]; norm_num
      exact_mod_cast (show gamma 31 8 3 = 5 by decide)
    · rw [h1_val_thirtyone]
      exact_mod_cast (show gamma 31 8 4 = 3 by decide)

-- ------ δ-векторы витрин: из входа + P1/P2 ---------------------------------

/-- ВИТРИНА p = 7: Th.3-вектор δ₈ = (0, 1, 1, −1) — из входа + P1/P2. -/
theorem delta_eight_seven :
    (delta 7 8 0 : ℚ) = 0 ∧ (delta 7 8 1 : ℚ) = 1 ∧
      (delta 7 8 2 : ℚ) = 1 ∧ (delta 7 8 3 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3⟩ := delta_eight_th3 7 berndt_b8_seven (by norm_num)
  exact ⟨calc (delta 7 8 0 : ℚ) = h1 7 - h2 7 / 4 := d0
           _ = 0 := by rw [h1_val_seven, h2_val_seven]; norm_num,
         calc (delta 7 8 1 : ℚ) = h2 7 / 4 := d1
           _ = 1 := by rw [h2_val_seven]; norm_num,
         calc (delta 7 8 2 : ℚ) = h2 7 / 4 := d2
           _ = 1 := by rw [h2_val_seven]; norm_num,
         calc (delta 7 8 3 : ℚ) = -(h2 7 / 4) := d3
           _ = -1 := by rw [h2_val_seven]; norm_num⟩

/-- ВИТРИНА p = 11: H8-вектор δ₈ = (1, −1, 2, 1). -/
theorem delta_eight_eleven :
    (delta 11 8 0 : ℚ) = 1 ∧ (delta 11 8 1 : ℚ) = -1 ∧
      (delta 11 8 2 : ℚ) = 2 ∧ (delta 11 8 3 : ℚ) = 1 := by
  obtain ⟨d0, d1, d2, d3⟩ := delta_eight_h8 11 berndt_b8_eleven (by norm_num) (by norm_num)
  exact ⟨calc (delta 11 8 0 : ℚ) = (6 * h1 11 - h2 11) / 4 := d0
           _ = 1 := by rw [h1_val_eleven, h2_val_eleven]; norm_num,
         calc (delta 11 8 1 : ℚ) = (-6 * h1 11 + h2 11) / 4 := d1
           _ = -1 := by rw [h1_val_eleven, h2_val_eleven]; norm_num,
         calc (delta 11 8 2 : ℚ) = (6 * h1 11 + h2 11) / 4 := d2
           _ = 2 := by rw [h1_val_eleven, h2_val_eleven]; norm_num,
         calc (delta 11 8 3 : ℚ) = (6 * h1 11 - h2 11) / 4 := d3
           _ = 1 := by rw [h1_val_eleven, h2_val_eleven]; norm_num⟩

/-- ВИТРИНА p = 19: H8-вектор δ₈ = (0, 0, 3, 0). -/
theorem delta_eight_nineteen :
    (delta 19 8 0 : ℚ) = 0 ∧ (delta 19 8 1 : ℚ) = 0 ∧
      (delta 19 8 2 : ℚ) = 3 ∧ (delta 19 8 3 : ℚ) = 0 := by
  obtain ⟨d0, d1, d2, d3⟩ := delta_eight_h8 19 berndt_b8_nineteen (by norm_num) (by norm_num)
  exact ⟨calc (delta 19 8 0 : ℚ) = (6 * h1 19 - h2 19) / 4 := d0
           _ = 0 := by rw [h1_val_nineteen, h2_val_nineteen]; norm_num,
         calc (delta 19 8 1 : ℚ) = (-6 * h1 19 + h2 19) / 4 := d1
           _ = 0 := by rw [h1_val_nineteen, h2_val_nineteen]; norm_num,
         calc (delta 19 8 2 : ℚ) = (6 * h1 19 + h2 19) / 4 := d2
           _ = 3 := by rw [h1_val_nineteen, h2_val_nineteen]; norm_num,
         calc (delta 19 8 3 : ℚ) = (6 * h1 19 - h2 19) / 4 := d3
           _ = 0 := by rw [h1_val_nineteen, h2_val_nineteen]; norm_num⟩

/-- ВИТРИНА p = 23: Th.3-вектор δ₈ = (2, 1, 1, −1). -/
theorem delta_eight_twentythree :
    (delta 23 8 0 : ℚ) = 2 ∧ (delta 23 8 1 : ℚ) = 1 ∧
      (delta 23 8 2 : ℚ) = 1 ∧ (delta 23 8 3 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3⟩ := delta_eight_th3 23 berndt_b8_twentythree (by norm_num)
  exact ⟨calc (delta 23 8 0 : ℚ) = h1 23 - h2 23 / 4 := d0
           _ = 2 := by rw [h1_val_twentythree, h2_val_twentythree]; norm_num,
         calc (delta 23 8 1 : ℚ) = h2 23 / 4 := d1
           _ = 1 := by rw [h2_val_twentythree]; norm_num,
         calc (delta 23 8 2 : ℚ) = h2 23 / 4 := d2
           _ = 1 := by rw [h2_val_twentythree]; norm_num,
         calc (delta 23 8 3 : ℚ) = -(h2 23 / 4) := d3
           _ = -1 := by rw [h2_val_twentythree]; norm_num⟩

/-- ВИТРИНА p = 31: Th.3-вектор δ₈ = (1, 2, 2, −2). -/
theorem delta_eight_thirtyone :
    (delta 31 8 0 : ℚ) = 1 ∧ (delta 31 8 1 : ℚ) = 2 ∧
      (delta 31 8 2 : ℚ) = 2 ∧ (delta 31 8 3 : ℚ) = -2 := by
  obtain ⟨d0, d1, d2, d3⟩ := delta_eight_th3 31 berndt_b8_thirtyone (by norm_num)
  exact ⟨calc (delta 31 8 0 : ℚ) = h1 31 - h2 31 / 4 := d0
           _ = 1 := by rw [h1_val_thirtyone, h2_val_thirtyone]; norm_num,
         calc (delta 31 8 1 : ℚ) = h2 31 / 4 := d1
           _ = 2 := by rw [h2_val_thirtyone]; norm_num,
         calc (delta 31 8 2 : ℚ) = h2 31 / 4 := d2
           _ = 2 := by rw [h2_val_thirtyone]; norm_num,
         calc (delta 31 8 3 : ℚ) = -(h2 31 / 4) := d3
           _ = -2 := by rw [h2_val_thirtyone]; norm_num⟩

-- ------ независимая сверка ядром (decide) ----------------------------------

/-- Ядро Lean, p = 7: δ₈ = (0, 1, 1, −1). -/
theorem delta_eight_seven_core :
    (delta 7 8 0 : ℚ) = 0 ∧ (delta 7 8 1 : ℚ) = 1 ∧
      (delta 7 8 2 : ℚ) = 1 ∧ (delta 7 8 3 : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 7 8 0 = 0 by decide)
  · exact_mod_cast (show delta 7 8 1 = 1 by decide)
  · exact_mod_cast (show delta 7 8 2 = 1 by decide)
  · exact_mod_cast (show delta 7 8 3 = -1 by decide)

/-- Ядро Lean, p = 11: δ₈ = (1, −1, 2, 1). -/
theorem delta_eight_eleven_core :
    (delta 11 8 0 : ℚ) = 1 ∧ (delta 11 8 1 : ℚ) = -1 ∧
      (delta 11 8 2 : ℚ) = 2 ∧ (delta 11 8 3 : ℚ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 11 8 0 = 1 by decide)
  · exact_mod_cast (show delta 11 8 1 = -1 by decide)
  · exact_mod_cast (show delta 11 8 2 = 2 by decide)
  · exact_mod_cast (show delta 11 8 3 = 1 by decide)

/-- Ядро Lean, p = 19: δ₈ = (0, 0, 3, 0). -/
theorem delta_eight_nineteen_core :
    (delta 19 8 0 : ℚ) = 0 ∧ (delta 19 8 1 : ℚ) = 0 ∧
      (delta 19 8 2 : ℚ) = 3 ∧ (delta 19 8 3 : ℚ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 19 8 0 = 0 by decide)
  · exact_mod_cast (show delta 19 8 1 = 0 by decide)
  · exact_mod_cast (show delta 19 8 2 = 3 by decide)
  · exact_mod_cast (show delta 19 8 3 = 0 by decide)

/-- Ядро Lean, p = 23: δ₈ = (2, 1, 1, −1). -/
theorem delta_eight_twentythree_core :
    (delta 23 8 0 : ℚ) = 2 ∧ (delta 23 8 1 : ℚ) = 1 ∧
      (delta 23 8 2 : ℚ) = 1 ∧ (delta 23 8 3 : ℚ) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 23 8 0 = 2 by decide)
  · exact_mod_cast (show delta 23 8 1 = 1 by decide)
  · exact_mod_cast (show delta 23 8 2 = 1 by decide)
  · exact_mod_cast (show delta 23 8 3 = -1 by decide)

/-- Ядро Lean, p = 31: δ₈ = (1, 2, 2, −2). -/
theorem delta_eight_thirtyone_core :
    (delta 31 8 0 : ℚ) = 1 ∧ (delta 31 8 1 : ℚ) = 2 ∧
      (delta 31 8 2 : ℚ) = 2 ∧ (delta 31 8 3 : ℚ) = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show delta 31 8 0 = 1 by decide)
  · exact_mod_cast (show delta 31 8 1 = 2 by decide)
  · exact_mod_cast (show delta 31 8 2 = 2 by decide)
  · exact_mod_cast (show delta 31 8 3 = -2 by decide)

-- ------ следствия статьи для витрин ----------------------------------------

/-- ВИТРИНА p = 7: 4(n₁−n₆) = h(−14) = 4, n₀+n₁−n₆−n₇ = h(−7) = 1. -/
theorem th3_consequences_seven :
    4 * ((ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)) = 4 ∧
      ((ncount 7 8 0 : ℚ) + (ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)
        - (ncount 7 8 7 : ℚ)) = 1 := by
  obtain ⟨c1, c2⟩ := th3_consequences_of_b8 7 berndt_b8_seven (by norm_num)
  exact ⟨calc 4 * ((ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)) = h2 7 := c1
           _ = 4 := h2_val_seven,
         calc ((ncount 7 8 0 : ℚ) + (ncount 7 8 1 : ℚ) - (ncount 7 8 6 : ℚ)
              - (ncount 7 8 7 : ℚ)) = h1 7 := c2
           _ = 1 := h1_val_seven⟩

/-- Ядро Lean, p = 7: n₁ = 1, n₆ = 0, n₀ = 0, n₇ = 0. -/
theorem th3_consequences_seven_core :
    ncount 7 8 1 = 1 ∧ ncount 7 8 6 = 0 ∧ ncount 7 8 0 = 0 ∧ ncount 7 8 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- ВИТРИНА p = 23: 4(n₁−n₆) = h₂ = 4, n₀+n₁−n₆−n₇ = h₁ = 3. -/
theorem th3_consequences_twentythree :
    4 * ((ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)) = 4 ∧
      ((ncount 23 8 0 : ℚ) + (ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)
        - (ncount 23 8 7 : ℚ)) = 3 := by
  obtain ⟨c1, c2⟩ := th3_consequences_of_b8 23 berndt_b8_twentythree (by norm_num)
  exact ⟨calc 4 * ((ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)) = h2 23 := c1
           _ = 4 := h2_val_twentythree,
         calc ((ncount 23 8 0 : ℚ) + (ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)
              - (ncount 23 8 7 : ℚ)) = h1 23 := c2
           _ = 3 := h1_val_twentythree⟩

/-- ВИТРИНА p = 23: Σ(7−2k)δ_{8,k} = 21 = 7·h(−23) — из входа (ord_23(8) = 11). -/
theorem sum7_twentythree_of_b8 :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta 23 8 k : ℚ)) = 21 := by
  have h := sum7_of_b8 23 berndt_b8_twentythree (by norm_num)
    OctalUltimate.orderOf_8_twentythree
  rw [h1_val_twentythree] at h
  norm_num at h
  exact h

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms BerndtPilot2.delta_eight_h8
#print axioms BerndtPilot2.delta_eight_th3
#print axioms BerndtPilot2.th3_consequences_of_b8
#print axioms BerndtPilot2.delta_eight_seven
#print axioms BerndtPilot2.berndt_b8_nineteen

end BerndtPilot2
