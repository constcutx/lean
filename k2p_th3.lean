import octal_gamma_bridge
import berndt_pilot2

/-!
# k2p_th3.lean — K2P-TH3-LEAN: остаток Th.3 (δ-соотношения K2p) = ОДИН скаляр

Первый Lean-кирпич формализации **остатка Th.3** Гирстмейра
(arXiv:2510.07873v4, §3 «Octal digits»; ср. `ath/research/k2p_th3.md`).
Установка: `p ≡ 7 (mod 8)`, h₁ = h(−p), h₂ = h(−2p) = h(−8p); Th.3 утверждает

  `δ₀ = h₁ − h₂/4,   δ₁ = δ₂ = h₂/4,   δ₃ = −h₂/4`,
  где `δ_k = δ_{8,k} = Σ_{kp/8 < r ≤ (k+1)p/8} χ_p(r)`.

**Статус до этого файла** (см. `k2p_th3.md` §2, `octal_gamma_bridge.lean`):
структурный скелет Th.3, кирпичи P1 (γ₄ = h₁), P2 (γ₂ = h₁), MOVE
(δ₂ = δ₁, δ₃ = −δ₁) — уже БЕЗУСЛОВНЫ в Lean; `OctalGammaBridge.th3_delta_goal_iff`
показал, что весь профиль равносилен скаляру `δ₁ = h₂/4`. Но формулировка была
завязана на `GiriOctal.th3_delta_goal` и гипотезу `orderOf (8 : ZMod p) = (p−1)/2`.
Незакрытым остаётся сам скаляр (аналитический вход Берндта Th 7.1 / SUZ'95 Eq. (6)).

**Этот файл (0 sorry/axiom/admit):**

1. `δ0 … δ3` — именованные определения δ-координат Th.3 (в ℚ);
2. **главная (первая) лемма `th3_profile_iff_scalar`** — БЕЗ порядка ord и без
   Berndt-входа: полный δ-профиль Th.3 ⟺ ОДНО уравнение `δ₁ = c/4` (вся остальная
   симметрия — из доказанных P1/P2/MOVE: `δ₂ = δ₁`, `δ₃ = −δ₁`, `δ₀ + δ₁ = h₁`);
3. `Th3Remainder p := δ₁ p = h₂ p / 4` — именованный ОСТАТОК Th.3;
   мосты: `scalar_iff_delta_zero` (δ₀-форма), `scalar_iff_gamma_one` (γ₁-форма),
   `first_consequence_iff_scalar` (`4(n₁−n₆) = h₂` ⟺ скаляр),
   `th3_delta_goal_of_scalar`, `th3_remainder_iff_goal` (⟺ `GiriOctal.th3_delta_goal`);
4. витрины p = 7, 23, 31: h₁, h₂ (наши теоремы о числах классов), значения
   δ-вектора двумя путями — (а) из ОДНОГО скаляра через главную лемму,
   (б) ядром Lean (`decide`) независимо; плюс γ₁-форма остатка.
   Числа пересчитаны независимо питоном: `ath/research/k2p_th3_showcase_values.py`
   (см. `tables_out/k2p_th3_showcase_values.txt`).

**Честный остаток.** `Th3Remainder p` (скаляр δ₁ = h(−2p)/4, эквивалентно
γ₁ = h(−p) − h(−2p)/4) — аналитический барьер (Berndt76 Th 7.1 / SUZ'95 Eq. (6));
в этом файле он не доказан ни для одного p, но витрины подтверждают его числами ядра.
План снятия — `ath/research/k2p_th3_lean_report.md` §3.

Сборка (cwd = ath/lean):
  python3 m2_compile.py k2p_th3.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace K2pTh3

open GiriFreq

-- ============================================================
-- §0. ЧИСЛА КЛАССОВ h₁ = h(−p), h₂ = h(−2p)
-- ============================================================

/-- h₁(p) = h(−p) — число классов ℚ(√−p) (ℚ-форма `OctalClose.h1`,
безусловный конвейер `ParamFullClose.main_theorem`). -/
abbrev h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ := OctalClose.h1 p

/-- h₂(p) = h(−2p) = h(−8p) — число классов ℚ(√−2p) (ℚ-форма `OctalUltimate.h2K2`,
внутри — конвейер 🏆 `K2pFinal.main_theorem_K2p`: h₂ = −S2/(8p)). -/
abbrev h2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ := OctalUltimate.h2K2 p

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ δ-КООРДИНАТ Th.3 (b = 8, δ_{8,k} в ℚ)
-- ============================================================

/-- δ₀ = δ_{8,0} = Σ_{0 < r ≤ p/8} χ_p(r) (интервал (0, p/8]). -/
def δ0 (p : ℕ) [Fact p.Prime] : ℚ := (delta p 8 0 : ℚ)

/-- δ₁ = δ_{8,1} = Σ_{p/8 < r ≤ p/4} χ_p(r) — ОСТАТОЧНЫЙ скаляр Th.3. -/
def δ1 (p : ℕ) [Fact p.Prime] : ℚ := (delta p 8 1 : ℚ)

/-- δ₂ = δ_{8,2} = Σ_{p/4 < r ≤ 3p/8} χ_p(r). -/
def δ2 (p : ℕ) [Fact p.Prime] : ℚ := (delta p 8 2 : ℚ)

/-- δ₃ = δ_{8,3} = Σ_{3p/8 < r ≤ p/2} χ_p(r). -/
def δ3 (p : ℕ) [Fact p.Prime] : ℚ := (delta p 8 3 : ℚ)

@[simp] lemma δ0_eq (p : ℕ) [Fact p.Prime] : δ0 p = (delta p 8 0 : ℚ) := rfl
@[simp] lemma δ1_eq (p : ℕ) [Fact p.Prime] : δ1 p = (delta p 8 1 : ℚ) := rfl
@[simp] lemma δ2_eq (p : ℕ) [Fact p.Prime] : δ2 p = (delta p 8 2 : ℚ) := rfl
@[simp] lemma δ3_eq (p : ℕ) [Fact p.Prime] : δ3 p = (delta p 8 3 : ℚ) := rfl

-- ============================================================
-- §2. СТРУКТУРНЫЕ СООТНОШЕНИЯ (БЕЗУСЛОВНО, из доказанных кирпичей)
-- ============================================================

/-- **δ₃ = −δ₁** (MOVE-симметрия отражения, все `p ≡ 3 (mod 4)`) — БЕЗУСЛОВНО,
переэкспорт доказанной `OctalAdv2.delta8_three_eq_neg_one` в ℚ-координаты Th.3. -/
theorem delta_three_eq_neg_delta_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    δ3 p = -δ1 p := by
  have h := OctalAdv2.delta8_three_eq_neg_one p
  show (delta p 8 3 : ℚ) = -(delta p 8 1 : ℚ)
  exact_mod_cast h

/-- **δ₂ = δ₁** (`p ≡ 7 mod 8`) — БЕЗУСЛОВНО, переэкспорт `OctalAdv2.delta8_two_eq_one`. -/
theorem delta_two_eq_delta_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    δ2 p = δ1 p := by
  have h := OctalAdv2.delta8_two_eq_one p hp8
  show (delta p 8 2 : ℚ) = (delta p 8 1 : ℚ)
  exact_mod_cast h

/-- **δ₀ + δ₁ = h(−p)** (`p ≡ 7 mod 8`, `p ≥ 7`) — БЕЗУСЛОВНО (P2: γ_{8,2} = h₁),
переэкспорт `OctalGammaBridge.sum_delta8_two_7mod8`. -/
theorem delta_zero_add_delta_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    δ0 p + δ1 p = h1 p := by
  have h := OctalGammaBridge.sum_delta8_two_7mod8 p hp8 hp7
  show (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = OctalClose.h1 p
  exact h

/-- δ₀ = h(−p) − δ₁ (следствие P2) — БЕЗУСЛОВНО. -/
theorem delta_zero_eq_h1_sub_delta_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    δ0 p = h1 p - δ1 p := by
  have h := delta_zero_add_delta_one p hp8 hp7
  linarith

/-- **Σδ = δ₀+δ₁+δ₂+δ₃ = h(−p)** (`p ≡ 7 mod 8`, `p ≥ 7`) — следствие P1/P2/MOVE
(ноль-момент профиля Th.3). -/
theorem delta_sum_four (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    δ0 p + δ1 p + δ2 p + δ3 p = h1 p := by
  have h01 := delta_zero_add_delta_one p hp8 hp7
  have h21 := delta_two_eq_delta_one p hp8
  have h31 := delta_three_eq_neg_delta_one p
  linarith

-- ============================================================
-- §3. ГЛАВНАЯ ЛЕММА: ПРОФИЛЬ Th.3 ⟺ ОДИН СКАЛЯР
-- ============================================================

/-- **ОСТАТОК Th.3** — единственный скаляр: `δ₁ = h(−2p)/4`
(эквивалентно γ₁ = h₁ − h₂/4 и δ₀ = h₁ − h₂/4, см. мосты ниже).
Аналитический барьер (Berndt76 Th 7.1 / SUZ'95 Eq. (6)); всё остальное в Th.3
уже закрыто кирпичами P1/P2/MOVE. -/
def Th3Remainder (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  δ1 p = h2 p / 4

/-- **ГЛАВНАЯ (ПЕРВАЯ) ЛЕММА k2p_th3**: полный δ-профиль Th.3
`(h₁−c/4, c/4, c/4, −c/4)` равносилен РОВНО ОДНОМУ уравнению `δ₁ = c/4`.

Обратная импликация — вся структура Th.3 из доказанных кирпичей:
`δ₀ = h₁ − δ₁` (P2), `δ₂ = δ₁` (MOVE), `δ₃ = −δ₁` (MOVE). Ни `orderOf (8 : ZMod p)`,
ни Berndt-вход не нужны: аналитическим остаётся только сам скаляр. -/
theorem th3_profile_iff_scalar (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) (c : ℚ) :
    (δ0 p = h1 p - c / 4 ∧ δ1 p = c / 4 ∧ δ2 p = c / 4 ∧ δ3 p = -(c / 4))
      ↔ δ1 p = c / 4 := by
  have h01 : δ0 p + δ1 p = h1 p := delta_zero_add_delta_one p hp8 hp7
  have h21 : δ2 p = δ1 p := delta_two_eq_delta_one p hp8
  have h31 : δ3 p = -δ1 p := delta_three_eq_neg_delta_one p
  constructor
  · intro hprof
    exact hprof.2.1
  · intro hd1
    refine ⟨?_, hd1, ?_, ?_⟩
    · linarith
    · rw [h21, hd1]
    · rw [h31, hd1]

/-- Из `Th3Remainder` — полный δ-профиль Th.3 (c = h₂, наши числа классов). -/
theorem th3_profile_of_remainder (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) (h : Th3Remainder p) :
    δ0 p = h1 p - h2 p / 4 ∧ δ1 p = h2 p / 4 ∧ δ2 p = h2 p / 4
      ∧ δ3 p = -(h2 p / 4) :=
  (th3_profile_iff_scalar p hp8 hp7 (h2 p)).mpr h

/-- **Остаток в δ₀-форме** (R3 из отчёта): `δ₁ = c/4 ⟺ δ₀ = h₁ − c/4` — БЕЗУСЛОВНО. -/
theorem scalar_iff_delta_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) (c : ℚ) :
    δ1 p = c / 4 ↔ δ0 p = h1 p - c / 4 := by
  have h01 := delta_zero_add_delta_one p hp8 hp7
  constructor <;> intro h <;> linarith

/-- **Остаток в γ₁-форме** (R2 из отчёта): `δ₁ = c/4 ⟺ γ_{8,1} = h₁ − c/4` —
БЕЗУСЛОВНО (телескоп + P2 `γ_{8,2} = h₁`). -/
theorem scalar_iff_gamma_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) (c : ℚ) :
    δ1 p = c / 4 ↔ (gamma p 8 1 : ℚ) = h1 p - c / 4 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hP2 : (gamma p 8 2 : ℚ) = h1 p :=
    OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7
  have hd1 : δ1 p = h1 p - (gamma p 8 1 : ℚ) := by
    show (delta p 8 1 : ℚ) = h1 p - (gamma p 8 1 : ℚ)
    rw [BerndtPilot2.delta_eight_cast p hp2 (k := 1) (by norm_num), hP2]
  constructor
  · intro h
    linarith
  · intro h
    rw [hd1]
    linarith

/-- **`4(n₁−n₆) = c` ⟺ скаляр `δ₁ = c/4`** — первое следствие Th.3 равносильно
остатку (вторая половина следствий безусловна — `th3_consequence_second`). -/
theorem first_consequence_iff_scalar (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) (c : ℚ) :
    4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = c ↔ δ1 p = c / 4 := by
  have hiff := OctalGammaBridge.th3_consequences_iff_delta_one p hp8 hp7 c
  have h2nd := OctalGammaBridge.th3_consequence_second p hp8 hp7
  constructor
  · intro h
    exact hiff.mp ⟨h, h2nd⟩
  · intro h
    exact (hiff.mpr h).1

/-- Из скаляра — прежняя def-цель `GiriOctal.th3_delta_goal` (без гипотезы `orderOf`). -/
theorem th3_delta_goal_of_scalar (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) (c : ℚ) (hc : δ1 p = c / 4) :
    GiriOctal.th3_delta_goal p (h1 p) c := by
  intro _ _
  exact (th3_profile_iff_scalar p hp8 hp7 c).mpr hc

/-- **Остаток ⟺ def-цель Th.3** (при `ord_p(8) = (p−1)/2` — гипотезе статьи). -/
theorem th3_remainder_iff_goal (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    Th3Remainder p ↔ GiriOctal.th3_delta_goal p (h1 p) (h2 p) := by
  constructor
  · intro h
    exact th3_delta_goal_of_scalar p hp8 hp7 (h2 p) h
  · intro hgoal
    show δ1 p = h2 p / 4
    exact (hgoal hp8 hord).2.1

-- ============================================================
-- §4. ВИТРИНЫ p = 7, 23, 31 (числа пересчитаны питоном:
--     ath/research/k2p_th3_showcase_values.py)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩

-- ------ числа классов ------------------------------------------------------

/-- h(−7) = 1. -/
theorem h1_seven : h1 7 = 1 := OctalClose.h1_seven

/-- h(−23) = 3. -/
theorem h1_twentythree : h1 23 = 3 := OctalUltimate.h1_twentythree

/-- h(−31) = 3. -/
theorem h1_thirtyone : h1 31 = 3 := OctalClose.h1_thirtyone

/-- h(−14) = h(−56) = 4 (= −S2/56, S2 = −224). -/
theorem h2_seven : h2 7 = 4 := BerndtPilot2.h2_val_seven

/-- h(−46) = h(−184) = 4 (= −S2/184, S2 = −736). -/
theorem h2_twentythree : h2 23 = 4 := BerndtPilot2.h2_val_twentythree

/-- h(−62) = h(−248) = 8 (= −S2/248, S2 = −1984). -/
theorem h2_thirtyone : h2 31 = 8 := BerndtPilot2.h2_val_thirtyone

-- ------ скаляр δ₁ (ядро Lean) и остаток ------------------------------------

/-- Ядро Lean: δ₁(7) = 1. -/
theorem delta1_seven : δ1 7 = 1 := by
  show (delta 7 8 1 : ℚ) = 1
  exact_mod_cast (show delta 7 8 1 = (1 : ℤ) by decide)

/-- Ядро Lean: δ₁(23) = 1. -/
theorem delta1_twentythree : δ1 23 = 1 := by
  show (delta 23 8 1 : ℚ) = 1
  exact_mod_cast (show delta 23 8 1 = (1 : ℤ) by decide)

/-- Ядро Lean: δ₁(31) = 2. -/
theorem delta1_thirtyone : δ1 31 = 2 := by
  show (delta 31 8 1 : ℚ) = 2
  exact_mod_cast (show delta 31 8 1 = (2 : ℤ) by decide)

/-- ОСТАТОК для p = 7: δ₁ = h(−14)/4 = 1. -/
theorem remainder_seven : Th3Remainder 7 := by
  show δ1 7 = h2 7 / 4
  rw [delta1_seven, h2_seven]
  norm_num

/-- ОСТАТОК для p = 23: δ₁ = h(−46)/4 = 1. -/
theorem remainder_twentythree : Th3Remainder 23 := by
  show δ1 23 = h2 23 / 4
  rw [delta1_twentythree, h2_twentythree]
  norm_num

/-- ОСТАТОК для p = 31: δ₁ = h(−62)/4 = 2. -/
theorem remainder_thirtyone : Th3Remainder 31 := by
  show δ1 31 = h2 31 / 4
  rw [delta1_thirtyone, h2_thirtyone]
  norm_num

-- ------ полный профиль Th.3 ИЗ ОДНОГО СКАЛЯРА (главная лемма) -------------

/-- ВИТРИНА p = 7: δ₈ = (0, 1, 1, −1) — из ОДНОГО скаляра `remainder_seven`
через главную лемму `th3_profile_of_remainder`. -/
theorem th3_profile_seven :
    δ0 7 = 0 ∧ δ1 7 = 1 ∧ δ2 7 = 1 ∧ δ3 7 = -1 := by
  obtain ⟨q0, q1, q2, q3⟩ :=
    th3_profile_of_remainder 7 (by norm_num) (by norm_num) remainder_seven
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0, h1_seven, h2_seven]; norm_num
  · rw [q1, h2_seven]; norm_num
  · rw [q2, h2_seven]; norm_num
  · rw [q3, h2_seven]; norm_num

/-- ВИТРИНА p = 23: δ₈ = (2, 1, 1, −1) — из одного скаляра. -/
theorem th3_profile_twentythree :
    δ0 23 = 2 ∧ δ1 23 = 1 ∧ δ2 23 = 1 ∧ δ3 23 = -1 := by
  obtain ⟨q0, q1, q2, q3⟩ :=
    th3_profile_of_remainder 23 (by norm_num) (by norm_num) remainder_twentythree
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0, h1_twentythree, h2_twentythree]; norm_num
  · rw [q1, h2_twentythree]; norm_num
  · rw [q2, h2_twentythree]; norm_num
  · rw [q3, h2_twentythree]; norm_num

/-- ВИТРИНА p = 31: δ₈ = (1, 2, 2, −2) — из одного скаляра. -/
theorem th3_profile_thirtyone :
    δ0 31 = 1 ∧ δ1 31 = 2 ∧ δ2 31 = 2 ∧ δ3 31 = -2 := by
  obtain ⟨q0, q1, q2, q3⟩ :=
    th3_profile_of_remainder 31 (by norm_num) (by norm_num) remainder_thirtyone
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0, h1_thirtyone, h2_thirtyone]; norm_num
  · rw [q1, h2_thirtyone]; norm_num
  · rw [q2, h2_thirtyone]; norm_num
  · rw [q3, h2_thirtyone]; norm_num

-- ------ независимая сверка ядром Lean (`decide`) ---------------------------

/-- Ядро Lean, p = 7: δ₈ = (0, 1, 1, −1). -/
theorem th3_profile_seven_core :
    δ0 7 = 0 ∧ δ1 7 = 1 ∧ δ2 7 = 1 ∧ δ3 7 = -1 := by
  refine ⟨?_, delta1_seven, ?_, ?_⟩
  · show (delta 7 8 0 : ℚ) = 0
    exact_mod_cast (show delta 7 8 0 = (0 : ℤ) by decide)
  · show (delta 7 8 2 : ℚ) = 1
    exact_mod_cast (show delta 7 8 2 = (1 : ℤ) by decide)
  · show (delta 7 8 3 : ℚ) = -1
    exact_mod_cast (show delta 7 8 3 = (-1 : ℤ) by decide)

/-- Ядро Lean, p = 23: δ₈ = (2, 1, 1, −1). -/
theorem th3_profile_twentythree_core :
    δ0 23 = 2 ∧ δ1 23 = 1 ∧ δ2 23 = 1 ∧ δ3 23 = -1 := by
  refine ⟨?_, delta1_twentythree, ?_, ?_⟩
  · show (delta 23 8 0 : ℚ) = 2
    exact_mod_cast (show delta 23 8 0 = (2 : ℤ) by decide)
  · show (delta 23 8 2 : ℚ) = 1
    exact_mod_cast (show delta 23 8 2 = (1 : ℤ) by decide)
  · show (delta 23 8 3 : ℚ) = -1
    exact_mod_cast (show delta 23 8 3 = (-1 : ℤ) by decide)

/-- Ядро Lean, p = 31: δ₈ = (1, 2, 2, −2). -/
theorem th3_profile_thirtyone_core :
    δ0 31 = 1 ∧ δ1 31 = 2 ∧ δ2 31 = 2 ∧ δ3 31 = -2 := by
  refine ⟨?_, delta1_thirtyone, ?_, ?_⟩
  · show (delta 31 8 0 : ℚ) = 1
    exact_mod_cast (show delta 31 8 0 = (1 : ℤ) by decide)
  · show (delta 31 8 2 : ℚ) = 2
    exact_mod_cast (show delta 31 8 2 = (2 : ℤ) by decide)
  · show (delta 31 8 3 : ℚ) = -2
    exact_mod_cast (show delta 31 8 3 = (-2 : ℤ) by decide)

-- ------ γ₁-форма остатка (R2) в витринах -----------------------------------

/-- Ядро Lean, p = 7: γ_{8,1} = 0. -/
theorem gamma1_seven : (gamma 7 8 1 : ℚ) = 0 :=
  by exact_mod_cast (show gamma 7 8 1 = (0 : ℤ) by decide)

/-- Остаток в γ₁-форме, p = 7: γ_{8,1} = h(−7) − h(−14)/4 = 0 (из скаляра). -/
theorem gamma1_seven_via_scalar : (gamma 7 8 1 : ℚ) = h1 7 - h2 7 / 4 := by
  have h := (scalar_iff_gamma_one 7 (by norm_num) (by norm_num) (h2 7)).mp remainder_seven
  simpa [h1_seven, h2_seven] using h

/-- Остаток в γ₁-форме, p = 23: γ_{8,1} = 2 (из скаляра). -/
theorem gamma1_twentythree_via_scalar :
    (gamma 23 8 1 : ℚ) = h1 23 - h2 23 / 4 := by
  have h := (scalar_iff_gamma_one 23 (by norm_num) (by norm_num) (h2 23)).mp
    remainder_twentythree
  simpa [h1_twentythree, h2_twentythree] using h

/-- Остаток в γ₁-форме, p = 31: γ_{8,1} = 1 (из скаляра). -/
theorem gamma1_thirtyone_via_scalar : (gamma 31 8 1 : ℚ) = h1 31 - h2 31 / 4 := by
  have h := (scalar_iff_gamma_one 31 (by norm_num) (by norm_num) (h2 31)).mp
    remainder_thirtyone
  simpa [h1_thirtyone, h2_thirtyone] using h

-- ------ суммарный δ-момент в витринах (Σδ = h₁) ----------------------------

/-- ВИТРИНА p = 23: δ₀+δ₁+δ₂+δ₃ = 3 = h(−23) (ноль-момент профиля). -/
theorem delta_sum_four_twentythree :
    δ0 23 + δ1 23 + δ2 23 + δ3 23 = 3 := by
  rw [delta_sum_four 23 (by norm_num) (by norm_num), h1_twentythree]

/-- ВИТРИНА p = 23: полная def-цель `GiriOctal.th3_delta_goal` — из ОДНОГО скаляра
(ср. маршрут через полный вход Берндта `berndt_b8_twentythree`+`th3_delta_goal_of_b8`,
`berndt_pilot2.lean` §5–6). -/
theorem th3_goal_twentythree_of_scalar :
    GiriOctal.th3_delta_goal 23 (h1 23) (h2 23) :=
  th3_delta_goal_of_scalar 23 (by norm_num) (by norm_num) (h2 23) remainder_twentythree

/-- ВИТРИНА p = 23: первое следствие Th.3 `4(n₁−n₆) = h(−46) = 4` — из скаляра
через `first_consequence_iff_scalar`. -/
theorem first_consequence_twentythree :
    4 * ((ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)) = 4 := by
  have h := (first_consequence_iff_scalar 23 (by norm_num) (by norm_num) (h2 23)).mpr
    remainder_twentythree
  rw [h2_twentythree] at h
  exact h

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms K2pTh3.delta_three_eq_neg_delta_one
#print axioms K2pTh3.delta_two_eq_delta_one
#print axioms K2pTh3.delta_zero_add_delta_one
#print axioms K2pTh3.th3_profile_iff_scalar
#print axioms K2pTh3.th3_profile_of_remainder
#print axioms K2pTh3.scalar_iff_gamma_one
#print axioms K2pTh3.first_consequence_iff_scalar
#print axioms K2pTh3.th3_delta_goal_of_scalar
#print axioms K2pTh3.th3_profile_twentythree
#print axioms K2pTh3.th3_profile_thirtyone_core
#print axioms K2pTh3.gamma1_twentythree_via_scalar
#print axioms K2pTh3.th3_goal_twentythree_of_scalar
#print axioms K2pTh3.first_consequence_twentythree

end K2pTh3
