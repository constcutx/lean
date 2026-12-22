import berndt_pilot8

/-!
# berndt_pilot9.lean — BERNDT-LEAN-9: кирпич №9 — РАСШИРЕНИЕ E-БЛОК-ИНСТАНСОВ
на новые простые (p = 11, 19, 23, 31) + безусловные δ-витрины

**Девятый Lean-кирпич формализации интервальных сумм Лежандра по Берндту**
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304; интервалы k/8 — гл. 7, h/10 — гл. 8). Продолжение
`berndt_pilot8.lean` (интеграция).

## Роль кирпича (план из отчёта BERNDT-8 §6)

Отчёт BERNDT-8 §6 называл следующий шаг: «кирпич 6/формализация (B1) … либо
**наращивание численных E-блок-инстансов** (`EblockB1_*` для новых p) — это
автоматически расширит витрины §2 на новые простые». Аналитическое ядро (B1)
(research-grade: character analogues of Poisson summation + Washington/Hasse)
в одну сессию не формализуется, поэтому кирпич 9 сделан по второму маршруту:

1. **E-блок-инстансы для p = 11, 19, 23, 31** — все три базы (b = 5, 8, 10),
   12 новых инстансов `EblockB1_b5/b8/b10` (ядро Lean, `decide` по γ + числовые
   B-числа; для p = 23 — новое число классов h(−5·23) = h(−115) = 2);
2. **полный конвейер** E-блок ⇒ `BerndtTh81_b10` / `BerndtTh71_b8` для этих p
   (для p = 23 вход `BerndtTh81_b10` впервые; для 11, 19, 31 — второй маршрут);
3. **витрины**: def-цели `GiriOctal` (все применимые профили ветвей), суммы
   `Σ(9−2k)δ = 9h₁ / 11h₁`, следствия Th.3 для p = 23, **безусловные δ-векторы**
   b = 10 для p = 11, 19, 23, 31 (телескоп γ без гипотез о порядке!),
   Th.3-вектор p = 23;
4. **универсальная упаковка** `main_goals_of_Eblock` (оба главных входа из E-блока).

## Честный статус

* E-блок (B1) для ОБЩЕГО p по-прежнему не доказан: всё новое безусловно
  ТОЛЬКО для конкретных p = 11, 19, 23, 31 (инстансы — ядро Lean), а теорема
  для общего p остаётся условной ровно на `EblockB1_*` (это единственный
  содержательный вход, как и в кирпичах 7–8).
* Численная независимая сверка: `ath/research/berndt_b9_check.py` — 24 проверки
  E-блока (4 простых × 6 точек), 0 расхождений; сверены также h(−p), h(−2p),
  h(−5p) перебором приведённых форм.
* def-цели `GiriOctal` доказаны как импликации; там, где гипотеза о порядке
  ложна (например, ord₁₁(10) = 2 ≠ 5), витрина честно помечена «профиль, не
  ветвь» — содержательная часть условна, а утверждение истинно вакуумно.
* 0 sorry / axiom / admit / native_decide / unsafe.

Сборка (cwd = ath/lean):
  python3 m2_compile.py berndt_pilot9.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 60000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace BerndtPilot9

open GiriFreq

-- ============================================================
-- §0. УНИВЕРСАЛЬНАЯ УПАКОВКА: ОБА ГЛАВНЫХ ВХОДА ИЗ E-БЛОКА
-- ============================================================

/-- **Оба главных входа из E-блока (B1):** конъюнкция `BerndtTh81_b10` и
`BerndtTh71_b8` из трёх инстансов E-блока баз 5, 8, 10. Прямая упаковка
`BerndtPilot7.BerndtTh81_b10_of_Eblock` и `BerndtPilot7.BerndtTh71_b8_of_Eblock`
(в кирпиче 7 эти две теоремы были отдельными). -/
theorem main_goals_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h5 : BerndtPilot7.EblockB1_b5 p) (h8 : BerndtPilot7.EblockB1_b8 p)
    (h10 : BerndtPilot7.EblockB1_b10 p) :
    BerndtPilot3.BerndtTh81_b10 p ∧ BerndtPilot2.BerndtTh71_b8 p :=
  ⟨BerndtPilot7.BerndtTh81_b10_of_Eblock p hp7 h5 h10,
    BerndtPilot7.BerndtTh71_b8_of_Eblock p hp7 h8⟩

section Showcases

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩

-- ============================================================
-- §1. ЧИСЛОВЫЕ ВХОДЫ: h(−115) = 2, B-числа и значения χ новых простых
-- ============================================================

set_option maxRecDepth 60000 in
/-- `S5(23) = Σ_{a<115} χ_{−115}(a)·a = −230` (ядро Lean). -/
theorem ssum_chi5p_twentythree :
    (∑ i ∈ Finset.range (5 * 23), K5pGround.chi5p 23 (i : ℤ) * (i : ℤ)) = -230 := by
  decide

/-- **НОВОЕ число классов: `h(−5p) = h(−115) = 2`** (мост 🏆 `K5pFinal.main_theorem_K5p`
+ `decide`-сумма; ср. `h5_val_sixtyseven` кирпича 3, где S5(67) = −6030). -/
theorem h2_twentythree : OctalClose.h2 23 = 2 := by
  show ((NumberField.classNumber (K5pGround.K5P 23) : ℕ) : ℚ) = 2
  have hC : (NumberField.classNumber (K5pGround.K5P 23) : ℂ) = 2 := by
    rw [K5pFinal.main_theorem_K5p (p := 23)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 23 (by norm_num)]
    have hS : (∑ i ∈ Finset.range (5 * 23),
        K5pGround.chi5p 23 (i : ℤ) * (i : ℤ) : ℤ) = -230 := by decide
    rw [hS]
    norm_num
  exact_mod_cast hC

/-- Алиас `h₅(23) = 2` в координатах кирпича 3 (`h5` = `OctalClose.h2`). -/
theorem h5_val_twentythree : BerndtPilot3.h5 23 = 2 := h2_twentythree

/-- Алиас `h₁(23) = 3` в координатах кирпича 3 (из `OctalUltimate.h1_twentythree`). -/
theorem h1_val_twentythree : BerndtPilot3.h1 23 = 3 := BerndtPilot2.h1_val_twentythree

/-- Алиас \`h₁(23) = 3\` с головой \`OctalClose.h1\` (формы \`Bchi_eq_neg_h1\` кирпича 7). -/
theorem h1_val_twentythree_cl : OctalClose.h1 23 = 3 := h1_val_twentythree

-- ------ B-числа p = 11, 23 (p = 19, 31 уже есть в кирпиче 4) ------------------

/-- ВИТРИНА `B_{χψ₅}(11) = −h₅(11) = −4` (мост кирпича 4 + h(−55) = 4). -/
theorem BchiPsi5_eleven : BerndtPilot4.BchiPsi5 11 = -4 := by
  rw [BerndtPilot4.BchiPsi_five_eq_neg_h2 11, OctalClose.h2_eleven]
  norm_num

/-- ВИТРИНА `B_{χψ₅}(23) = −h₅(23) = −2` (мост кирпича 4 + новое h(−115) = 2). -/
theorem BchiPsi5_twentythree : BerndtPilot4.BchiPsi5 23 = -2 := by
  rw [BerndtPilot4.BchiPsi_five_eq_neg_h2 23, h2_twentythree]
  norm_num

/-- ВИТРИНА `B_{χψ₈}(11) = −h₂(11) = −2` (мост кирпича 4 + h(−88) = 2). -/
theorem BchiPsi8_eleven : BerndtPilot4.BchiPsi8 11 = -2 := by
  rw [BerndtPilot4.BchiPsi_eight_eq_neg_h2 11, BerndtPilot2.h2_val_eleven]
  norm_num

/-- ВИТРИНА `B_{χψ₈}(23) = −h₂(23) = −4` (мост кирпича 4 + h(−184) = 4). -/
theorem BchiPsi8_twentythree : BerndtPilot4.BchiPsi8 23 = -4 := by
  rw [BerndtPilot4.BchiPsi_eight_eq_neg_h2 23, BerndtPilot2.h2_val_twentythree]
  norm_num

-- ------ B_{χψ₀} баз 10 (новые точки) -----------------------------------------

/-- ВИТРИНА `B_{χψ₀^{(10)}}(11) = (1−χ(2))(1−χ(5))·B_χ = 0` (χ(5) = 1). -/
theorem BchiPsi10_zero_eleven : BerndtPilot5.BchiPsi10_zero 11 = 0 := by
  rw [BerndtPilot5.BchiPsi10_zero_eq 11 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven,
    BerndtPilot7.chiP_eq_chi_cast 11 2, BerndtPilot7.chiP_eq_chi_cast 11 5,
    (show ((chi 11 2 : ℤ) : ℂ) = -1 by rw [show chi 11 2 = -1 by decide]; norm_num),
    (show ((chi 11 5 : ℤ) : ℂ) = 1 by rw [show chi 11 5 = 1 by decide]; norm_num)]
  norm_num

/-- ВИТРИНА `B_{χψ₀^{(10)}}(23) = 0` (χ(2) = 1). -/
theorem BchiPsi10_zero_twentythree : BerndtPilot5.BchiPsi10_zero 23 = 0 := by
  rw [BerndtPilot5.BchiPsi10_zero_eq 23 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl,
    BerndtPilot7.chiP_eq_chi_cast 23 2, BerndtPilot7.chiP_eq_chi_cast 23 5,
    (show ((chi 23 2 : ℤ) : ℂ) = 1 by rw [show chi 23 2 = 1 by decide]; norm_num),
    (show ((chi 23 5 : ℤ) : ℂ) = -1 by rw [show chi 23 5 = -1 by decide]; norm_num)]
  norm_num

/-- ВИТРИНА `B_{χψ₀^{(10)}}(31) = 0` (χ(2) = χ(5) = 1). -/
theorem BchiPsi10_zero_thirtyone : BerndtPilot5.BchiPsi10_zero 31 = 0 := by
  rw [BerndtPilot5.BchiPsi10_zero_eq 31 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone,
    BerndtPilot7.chiP_eq_chi_cast 31 2, BerndtPilot7.chiP_eq_chi_cast 31 5,
    (show ((chi 31 2 : ℤ) : ℂ) = 1 by rw [show chi 31 2 = 1 by decide]; norm_num),
    (show ((chi 31 5 : ℤ) : ℂ) = 1 by rw [show chi 31 5 = 1 by decide]; norm_num)]
  norm_num

/-- ВИТРИНА `B_{χψ₅^{(10)}}(11) = (1+χ(2))·B_{χψ₅} = 0` (χ(2) = −1). -/
theorem BchiPsi10_five_eleven : BerndtPilot5.BchiPsi10_five 11 = 0 := by
  rw [BerndtPilot5.BchiPsi10_five_eq 11 (by norm_num), BchiPsi5_eleven,
    BerndtPilot7.chiP_eq_chi_cast 11 2,
    (show ((chi 11 2 : ℤ) : ℂ) = -1 by rw [show chi 11 2 = -1 by decide]; norm_num),
    BerndtPilot5.chiP_five_two]
  norm_num

/-- ВИТРИНА `B_{χψ₅^{(10)}}(23) = (1+χ(2))·B_{χψ₅} = 2·(−2) = −4`. -/
theorem BchiPsi10_five_twentythree : BerndtPilot5.BchiPsi10_five 23 = -4 := by
  rw [BerndtPilot5.BchiPsi10_five_eq 23 (by norm_num), BchiPsi5_twentythree,
    BerndtPilot7.chiP_eq_chi_cast 23 2,
    (show ((chi 23 2 : ℤ) : ℂ) = 1 by rw [show chi 23 2 = 1 by decide]; norm_num),
    BerndtPilot5.chiP_five_two]
  norm_num

-- ------ значения χ новых простых (ℂ-форма; всё ядром) -------------------------

theorem chi_eleven_two : ((chi 11 2 : ℤ) : ℂ) = -1 := by
  rw [show chi 11 2 = -1 by decide]; norm_num
theorem chi_eleven_five : ((chi 11 5 : ℤ) : ℂ) = 1 := by
  rw [show chi 11 5 = 1 by decide]; norm_num
theorem chi_eleven_eight : ((chi 11 8 : ℤ) : ℂ) = -1 := by
  rw [show chi 11 8 = -1 by decide]; norm_num
theorem chi_eleven_ten : ((chi 11 10 : ℤ) : ℂ) = -1 := by
  rw [show chi 11 10 = -1 by decide]; norm_num

theorem chi_nineteen_two : ((chi 19 2 : ℤ) : ℂ) = -1 := by
  rw [show chi 19 2 = -1 by decide]; norm_num
theorem chi_nineteen_five : ((chi 19 5 : ℤ) : ℂ) = 1 := by
  rw [show chi 19 5 = 1 by decide]; norm_num
theorem chi_nineteen_eight : ((chi 19 8 : ℤ) : ℂ) = -1 := by
  rw [show chi 19 8 = -1 by decide]; norm_num
theorem chi_nineteen_ten : ((chi 19 10 : ℤ) : ℂ) = -1 := by
  rw [show chi 19 10 = -1 by decide]; norm_num

theorem chi_twentythree_two : ((chi 23 2 : ℤ) : ℂ) = 1 := by
  rw [show chi 23 2 = 1 by decide]; norm_num
theorem chi_twentythree_five : ((chi 23 5 : ℤ) : ℂ) = -1 := by
  rw [show chi 23 5 = -1 by decide]; norm_num
theorem chi_twentythree_eight : ((chi 23 8 : ℤ) : ℂ) = 1 := by
  rw [show chi 23 8 = 1 by decide]; norm_num
theorem chi_twentythree_ten : ((chi 23 10 : ℤ) : ℂ) = -1 := by
  rw [show chi 23 10 = -1 by decide]; norm_num

theorem chi_thirtyone_two : ((chi 31 2 : ℤ) : ℂ) = 1 := by
  rw [show chi 31 2 = 1 by decide]; norm_num
theorem chi_thirtyone_five : ((chi 31 5 : ℤ) : ℂ) = 1 := by
  rw [show chi 31 5 = 1 by decide]; norm_num
theorem chi_thirtyone_eight : ((chi 31 8 : ℤ) : ℂ) = 1 := by
  rw [show chi 31 8 = 1 by decide]; norm_num
theorem chi_thirtyone_ten : ((chi 31 10 : ℤ) : ℂ) = 1 := by
  rw [show chi 31 10 = 1 by decide]; norm_num

-- ------ значения χ в ℚ-форме (для δ-витрин §4) --------------------------------

theorem chi_eleven_two_q : (chi 11 2 : ℚ) = -1 := by
  rw [show chi 11 2 = -1 by decide]; norm_num
theorem chi_eleven_five_q : (chi 11 5 : ℚ) = 1 := by
  rw [show chi 11 5 = 1 by decide]; norm_num
theorem chi_eleven_ten_q : (chi 11 10 : ℚ) = -1 := by
  rw [show chi 11 10 = -1 by decide]; norm_num

theorem chi_nineteen_two_q : (chi 19 2 : ℚ) = -1 := by
  rw [show chi 19 2 = -1 by decide]; norm_num
theorem chi_nineteen_five_q : (chi 19 5 : ℚ) = 1 := by
  rw [show chi 19 5 = 1 by decide]; norm_num
theorem chi_nineteen_ten_q : (chi 19 10 : ℚ) = -1 := by
  rw [show chi 19 10 = -1 by decide]; norm_num

theorem chi_twentythree_two_q : (chi 23 2 : ℚ) = 1 := by
  rw [show chi 23 2 = 1 by decide]; norm_num
theorem chi_twentythree_five_q : (chi 23 5 : ℚ) = -1 := by
  rw [show chi 23 5 = -1 by decide]; norm_num
theorem chi_twentythree_ten_q : (chi 23 10 : ℚ) = -1 := by
  rw [show chi 23 10 = -1 by decide]; norm_num

theorem chi_thirtyone_two_q : (chi 31 2 : ℚ) = 1 := by
  rw [show chi 31 2 = 1 by decide]; norm_num
theorem chi_thirtyone_five_q : (chi 31 5 : ℚ) = 1 := by
  rw [show chi 31 5 = 1 by decide]; norm_num
theorem chi_thirtyone_ten_q : (chi 31 10 : ℚ) = 1 := by
  rw [show chi 31 10 = 1 by decide]; norm_num

-- ============================================================
-- §2. E-БЛОК-ИНСТАНСЫ НОВЫХ ПРОСТЫХ (ядро Lean; сверка — berndt_b9_check.py)
-- ============================================================

-- ------ база 5 -----------------------------------------------------------------

/-- ВИТРИНА p = 11: `EblockB1_b5 11` (γ₅ = (0, 2); B₀ = 0, B₅ = −4). -/
theorem EblockB1_b5_eleven : BerndtPilot7.EblockB1_b5 11 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 11 = 0 := by
    rw [BerndtPilot7.BchiPsi5_zero_eq 11 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven,
      BerndtPilot7.chiP_eq_chi_cast 11 5, chi_eleven_five]
    norm_num
  constructor
  · have hg : (gamma 11 5 1 : ℂ) = 0 := by
      exact_mod_cast (show gamma 11 5 1 = 0 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 11 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 11)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 11 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0,
      BchiPsi5_eleven, chi_eleven_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 11 5 2 : ℂ) = 2 := by
      exact_mod_cast (show gamma 11 5 2 = 2 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 11 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 22)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 11 : ℕ) : ZMod 5) = -1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0,
      BchiPsi5_eleven, chi_eleven_five, hpsi0, hpsi5]
    norm_num

/-- ВИТРИНА p = 19: `EblockB1_b5 19` (γ₅ = (−1, 3); B₀ = 0, B₅ = −8). -/
theorem EblockB1_b5_nineteen : BerndtPilot7.EblockB1_b5 19 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 19 = 0 := by
    rw [BerndtPilot7.BchiPsi5_zero_eq 19 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen,
      BerndtPilot7.chiP_eq_chi_cast 19 5, chi_nineteen_five]
    norm_num
  constructor
  · have hg : (gamma 19 5 1 : ℂ) = -1 := by
      exact_mod_cast (show gamma 19 5 1 = -1 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 19 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 19)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 19 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen, hB0,
      BerndtPilot4.BchiPsi5_nineteen, chi_nineteen_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 19 5 2 : ℂ) = 3 := by
      exact_mod_cast (show gamma 19 5 2 = 3 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 19 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 38)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 19 : ℕ) : ZMod 5) = -1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen, hB0,
      BerndtPilot4.BchiPsi5_nineteen, chi_nineteen_five, hpsi0, hpsi5]
    norm_num

/-- ВИТРИНА p = 23: `EblockB1_b5 23` (γ₅ = (4, 5); B₀ = −6, B₅ = −2). -/
theorem EblockB1_b5_twentythree : BerndtPilot7.EblockB1_b5 23 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 23 = -6 := by
    rw [BerndtPilot7.BchiPsi5_zero_eq 23 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl,
      BerndtPilot7.chiP_eq_chi_cast 23 5, chi_twentythree_five]
    norm_num
  constructor
  · have hg : (gamma 23 5 1 : ℂ) = 4 := by
      exact_mod_cast (show gamma 23 5 1 = 4 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 23 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 23)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 23 : ℕ) : ZMod 5) = -1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl, hB0,
      BchiPsi5_twentythree, chi_twentythree_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 23 5 2 : ℂ) = 5 := by
      exact_mod_cast (show gamma 23 5 2 = 5 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 23 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 46)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 23 : ℕ) : ZMod 5) = 1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl, hB0,
      BchiPsi5_twentythree, chi_twentythree_five, hpsi0, hpsi5]
    norm_num

/-- ВИТРИНА p = 31: `EblockB1_b5 31` (γ₅ = (2, 4); B₀ = 0, B₅ = −4). -/
theorem EblockB1_b5_thirtyone : BerndtPilot7.EblockB1_b5 31 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 31 = 0 := by
    rw [BerndtPilot7.BchiPsi5_zero_eq 31 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone,
      BerndtPilot7.chiP_eq_chi_cast 31 5, chi_thirtyone_five]
    norm_num
  constructor
  · have hg : (gamma 31 5 1 : ℂ) = 2 := by
      exact_mod_cast (show gamma 31 5 1 = 2 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 31 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 31)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 31 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone, hB0,
      BerndtPilot4.BchiPsi5_thirtyone, chi_thirtyone_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 31 5 2 : ℂ) = 4 := by
      exact_mod_cast (show gamma 31 5 2 = 4 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 31 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 62)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 31 : ℕ) : ZMod 5) = -1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone, hB0,
      BerndtPilot4.BchiPsi5_thirtyone, chi_thirtyone_five, hpsi0, hpsi5]
    norm_num

-- ------ база 8 -----------------------------------------------------------------

/-- ВИТРИНА p = 11: `EblockB1_b8 11` (γ₈ = (1, 2); B₀ = −2, B₈ = −2). -/
theorem EblockB1_b8_eleven : BerndtPilot7.EblockB1_b8 11 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 11 = -2 := by
    rw [BerndtPilot5.BchiPsi8_zero_eq 11 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven,
      BerndtPilot7.chiP_eq_chi_cast 11 2, chi_eleven_two]
    norm_num
  constructor
  · have hg : (gamma 11 8 1 : ℂ) = 1 := by
      exact_mod_cast (show gamma 11 8 1 = 1 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 11 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 11)
    have h8 : K2pFinal.chi8C ((1 * 11 : ℕ) : ZMod 8) = -1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_three 11 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0,
      BchiPsi8_eleven, chi_eleven_eight, he, h8]
    norm_num
  · have hg : (gamma 11 8 3 : ℂ) = 2 := by
      exact_mod_cast (show gamma 11 8 3 = 2 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 11 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 33)
    have h8 : K2pFinal.chi8C ((3 * 11 : ℕ) : ZMod 8) = 1 := by
      have hh : ZMod.χ₈ ((33 : ℕ) : ZMod 8) = 1 := by decide
      show ((ZMod.χ₈ ((33 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0,
      BchiPsi8_eleven, chi_eleven_eight, he, h8]
    norm_num

/-- ВИТРИНА p = 19: `EblockB1_b8 19` (γ₈ = (0, 3); B₀ = −2, B₈ = −6). -/
theorem EblockB1_b8_nineteen : BerndtPilot7.EblockB1_b8 19 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 19 = -2 := by
    rw [BerndtPilot5.BchiPsi8_zero_eq 19 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen,
      BerndtPilot7.chiP_eq_chi_cast 19 2, chi_nineteen_two]
    norm_num
  constructor
  · have hg : (gamma 19 8 1 : ℂ) = 0 := by
      exact_mod_cast (show gamma 19 8 1 = 0 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 19 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 19)
    have h8 : K2pFinal.chi8C ((1 * 19 : ℕ) : ZMod 8) = -1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_three 19 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen, hB0,
      BerndtPilot4.BchiPsi8_nineteen, chi_nineteen_eight, he, h8]
    norm_num
  · have hg : (gamma 19 8 3 : ℂ) = 3 := by
      exact_mod_cast (show gamma 19 8 3 = 3 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 19 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 57)
    have h8 : K2pFinal.chi8C ((3 * 19 : ℕ) : ZMod 8) = 1 := by
      have hh : ZMod.χ₈ ((57 : ℕ) : ZMod 8) = 1 := by decide
      show ((ZMod.χ₈ ((57 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen, hB0,
      BerndtPilot4.BchiPsi8_nineteen, chi_nineteen_eight, he, h8]
    norm_num

/-- ВИТРИНА p = 23: `EblockB1_b8 23` (γ₈ = (2, 4); B₀ = 0, B₈ = −4). -/
theorem EblockB1_b8_twentythree : BerndtPilot7.EblockB1_b8 23 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 23 = 0 := by
    rw [BerndtPilot5.BchiPsi8_zero_eq 23 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl,
      BerndtPilot7.chiP_eq_chi_cast 23 2, chi_twentythree_two]
    norm_num
  constructor
  · have hg : (gamma 23 8 1 : ℂ) = 2 := by
      exact_mod_cast (show gamma 23 8 1 = 2 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 23 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 23)
    have h8 : K2pFinal.chi8C ((1 * 23 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_seven 23 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl, hB0,
      BchiPsi8_twentythree, chi_twentythree_eight, he, h8]
    norm_num
  · have hg : (gamma 23 8 3 : ℂ) = 4 := by
      exact_mod_cast (show gamma 23 8 3 = 4 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 23 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 69)
    have h8 : K2pFinal.chi8C ((3 * 23 : ℕ) : ZMod 8) = -1 := by
      have hh : ZMod.χ₈ ((69 : ℕ) : ZMod 8) = -1 := by decide
      show ((ZMod.χ₈ ((69 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl, hB0,
      BchiPsi8_twentythree, chi_twentythree_eight, he, h8]
    norm_num

/-- ВИТРИНА p = 31: `EblockB1_b8 31` (γ₈ = (1, 5); B₀ = 0, B₈ = −8). -/
theorem EblockB1_b8_thirtyone : BerndtPilot7.EblockB1_b8 31 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 31 = 0 := by
    rw [BerndtPilot5.BchiPsi8_zero_eq 31 (by norm_num),
      BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone,
      BerndtPilot7.chiP_eq_chi_cast 31 2, chi_thirtyone_two]
    norm_num
  constructor
  · have hg : (gamma 31 8 1 : ℂ) = 1 := by
      exact_mod_cast (show gamma 31 8 1 = 1 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 31 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 31)
    have h8 : K2pFinal.chi8C ((1 * 31 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_seven 31 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone, hB0,
      BerndtPilot4.BchiPsi8_thirtyone, chi_thirtyone_eight, he, h8]
    norm_num
  · have hg : (gamma 31 8 3 : ℂ) = 5 := by
      exact_mod_cast (show gamma 31 8 3 = 5 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 31 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 93)
    have h8 : K2pFinal.chi8C ((3 * 31 : ℕ) : ZMod 8) = -1 := by
      have hh : ZMod.χ₈ ((93 : ℕ) : ZMod 8) = -1 := by decide
      show ((ZMod.χ₈ ((93 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone, hB0,
      BerndtPilot4.BchiPsi8_thirtyone, chi_thirtyone_eight, he, h8]
    norm_num

-- ------ база 10 ----------------------------------------------------------------

/-- ВИТРИНА p = 11: `EblockB1_b10 11` (γ₁₀ = (1, 1); B₀ = 0, B₅⁽¹⁰⁾ = 0). -/
theorem EblockB1_b10_eleven : BerndtPilot7.EblockB1_b10 11 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 11 = 0 := BchiPsi10_zero_eleven
  have hB5 : BerndtPilot5.BchiPsi10_five 11 = 0 := BchiPsi10_five_eleven
  constructor
  · have hg : (gamma 11 10 1 : ℂ) = 1 := by
      exact_mod_cast (show gamma 11 10 1 = 1 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 11 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 11) (by decide : ¬ 5 ∣ 11)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 11 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      have hu : IsUnit ((11 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 11).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0, hB5,
      chi_eleven_ten, he, hpsi]
    norm_num
  · have hg : (gamma 11 10 3 : ℂ) = 1 := by
      exact_mod_cast (show gamma 11 10 3 = 1 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 11 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 33) (by decide : ¬ 5 ∣ 33)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 11 : ℕ) : ZMod 10) = -1 := by
      have hu : IsUnit ((33 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 33).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((33 : ℕ) : ZMod 10) = -1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 11 (by norm_num), OctalClose.h1_eleven, hB0, hB5,
      chi_eleven_ten, he, hpsi]
    norm_num

/-- ВИТРИНА p = 19: `EblockB1_b10 19` (γ₁₀ = (1, 1); B₀ = 0, B₅⁽¹⁰⁾ = 0). -/
theorem EblockB1_b10_nineteen : BerndtPilot7.EblockB1_b10 19 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 19 = 0 := BerndtPilot5.BchiPsi10_zero_nineteen
  have hB5 : BerndtPilot5.BchiPsi10_five 19 = 0 := BerndtPilot5.BchiPsi10_five_nineteen
  constructor
  · have hg : (gamma 19 10 1 : ℂ) = 1 := by
      exact_mod_cast (show gamma 19 10 1 = 1 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 19 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 19) (by decide : ¬ 5 ∣ 19)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 19 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      have hu : IsUnit ((19 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 19).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen, hB0, hB5,
      chi_nineteen_ten, he, hpsi]
    norm_num
  · have hg : (gamma 19 10 3 : ℂ) = 1 := by
      exact_mod_cast (show gamma 19 10 3 = 1 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 19 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 57) (by decide : ¬ 5 ∣ 57)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 19 : ℕ) : ZMod 10) = -1 := by
      have hu : IsUnit ((57 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 57).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((57 : ℕ) : ZMod 10) = -1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 19 (by norm_num), OctalClose.h1_nineteen, hB0, hB5,
      chi_nineteen_ten, he, hpsi]
    norm_num

/-- ВИТРИНА p = 23: `EblockB1_b10 23` (γ₁₀ = (2, 4); B₀ = 0, B₅⁽¹⁰⁾ = −4). -/
theorem EblockB1_b10_twentythree : BerndtPilot7.EblockB1_b10 23 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 23 = 0 := BchiPsi10_zero_twentythree
  have hB5 : BerndtPilot5.BchiPsi10_five 23 = -4 := BchiPsi10_five_twentythree
  constructor
  · have hg : (gamma 23 10 1 : ℂ) = 2 := by
      exact_mod_cast (show gamma 23 10 1 = 2 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 23 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 23) (by decide : ¬ 5 ∣ 23)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 23 : ℕ) : ZMod 10) = -1 := by
      rw [one_mul]
      have hu : IsUnit ((23 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 23).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl, hB0, hB5,
      chi_twentythree_ten, he, hpsi]
    norm_num
  · have hg : (gamma 23 10 3 : ℂ) = 4 := by
      exact_mod_cast (show gamma 23 10 3 = 4 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 23 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 69) (by decide : ¬ 5 ∣ 69)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 23 : ℕ) : ZMod 10) = 1 := by
      have hu : IsUnit ((69 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 69).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((69 : ℕ) : ZMod 10) = 1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 23 (by norm_num), h1_val_twentythree_cl, hB0, hB5,
      chi_twentythree_ten, he, hpsi]
    norm_num

/-- ВИТРИНА p = 31: `EblockB1_b10 31` (γ₁₀ = (1, 5); B₀ = 0, B₅⁽¹⁰⁾ = −8). -/
theorem EblockB1_b10_thirtyone : BerndtPilot7.EblockB1_b10 31 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 31 = 0 := BchiPsi10_zero_thirtyone
  have hB5 : BerndtPilot5.BchiPsi10_five 31 = -8 := BerndtPilot5.BchiPsi10_five_thirtyone
  constructor
  · have hg : (gamma 31 10 1 : ℂ) = 1 := by
      exact_mod_cast (show gamma 31 10 1 = 1 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 31 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 31) (by decide : ¬ 5 ∣ 31)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 31 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      have hu : IsUnit ((31 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 31).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone, hB0, hB5,
      chi_thirtyone_ten, he, hpsi]
    norm_num
  · have hg : (gamma 31 10 3 : ℂ) = 5 := by
      exact_mod_cast (show gamma 31 10 3 = 5 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 31 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 93) (by decide : ¬ 5 ∣ 93)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 31 : ℕ) : ZMod 10) = -1 := by
      have hu : IsUnit ((93 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 93).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((93 : ℕ) : ZMod 10) = -1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 31 (by norm_num), OctalClose.h1_thirtyone, hB0, hB5,
      chi_thirtyone_ten, he, hpsi]
    norm_num

-- ============================================================
-- §3. ПОЛНЫЙ КОНВЕЙЕР: E-БЛОК ⇒ Th 7.1 / Th 8.1 (новые p)
-- ============================================================

-- ------ вход Th 7.1 (b = 8) ----------------------------------------------------

/-- ВИТРИНА p = 11: `BerndtTh71_b8 11` из E-блок-инстанса базы 8. -/
theorem berndt_b8_eleven_via_Eblock : BerndtPilot2.BerndtTh71_b8 11 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 11 (by norm_num) EblockB1_b8_eleven

/-- ВИТРИНА p = 19: `BerndtTh71_b8 19` из E-блок-инстанса базы 8. -/
theorem berndt_b8_nineteen_via_Eblock : BerndtPilot2.BerndtTh71_b8 19 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 19 (by norm_num) EblockB1_b8_nineteen

/-- ВИТРИНА p = 23: `BerndtTh71_b8 23` из E-блок-инстанса базы 8. -/
theorem berndt_b8_twentythree_via_Eblock : BerndtPilot2.BerndtTh71_b8 23 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 23 (by norm_num) EblockB1_b8_twentythree

/-- ВИТРИНА p = 31: `BerndtTh71_b8 31` из E-блок-инстанса базы 8. -/
theorem berndt_b8_thirtyone_via_Eblock : BerndtPilot2.BerndtTh71_b8 31 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 31 (by norm_num) EblockB1_b8_thirtyone

-- ------ вход Th 8.1 (b = 10; базы 5 и 10) --------------------------------------

/-- ВИТРИНА p = 11: `BerndtTh81_b10 11` из E-блок-инстансов баз 5, 10. -/
theorem berndt_b10_eleven_via_Eblock : BerndtPilot3.BerndtTh81_b10 11 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 11 (by norm_num) EblockB1_b5_eleven EblockB1_b10_eleven

/-- ВИТРИНА p = 19: `BerndtTh81_b10 19` из E-блок-инстансов баз 5, 10. -/
theorem berndt_b10_nineteen_via_Eblock : BerndtPilot3.BerndtTh81_b10 19 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 19 (by norm_num) EblockB1_b5_nineteen EblockB1_b10_nineteen

/-- ВИТРИНА p = 23: `BerndtTh81_b10 23` — НОВЫЙ вход Th 8.1 (в кирпичах 2–3
инстанса b = 10 для p = 23 не было). -/
theorem berndt_b10_twentythree_via_Eblock : BerndtPilot3.BerndtTh81_b10 23 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 23 (by norm_num) EblockB1_b5_twentythree
    EblockB1_b10_twentythree

/-- ВИТРИНА p = 31: `BerndtTh81_b10 31` из E-блок-инстансов баз 5, 10. -/
theorem berndt_b10_thirtyone_via_Eblock : BerndtPilot3.BerndtTh81_b10 31 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 31 (by norm_num) EblockB1_b5_thirtyone
    EblockB1_b10_thirtyone

-- ------ оба главных входа одной теоремой ---------------------------------------

/-- ВИТРИНА p = 11: оба входа из E-блока (упаковка §0). -/
theorem main_goals_eleven_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 11 ∧ BerndtPilot2.BerndtTh71_b8 11 :=
  main_goals_of_Eblock 11 (by norm_num) EblockB1_b5_eleven EblockB1_b8_eleven
    EblockB1_b10_eleven

/-- ВИТРИНА p = 19: оба входа из E-блока. -/
theorem main_goals_nineteen_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 19 ∧ BerndtPilot2.BerndtTh71_b8 19 :=
  main_goals_of_Eblock 19 (by norm_num) EblockB1_b5_nineteen EblockB1_b8_nineteen
    EblockB1_b10_nineteen

/-- ВИТРИНА p = 23: оба входа из E-блока. -/
theorem main_goals_twentythree_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 23 ∧ BerndtPilot2.BerndtTh71_b8 23 :=
  main_goals_of_Eblock 23 (by norm_num) EblockB1_b5_twentythree EblockB1_b8_twentythree
    EblockB1_b10_twentythree

/-- ВИТРИНА p = 31: оба входа из E-блока. -/
theorem main_goals_thirtyone_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 31 ∧ BerndtPilot2.BerndtTh71_b8 31 :=
  main_goals_of_Eblock 31 (by norm_num) EblockB1_b5_thirtyone EblockB1_b8_thirtyone
    EblockB1_b10_thirtyone

-- ============================================================
-- §4. ВИТРИНЫ: def-ЦЕЛИ GiriOctal, СУММЫ, δ-ВЕКТОРЫ
-- ============================================================

-- ------ def-цели GiriOctal (все применимые профили; честные пометки) ----------

/-- ВИТРИНА (p = 11, профиль Th.1 при 3 mod 8): деф-цель доказана; гипотеза
порядка `ord₁₁(10) = 5` ЛОЖНА (ord = 2) — «профиль, не ветвь» (см. отчёт). -/
theorem th1_delta_goal_3mod8_eleven_via_Eblock : GiriOctal.th1_delta_goal_3mod8 11 1 4 := by
  have h := BerndtPilot8.th1_delta_goal_3mod8_of_BerndtTh81_b10 11 berndt_b10_eleven_via_Eblock
  simpa only [BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven] using h

/-- ВИТРИНА (p = 11, профиль Th.2 при 3 mod 8): гипотеза `ord₁₁(10) = 10`
ложна (ord = 2) — профиль, не ветвь. -/
theorem th2_delta_goal_3mod8_eleven_via_Eblock : GiriOctal.th2_delta_goal_3mod8 11 1 4 := by
  have h := BerndtPilot8.th2_delta_goal_3mod8_of_BerndtTh81_b10 11 berndt_b10_eleven_via_Eblock
  simpa only [BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven] using h

/-- ВИТРИНА (p = 11, профиль Th.3): гипотеза `p ≡ 7 mod 8` ложна — вакуумный профиль. -/
theorem th3_delta_goal_eleven_via_Eblock : GiriOctal.th3_delta_goal 11 1 2 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 11 berndt_b8_eleven_via_Eblock
  simpa only [BerndtPilot2.h1_val_eleven, BerndtPilot2.h2_val_eleven] using h

/-- ВИТРИНА (p = 19, профиль Th.1 при 3 mod 8): гипотеза `ord₁₉(10) = 9` ложна
(ord = 18) — профиль, не ветвь. -/
theorem th1_delta_goal_3mod8_nineteen_via_Eblock : GiriOctal.th1_delta_goal_3mod8 19 1 8 := by
  have h := BerndtPilot8.th1_delta_goal_3mod8_of_BerndtTh81_b10 19 berndt_b10_nineteen_via_Eblock
  simpa only [BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen] using h

/-- ВИТРИНА (p = 19, ветвь Th.2 при 3 mod 8): `th2_delta_goal_3mod8 19 1 8`;
гипотеза `ord₁₉(10) = 18` ИСТИННА — реальная ветвь. -/
theorem th2_delta_goal_3mod8_nineteen_via_Eblock : GiriOctal.th2_delta_goal_3mod8 19 1 8 := by
  have h := BerndtPilot8.th2_delta_goal_3mod8_of_BerndtTh81_b10 19 berndt_b10_nineteen_via_Eblock
  simpa only [BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen] using h

/-- ВИТРИНА (p = 19, профиль Th.3): гипотеза `p ≡ 7 mod 8` ложна — вакуумный профиль. -/
theorem th3_delta_goal_nineteen_via_Eblock : GiriOctal.th3_delta_goal 19 1 6 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 19 berndt_b8_nineteen_via_Eblock
  simpa only [BerndtPilot2.h1_val_nineteen, BerndtPilot2.h2_val_nineteen] using h

/-- ВИТРИНА (p = 23, профиль Th.1 при 7 mod 8): гипотеза `ord₂₃(10) = 11` ложна
(ord = 22) — профиль, не ветвь. -/
theorem th1_delta_goal_7mod8_twentythree_via_Eblock : GiriOctal.th1_delta_goal_7mod8 23 3 2 := by
  have h := BerndtPilot8.th1_delta_goal_7mod8_of_BerndtTh81_b10 23
    berndt_b10_twentythree_via_Eblock
  simpa only [h1_val_twentythree, h5_val_twentythree] using h

/-- ВИТРИНА (p = 23, ветвь Th.2 при 7 mod 8): `th2_delta_goal_7mod8 23 3 2`;
гипотеза `ord₂₃(10) = 22` ИСТИННА — реальная ветвь (10 — первообразный корень mod 23). -/
theorem th2_delta_goal_7mod8_twentythree_via_Eblock : GiriOctal.th2_delta_goal_7mod8 23 3 2 := by
  have h := BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10 23
    berndt_b10_twentythree_via_Eblock
  simpa only [h1_val_twentythree, h5_val_twentythree] using h

/-- ВИТРИНА (p = 23, ветвь Th.3): `th3_delta_goal 23 3 4`; гипотеза
`ord₂₃(8) = 11` ИСТИННА (`OctalUltimate.orderOf_8_twentythree`) — реальная ветвь. -/
theorem th3_delta_goal_twentythree_via_Eblock : GiriOctal.th3_delta_goal 23 3 4 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 23 berndt_b8_twentythree_via_Eblock
  simpa only [BerndtPilot2.h1_val_twentythree, BerndtPilot2.h2_val_twentythree] using h

/-- ВИТРИНА (p = 31, ветвь Th.1 при 7 mod 8): `th1_delta_goal_7mod8 31 3 4`;
гипотеза `ord₃₁(10) = 15` ИСТИННА (`BerndtPilot3.hord_ten_thirtyone`) — реальная ветвь. -/
theorem th1_delta_goal_7mod8_thirtyone_via_Eblock : GiriOctal.th1_delta_goal_7mod8 31 3 4 := by
  have h := BerndtPilot8.th1_delta_goal_7mod8_of_BerndtTh81_b10 31
    berndt_b10_thirtyone_via_Eblock
  simpa only [BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone] using h

/-- ВИТРИНА (p = 31, профиль Th.2 при 7 mod 8): гипотеза `ord₃₁(10) = 30`
ложна (ord = 15) — профиль, не ветвь. -/
theorem th2_delta_goal_7mod8_thirtyone_via_Eblock : GiriOctal.th2_delta_goal_7mod8 31 3 4 := by
  have h := BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10 31
    berndt_b10_thirtyone_via_Eblock
  simpa only [BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone] using h

/-- ВИТРИНА (p = 31, профиль Th.3): гипотеза `ord₃₁(8) = 15` ложна (ord = 5) —
профиль, не ветвь. -/
theorem th3_delta_goal_thirtyone_via_Eblock : GiriOctal.th3_delta_goal 31 3 8 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 31 berndt_b8_thirtyone_via_Eblock
  simpa only [BerndtPilot2.h1_val_thirtyone, BerndtPilot2.h2_val_thirtyone] using h

-- ------ суммы (реальные ветви со своими ord-фактами) ---------------------------

/-- ВИТРИНА (p = 19, ветвь Th.2): `Σ(9−2k)δ₁₀ = 11·h(−19)` — из E-блок-инстанса
(второй маршрут к `BerndtPilot8.sum11_ten_nineteen_via_Berndt`). -/
theorem sum11_ten_nineteen_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 19 10 k : ℚ))
      = 11 * OctalClose.h1 19 := by
  have h := GiriOctal.sum11_th2_3mod8 19 th2_delta_goal_3mod8_nineteen_via_Eblock
    (by norm_num) OctalClose.orderOf_10_nineteen
  rw [h, OctalClose.h1_nineteen]

/-- ВИТРИНА (p = 31, ветвь Th.1): `Σ(9−2k)δ₁₀ = 9·h(−31)` — из E-блок-инстанса
(второй маршрут к `BerndtPilot8.sum9_ten_thirtyone_via_Berndt`). -/
theorem sum9_ten_thirtyone_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 31 10 k : ℚ))
      = 9 * OctalClose.h1 31 := by
  have h := GiriOctal.sum9_th1_7mod8 31 th1_delta_goal_7mod8_thirtyone_via_Eblock
    (by norm_num) BerndtPilot3.hord_ten_thirtyone
  rw [h, OctalClose.h1_thirtyone]

/-- ВИТРИНА (p = 23, ветвь Th.3): `Σ(7−2k)δ₈ = 7·h(−23) = 21` — НОВАЯ (для p = 23
сумма th3 ранее не формулировалась; гипотеза ord₂₃(8) = 11 истинна). -/
theorem sum7_eight_twentythree_via_Eblock :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta 23 8 k : ℚ)) = 21 := by
  have h := BerndtPilot2.sum7_of_b8 23 berndt_b8_twentythree_via_Eblock
    (by norm_num) OctalUltimate.orderOf_8_twentythree
  rw [h, BerndtPilot2.h1_val_twentythree]; norm_num

/-- ВИТРИНА (p = 23, следствия Th.3): `4(n₁−n₆) = h(−2·23) = 4`,
`n₀+n₁−n₆−n₇ = h(−23) = 3` — НОВЫЕ (через E-блок-инстанс базы 8). -/
theorem th3_consequences_twentythree_via_Eblock :
    4 * ((ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)) = 4 ∧
      ((ncount 23 8 0 : ℚ) + (ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)
        - (ncount 23 8 7 : ℚ)) = 3 := by
  obtain ⟨c1, c2⟩ :=
    BerndtPilot2.th3_consequences_of_b8 23 berndt_b8_twentythree_via_Eblock (by norm_num)
  exact ⟨calc 4 * ((ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)) = BerndtPilot2.h2 23 := c1
           _ = 4 := BerndtPilot2.h2_val_twentythree,
         calc ((ncount 23 8 0 : ℚ) + (ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)
              - (ncount 23 8 7 : ℚ)) = BerndtPilot2.h1 23 := c2
           _ = 3 := BerndtPilot2.h1_val_twentythree⟩

-- ------ безусловные δ-векторы b = 10 (телескоп γ, БЕЗ гипотез о порядке) ------

/-- ВИТРИНА p = 11: **безусловный** δ-вектор b = 10 (1, −1, 1, 1, 1) — телескоп
γ-компонент входа `BerndtTh81_b10 11` (E-блок); ср. `BerndtPilot3.delta_ten_eleven`. -/
theorem delta_ten_eleven_via_Eblock :
    (delta 11 10 0 : ℚ) = 1 ∧ (delta 11 10 1 : ℚ) = -1 ∧
      (delta 11 10 2 : ℚ) = 1 ∧ (delta 11 10 3 : ℚ) = 1 ∧
      (delta 11 10 4 : ℚ) = 1 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_eleven_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 11 hg1
  have d1 := BerndtPilot3.delta_ten_one 11 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 11 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 11 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 11 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven,
      chi_eleven_two_q, chi_eleven_five_q, chi_eleven_ten_q]
    norm_num
  · rw [d1, BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven,
      chi_eleven_two_q, chi_eleven_five_q]
    norm_num
  · rw [d2, BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven,
      chi_eleven_two_q, chi_eleven_five_q]
    norm_num
  · rw [d3, BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven,
      chi_eleven_two_q, chi_eleven_five_q]
    norm_num
  · rw [d4, BerndtPilot3.h1_val_eleven, BerndtPilot3.h5_val_eleven,
      chi_eleven_two_q, chi_eleven_five_q]
    norm_num

/-- ВИТРИНА p = 19: **безусловный** δ-вектор b = 10 (1, −2, 2, 2, 0) через E-блок;
ср. `BerndtPilot3.delta_ten_nineteen` (и согласованность с ветвью Th.2 §4). -/
theorem delta_ten_nineteen_via_Eblock :
    (delta 19 10 0 : ℚ) = 1 ∧ (delta 19 10 1 : ℚ) = -2 ∧
      (delta 19 10 2 : ℚ) = 2 ∧ (delta 19 10 3 : ℚ) = 2 ∧
      (delta 19 10 4 : ℚ) = 0 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_nineteen_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 19 hg1
  have d1 := BerndtPilot3.delta_ten_one 19 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 19 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 19 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 19 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen,
      chi_nineteen_two_q, chi_nineteen_five_q, chi_nineteen_ten_q]
    norm_num
  · rw [d1, BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen,
      chi_nineteen_two_q, chi_nineteen_five_q]
    norm_num
  · rw [d2, BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen,
      chi_nineteen_two_q, chi_nineteen_five_q]
    norm_num
  · rw [d3, BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen,
      chi_nineteen_two_q, chi_nineteen_five_q]
    norm_num
  · rw [d4, BerndtPilot3.h1_val_nineteen, BerndtPilot3.h5_val_nineteen,
      chi_nineteen_two_q, chi_nineteen_five_q]
    norm_num

/-- ВИТРИНА p = 23: **НОВЫЙ безусловный** δ-вектор b = 10 (2, 2, 0, 1, −2) —
вход `BerndtTh81_b10 23` до этого кирпича не формулировался. -/
theorem delta_ten_twentythree_via_Eblock :
    (delta 23 10 0 : ℚ) = 2 ∧ (delta 23 10 1 : ℚ) = 2 ∧
      (delta 23 10 2 : ℚ) = 0 ∧ (delta 23 10 3 : ℚ) = 1 ∧
      (delta 23 10 4 : ℚ) = -2 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_twentythree_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 23 hg1
  have d1 := BerndtPilot3.delta_ten_one 23 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 23 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 23 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 23 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, h1_val_twentythree, h5_val_twentythree,
      chi_twentythree_two_q, chi_twentythree_five_q, chi_twentythree_ten_q]
    norm_num
  · rw [d1, h1_val_twentythree, h5_val_twentythree,
      chi_twentythree_two_q, chi_twentythree_five_q]
    norm_num
  · rw [d2, h1_val_twentythree, h5_val_twentythree,
      chi_twentythree_two_q, chi_twentythree_five_q]
    norm_num
  · rw [d3, h1_val_twentythree, h5_val_twentythree,
      chi_twentythree_two_q, chi_twentythree_five_q]
    norm_num
  · rw [d4, h1_val_twentythree, h5_val_twentythree,
      chi_twentythree_two_q, chi_twentythree_five_q]
    norm_num

/-- ВИТРИНА p = 31: **безусловный** δ-вектор b = 10 (1, 1, 3, −1, −1) через E-блок;
согласуется с ветвью Th.1 (`delta_ten_th1_seven`, ord₃₁(10) = 15). -/
theorem delta_ten_thirtyone_via_Eblock :
    (delta 31 10 0 : ℚ) = 1 ∧ (delta 31 10 1 : ℚ) = 1 ∧
      (delta 31 10 2 : ℚ) = 3 ∧ (delta 31 10 3 : ℚ) = -1 ∧
      (delta 31 10 4 : ℚ) = -1 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_thirtyone_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 31 hg1
  have d1 := BerndtPilot3.delta_ten_one 31 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 31 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 31 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 31 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone,
      chi_thirtyone_two_q, chi_thirtyone_five_q, chi_thirtyone_ten_q]
    norm_num
  · rw [d1, BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone,
      chi_thirtyone_two_q, chi_thirtyone_five_q]
    norm_num
  · rw [d2, BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone,
      chi_thirtyone_two_q, chi_thirtyone_five_q]
    norm_num
  · rw [d3, BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone,
      chi_thirtyone_two_q, chi_thirtyone_five_q]
    norm_num
  · rw [d4, BerndtPilot3.h1_val_thirtyone, BerndtPilot3.h5_val_thirtyone,
      chi_thirtyone_two_q, chi_thirtyone_five_q]
    norm_num

-- ------ Th.3-вектор b = 8 для p = 23 (реальная ветвь) ---------------------------

/-- ВИТРИНА p = 23: Th.3-вектор b = 8 (2, 1, 1, −1) — из E-блок-инстанса базы 8
(второй маршрут к `BerndtPilot2.delta_eight_twentythree`, где он получался из
`berndt_b8_twentythree`/`decide`-инстанса). -/
theorem delta_eight_th3_twentythree_via_Eblock :
    (delta 23 8 0 : ℚ) = 2 ∧ (delta 23 8 1 : ℚ) = 1 ∧
      (delta 23 8 2 : ℚ) = 1 ∧ (delta 23 8 3 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3⟩ :=
    BerndtPilot2.delta_eight_th3 23 berndt_b8_twentythree_via_Eblock (by norm_num)
  simp only [BerndtPilot2.h1_val_twentythree, BerndtPilot2.h2_val_twentythree] at d0 d1 d2 d3
  norm_num at d0 d1 d2 d3
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2,
    by exact_mod_cast d3⟩

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms BerndtPilot9.h2_twentythree
#print axioms BerndtPilot9.BchiPsi5_twentythree
#print axioms BerndtPilot9.main_goals_of_Eblock
#print axioms BerndtPilot9.EblockB1_b5_eleven
#print axioms BerndtPilot9.EblockB1_b8_twentythree
#print axioms BerndtPilot9.EblockB1_b10_nineteen
#print axioms BerndtPilot9.berndt_b10_twentythree_via_Eblock
#print axioms BerndtPilot9.sum7_eight_twentythree_via_Eblock
#print axioms BerndtPilot9.delta_ten_twentythree_via_Eblock

end BerndtPilot9
