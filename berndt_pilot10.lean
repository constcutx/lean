import berndt_pilot9
import berndt_pilot6
import k2p_th3_close

/-!
# berndt_pilot10.lean — BERNDT-LEAN-10: кирпич №10 — СШИВКА ИНТЕРФЕЙСОВ + НОВЫЕ
ПРОСТЫЕ p = 43, 47, 59, 71 (E-блок, витрины, ветви Th.1/Th.2/Th.3)

**Десятый Lean-кирпич формализации интервальных сумм Лежандра по Берндту**
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304; интервалы k/8 — гл. 7, h/10 — гл. 8). Продолжение
`berndt_pilot9.lean`; склеивает три ветви дерева: `berndt_pilot6` (интерфейс
`EB5/EB8/EB10/EBAssembly`), `berndt_pilot7` (`EblockB1_b5/b8/b10`) и
`k2p_th3_close` (скаляр Th.3 `EBlockB8K1`).

## Роль кирпича (план из отчёта BERNDT-9 §7)

Отчёт BERNDT-9 §7 называл три маршрута: (а) (B1) для общего p (research,
Poisson+Washington/Hasse — в одну сессию невозможно), (б) **наращивание
E-блок-инстансов** p = 43, 47, 59, 71 по отработанному шаблону, (в) **сшивка
интерфейсов** `EBAssembly` (кирпич 6) ↔ `EblockB1_*` (кирпич 7). Кирпич 10
делает (в) и (б) одновременно:

1. **§0 Сшивка**: 12 направленных теорем эквивалентности двух интерфейсов
   E-блока + `EBAssembly p ↔ EblockB1_b5 p ∧ EblockB1_b8 p ∧ EblockB1_b10 p`
   (универсально) + мосты к `k2p_th3_close`: `EblockB1_b8 ⇒ EBlockB8K1`
   (p ≡ 7 mod 8) ⇒ `Th3Remainder`. Сквозная цепь одного предиката больше не
   имеет «двух параллельных дверей».
2. **§1 Числовые входы** новых простых: h₁ = h(−p), h₂ = h(−8p) = h(−2p),
   h₅ = h(−5p) (числа классов — `decide`-суммы Дирихле через 🏆
   `K2pFinal`/`K5pFinal`/`ParamFullClose`), все B-числа всех трёх баз и
   28 значений χ; независимая сверка `ath/research/berndt_b10_check.py`.
3. **§2 12 новых E-блок-инстансов** (ядро Lean): базы 5, 8, 10 для p = 43, 47, 59, 71.
4. **§3 Полный конвейер** E-блок ⇒ `BerndtTh81_b10` / `BerndtTh71_b8` и оба
   входа одной теоремой (`main_goals_of_Eblock` кирпича 9).
5. **§4 Витрины**: 12 def-целей `GiriOctal` (все применимые профили и ветви;
   честные пометки о порядковых гипотезах), безусловные δ-векторы b = 10 и b = 8,
   взвешенные суммы Σ(9−2k)δ = 9h₁/11h₁, следствия Th.3, новые инстансы
   `EBAssembly` для четырёх простых, и (для 47, 71) `EBlockB8K1` ⇒ Th.3-скаляр
   — второй маршрут через склейку.
6. **§5 Аудит** зависимостей.

## Честный статус

* E-блок (B1) для ОБЩЕГО p по-прежнему не доказан: всё новое безусловно
  ТОЛЬКО для конкретных p = 43, 47, 59, 71 (инстансы — ядро Lean); общая
  теорема условна ровно на E-блок (единственный содержательный вход).
* Реальные (не вакуумные) ветви нового набора: Th.1 при p = 43, 71
  (ord₁₀ = (p−1)/2); Th.2 при p = 47, 59 (ord₁₀ = p−1); Th.3 при p = 47, 71
  (ord₈ = (p−1)/2). Именно для них def-цели `GiriOctal` — ветви, у остальных
  строк — «профиль» (импликация с ложной порядковой гипотезой; её
  содержательная δ-часть проверена ядром).
* Численная независимая сверка: `berndt_b10_check.py` — 24 проверки E-блока
  (4 простых × 6 точек), 0 расхождений; сверены h(−p), h(−8p), h(−5p)
  перебором приведённых форм и суммы Дирихле S1/S2/S5.
* 0 sorry / axiom / admit / native_decide / unsafe.

Сборка (cwd = ath/lean):
  python3 m2_compile.py berndt_pilot10.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 60000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace BerndtPilot10

open GiriFreq

-- ============================================================
-- §0. СШИВКА ИНТЕРФЕЙСОВ E-БЛОКА: КИРПИЧ 6 (EB5/EB8/EB10) ↔ КИРПИЧ 7 (EblockB1_*)
-- ============================================================

-- ------ b = 5 -------------------------------------------------------------------

/-- База 5, k = 1: `EblockB1_b5 ⇒ EB5 1` — сшивка форм `chiP p 5` ↔ `chi p 5`
(`chiP_eq_chi_cast`); различие интерфейсов кирпичей 6 и 7 было чисто
синтаксическим. -/
theorem EB5_one_of_EblockB1_b5 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot7.EblockB1_b5 p) : BerndtPilot6.EB5 1 p := by
  unfold BerndtPilot6.EB5
  unfold BerndtPilot7.EblockB1_b5 at h
  rw [← BerndtPilot7.chiP_eq_chi_cast p 5] at h
  exact h.1

/-- База 5, k = 2: `EblockB1_b5 ⇒ EB5 2`. -/
theorem EB5_two_of_EblockB1_b5 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot7.EblockB1_b5 p) : BerndtPilot6.EB5 2 p := by
  unfold BerndtPilot6.EB5
  unfold BerndtPilot7.EblockB1_b5 at h
  rw [← BerndtPilot7.chiP_eq_chi_cast p 5] at h
  exact h.2

/-- База 8, k = 1: `EblockB1_b8 ⇒ EB8 1` (тривиальный характер `e8c` = 1). -/
theorem EB8_one_of_EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot7.EblockB1_b8 p) : BerndtPilot6.EB8 1 p := by
  unfold BerndtPilot6.EB8
  unfold BerndtPilot7.EblockB1_b8 at h
  rw [← BerndtPilot7.chiP_eq_chi_cast p 8] at h
  simpa only [BerndtPilot5.e8c] using h.1

/-- База 8, k = 3: `EblockB1_b8 ⇒ EB8 3`. -/
theorem EB8_three_of_EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot7.EblockB1_b8 p) : BerndtPilot6.EB8 3 p := by
  unfold BerndtPilot6.EB8
  unfold BerndtPilot7.EblockB1_b8 at h
  rw [← BerndtPilot7.chiP_eq_chi_cast p 8] at h
  simpa only [BerndtPilot5.e8c] using h.2

/-- База 10, k = 1: `EblockB1_b10 ⇒ EB10 1`. -/
theorem EB10_one_of_EblockB1_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot7.EblockB1_b10 p) : BerndtPilot6.EB10 1 p := by
  unfold BerndtPilot6.EB10
  unfold BerndtPilot7.EblockB1_b10 at h
  rw [← BerndtPilot7.chiP_eq_chi_cast p 10] at h
  simpa only [BerndtPilot5.e10c] using h.1

/-- База 10, k = 3: `EblockB1_b10 ⇒ EB10 3`. -/
theorem EB10_three_of_EblockB1_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot7.EblockB1_b10 p) : BerndtPilot6.EB10 3 p := by
  unfold BerndtPilot6.EB10
  unfold BerndtPilot7.EblockB1_b10 at h
  rw [← BerndtPilot7.chiP_eq_chi_cast p 10] at h
  simpa only [BerndtPilot5.e10c] using h.2

-- ------ обратные направления -----------------------------------------------------

/-- Обратно: `EB5 1 ∧ EB5 2 ⇒ EblockB1_b5`. -/
theorem EblockB1_b5_of_EB5 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h1 : BerndtPilot6.EB5 1 p) (h2 : BerndtPilot6.EB5 2 p) :
    BerndtPilot7.EblockB1_b5 p := by
  unfold BerndtPilot7.EblockB1_b5
  constructor
  · unfold BerndtPilot6.EB5 at h1
    rw [BerndtPilot7.chiP_eq_chi_cast p 5] at h1
    exact h1
  · unfold BerndtPilot6.EB5 at h2
    rw [BerndtPilot7.chiP_eq_chi_cast p 5] at h2
    exact h2

/-- Обратно: `EB8 1 ∧ EB8 3 ⇒ EblockB1_b8`. -/
theorem EblockB1_b8_of_EB8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h1 : BerndtPilot6.EB8 1 p) (h3 : BerndtPilot6.EB8 3 p) :
    BerndtPilot7.EblockB1_b8 p := by
  unfold BerndtPilot7.EblockB1_b8
  constructor
  · unfold BerndtPilot6.EB8 at h1
    rw [BerndtPilot7.chiP_eq_chi_cast p 8] at h1
    simpa only [BerndtPilot5.e8c] using h1
  · unfold BerndtPilot6.EB8 at h3
    rw [BerndtPilot7.chiP_eq_chi_cast p 8] at h3
    simpa only [BerndtPilot5.e8c] using h3

/-- Обратно: `EB10 1 ∧ EB10 3 ⇒ EblockB1_b10`. -/
theorem EblockB1_b10_of_EB10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h1 : BerndtPilot6.EB10 1 p) (h3 : BerndtPilot6.EB10 3 p) :
    BerndtPilot7.EblockB1_b10 p := by
  unfold BerndtPilot7.EblockB1_b10
  constructor
  · unfold BerndtPilot6.EB10 at h1
    rw [BerndtPilot7.chiP_eq_chi_cast p 10] at h1
    simpa only [BerndtPilot5.e10c] using h1
  · unfold BerndtPilot6.EB10 at h3
    rw [BerndtPilot7.chiP_eq_chi_cast p 10] at h3
    simpa only [BerndtPilot5.e10c] using h3

/-- ⭐ **УНИВЕРСАЛЬНАЯ СШИВКА ИНТЕРФЕЙСОВ** (кирпичи 6 ↔ 7): шесть точек
`EBAssembly` равносильны трём попарным упаковкам `EblockB1_b5/b8/b10`.
Различие интерфейсов было только в записи весовых множителей (`chiP p b`
против `chi p b`, `e8c`/`e10c` = 1). -/
theorem EBAssembly_iff_EblockB1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    BerndtPilot6.EBAssembly p ↔
      BerndtPilot7.EblockB1_b5 p ∧ BerndtPilot7.EblockB1_b8 p
        ∧ BerndtPilot7.EblockB1_b10 p := by
  constructor
  · intro h
    unfold BerndtPilot6.EBAssembly at h
    obtain ⟨e51, e52, e81, e83, e101, e103⟩ := h
    exact ⟨EblockB1_b5_of_EB5 p e51 e52, EblockB1_b8_of_EB8 p e81 e83,
      EblockB1_b10_of_EB10 p e101 e103⟩
  · rintro ⟨h5, h8, h10⟩
    unfold BerndtPilot6.EBAssembly
    exact ⟨EB5_one_of_EblockB1_b5 p h5, EB5_two_of_EblockB1_b5 p h5,
      EB8_one_of_EblockB1_b8 p h8, EB8_three_of_EblockB1_b8 p h8,
      EB10_one_of_EblockB1_b10 p h10, EB10_three_of_EblockB1_b10 p h10⟩

/-- Оба главных входа (Th 8.1 и Th 7.1) прямо из `EBAssembly` — через сшивку
и `main_goals_of_Eblock` кирпича 9. -/
theorem main_goals_of_EBAssembly (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : BerndtPilot6.EBAssembly p) :
    BerndtPilot3.BerndtTh81_b10 p ∧ BerndtPilot2.BerndtTh71_b8 p := by
  obtain ⟨h5, h8, h10⟩ := (EBAssembly_iff_EblockB1 p).mp h
  exact BerndtPilot9.main_goals_of_Eblock p hp7 h5 h8 h10

-- ------ мост к линии K2P-TH3-CLOSE ----------------------------------------------

/-- **Мост `EblockB1_b8 ⇒ EBlockB8K1`** (p ≡ 7 mod 8): первый конъюнкт базы 8 —
это в точности скаляр кирпича `k2p_th3_close` (веса тривиальны: χ_p(8) = 1,
e8c = 1, χ₈(p) = 1). -/
theorem EBlockB8K1_of_EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : BerndtPilot7.EblockB1_b8 p) :
    K2pTh3Close.EBlockB8K1 p := by
  have he8 : BerndtPilot5.e8c ((p : ℕ) : ZMod 8) = 1 := by
    rw [BerndtPilot5.e8c_natCast,
      if_pos (BerndtPilot7.not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3))]
  unfold K2pTh3Close.EBlockB8K1
  unfold BerndtPilot7.EblockB1_b8 at h
  rw [Nat.one_mul, ← BerndtPilot7.chiP_eq_chi_cast p 8,
    K2pTh3Close.chiP_eight_eq_one p hp8, he8,
    K2pTh3Close.chi8C_seven p hp8] at h
  simpa only [one_mul] using h.1

/-- Точка `EB8 1` (p ≡ 7 mod 8) ⇒ скаляр `EBlockB8K1`: веса `chiP p 8`, `e8c`,
`chi8C p` тривиальны. -/
theorem EBlockB8K1_of_EB8_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : BerndtPilot6.EB8 1 p) :
    K2pTh3Close.EBlockB8K1 p := by
  have he8 : BerndtPilot5.e8c ((p : ℕ) : ZMod 8) = 1 := by
    rw [BerndtPilot5.e8c_natCast,
      if_pos (BerndtPilot7.not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3))]
  unfold BerndtPilot6.EB8 at h
  unfold K2pTh3Close.EBlockB8K1
  rw [Nat.one_mul, K2pTh3Close.chiP_eight_eq_one p hp8, he8,
    K2pTh3Close.chi8C_seven p hp8] at h
  simpa only [one_mul] using h

/-- Обратно: скаляр `EBlockB8K1` (p ≡ 7 mod 8) даёт точку `EB8 1`. -/
theorem EB8_one_of_EBlockB8K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : K2pTh3Close.EBlockB8K1 p) :
    BerndtPilot6.EB8 1 p := by
  have he8 : BerndtPilot5.e8c ((p : ℕ) : ZMod 8) = 1 := by
    rw [BerndtPilot5.e8c_natCast,
      if_pos (BerndtPilot7.not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3))]
  unfold BerndtPilot6.EB8
  rw [Nat.one_mul, K2pTh3Close.chiP_eight_eq_one p hp8, he8,
    K2pTh3Close.chi8C_seven p hp8]
  unfold K2pTh3Close.EBlockB8K1 at h
  rw [h]
  ring

/-- Эквивалентность `EB8 1 ↔ EBlockB8K1` при p ≡ 7 (mod 8). -/
theorem EB8_one_iff_EBlockB8K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    BerndtPilot6.EB8 1 p ↔ K2pTh3Close.EBlockB8K1 p :=
  ⟨EBlockB8K1_of_EB8_one p hp8, EB8_one_of_EBlockB8K1 p hp8⟩

/-- `EBAssembly ⇒ EBlockB8K1` (p ≡ 7 mod 8) — через сшивку. -/
theorem EBlockB8K1_of_EBAssembly (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : BerndtPilot6.EBAssembly p) :
    K2pTh3Close.EBlockB8K1 p := by
  obtain ⟨-, h8, -⟩ := (EBAssembly_iff_EblockB1 p).mp h
  exact EBlockB8K1_of_EblockB1_b8 p hp8 h8

/-- **`EBAssembly ⇒ Th3Remainder`** (p ≡ 7 mod 8): склейка E-блока кирпичей 6/7
с эквивалентностью `th3_remainder_iff_EBlock` файла `k2p_th3_close`. -/
theorem th3_remainder_of_EBAssembly (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : BerndtPilot6.EBAssembly p) :
    K2pTh3.Th3Remainder p :=
  K2pTh3Close.th3_remainder_of_EBlock p hp8 (EBlockB8K1_of_EBAssembly p hp8 h)

section Showcases

local instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance : Fact (43 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
local instance : Fact (47 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by norm_num⟩
local instance : Fact (59 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

-- ============================================================
-- §1. ЧИСЛОВЫЕ ВХОДЫ НОВЫХ ПРОСТЫХ (p = 43, 47, 59, 71)
-- ============================================================

-- ------ p = 43 -------------------------------------------------------------------

/-- S1(43) = Σ_{a<43} χ_{43}(a)·a = −43 (ядро Lean). -/
theorem ssum_dirichlet_fortythree : XAltHminus.dirichletSum 43 = -43 := by decide

/-- S2(43) = Σ_{a<344} χ_{−344}(a)·a = −3440 (ядро Lean). -/
theorem ssum_chi2p_fortythree :
    (∑ i ∈ Finset.range (8 * 43), K2pGround.chi2p 43 (i : ℤ) * (i : ℤ)) = -3440 := by
  decide

/-- S5(43) = Σ_{a<215} χ_{−215}(a)·a = −3010 (ядро Lean). -/
theorem ssum_chi5p_fortythree :
    (∑ i ∈ Finset.range (5 * 43), K5pGround.chi5p 43 (i : ℤ) * (i : ℤ)) = -3010 := by
  decide

/-- **НОВОЕ**: h₁(43) = h(−43) = 1 (форма Дирихле `−S1/43`). -/
theorem h1_val_fortythree_cl : OctalClose.h1 43 = 1 := by
  rw [OctalClose.h1_eq_dirichlet 43 (by norm_num)]
  unfold OctalClose.h1Dirichlet
  rw [ssum_dirichlet_fortythree]
  norm_num

/-- Алиас `h₁(43) = 1` (голова `BerndtPilot3.h1`). -/
theorem h1_val_fortythree : BerndtPilot3.h1 43 = 1 := h1_val_fortythree_cl

/-- Алиас `h₁(43) = 1` (голова `BerndtPilot2.h1`). -/
theorem h1_val_fortythree_2 : BerndtPilot2.h1 43 = 1 := h1_val_fortythree_cl

/-- **НОВОЕ**: h₂(43) = h(−8·43) = h(−344) = 10 = −S2/344 (🏆 `K2pFinal.main_theorem_K2p`). -/
theorem h2_val_fortythree : BerndtPilot2.h2 43 = 10 := by
  show ((NumberField.classNumber (K2pGround.K2P 43) : ℕ) : ℚ) = 10
  have hC : (NumberField.classNumber (K2pGround.K2P 43) : ℂ) = 10 := by
    rw [K2pFinal.main_theorem_K2p (p := 43)]
    have hbridge : K2pFinal.hMinus2P 43
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 43 % 4 = 3)) =
        K2pFinal.hMinus2P 43 (by norm_num) :=
      congrArg (fun (hp2 : (43 : ℕ) ≠ 2) => K2pFinal.hMinus2P 43 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    unfold K2pFinal.hMinus2P
    rw [K2pFinal.Ssum_chi2p_eq_zsum 43 (by norm_num), ssum_chi2p_fortythree]
    norm_num
  exact_mod_cast hC

/-- **НОВОЕ**: h₅(43) = h(−5·43) = h(−215) = 14 = −S5/215 (🏆 `K5pFinal.main_theorem_K5p`). -/
theorem h5_val_fortythree_cl : OctalClose.h2 43 = 14 := by
  show ((NumberField.classNumber (K5pGround.K5P 43) : ℕ) : ℚ) = 14
  have hC : (NumberField.classNumber (K5pGround.K5P 43) : ℂ) = 14 := by
    rw [K5pFinal.main_theorem_K5p (p := 43)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 43 (by norm_num), ssum_chi5p_fortythree]
    norm_num
  exact_mod_cast hC

/-- Алиас `h₅(43) = 14` (голова `BerndtPilot3.h5`). -/
theorem h5_val_fortythree : BerndtPilot3.h5 43 = 14 := h5_val_fortythree_cl

-- ------ p = 47 (h₁, h₂ — переиспользование линии K2P-TH3-CLOSE) -----------------

/-- S5(47) = Σ_{a<235} χ_{−235}(a)·a = −470 (ядро Lean). -/
theorem ssum_chi5p_fortyseven :
    (∑ i ∈ Finset.range (5 * 47), K5pGround.chi5p 47 (i : ℤ) * (i : ℤ)) = -470 := by
  decide

/-- h₁(47) = h(−47) = 5 (пере-экспорт `K2pTh3Close.h1_fortyseven`; форма
Дирихле `−S1/47`, S1 = −235). -/
theorem h1_val_fortyseven_cl : OctalClose.h1 47 = 5 :=
  show OctalClose.h1 47 = 5 from K2pTh3Close.h1_fortyseven

/-- Алиас `h₁(47) = 5` (голова `BerndtPilot3.h1`). -/
theorem h1_val_fortyseven : BerndtPilot3.h1 47 = 5 := h1_val_fortyseven_cl

/-- Алиас `h₁(47) = 5` (голова `BerndtPilot2.h1`). -/
theorem h1_val_fortyseven_2 : BerndtPilot2.h1 47 = 5 := h1_val_fortyseven_cl

/-- h₂(47) = h(−8·47) = h(−376) = 8 (пере-экспорт `K2pTh3Close.h2_fortyseven`). -/
theorem h2_val_fortyseven : BerndtPilot2.h2 47 = 8 :=
  show BerndtPilot2.h2 47 = 8 from K2pTh3Close.h2_fortyseven

/-- **НОВОЕ**: h₅(47) = h(−5·47) = h(−235) = 2 = −S5/235 (🏆 `K5pFinal.main_theorem_K5p`). -/
theorem h5_val_fortyseven_cl : OctalClose.h2 47 = 2 := by
  show ((NumberField.classNumber (K5pGround.K5P 47) : ℕ) : ℚ) = 2
  have hC : (NumberField.classNumber (K5pGround.K5P 47) : ℂ) = 2 := by
    rw [K5pFinal.main_theorem_K5p (p := 47)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 47 (by norm_num), ssum_chi5p_fortyseven]
    norm_num
  exact_mod_cast hC

/-- Алиас `h₅(47) = 2` (голова `BerndtPilot3.h5`). -/
theorem h5_val_fortyseven : BerndtPilot3.h5 47 = 2 := h5_val_fortyseven_cl

-- ------ p = 59 -------------------------------------------------------------------

/-- S1(59) = Σ_{a<59} χ_{59}(a)·a = −177 (ядро Lean). -/
theorem ssum_dirichlet_fiftynine : XAltHminus.dirichletSum 59 = -177 := by decide

/-- S2(59) = Σ_{a<472} χ_{−472}(a)·a = −2832 (ядро Lean). -/
theorem ssum_chi2p_fiftynine :
    (∑ i ∈ Finset.range (8 * 59), K2pGround.chi2p 59 (i : ℤ) * (i : ℤ)) = -2832 := by
  decide

/-- S5(59) = Σ_{a<295} χ_{−295}(a)·a = −2360 (ядро Lean). -/
theorem ssum_chi5p_fiftynine :
    (∑ i ∈ Finset.range (5 * 59), K5pGround.chi5p 59 (i : ℤ) * (i : ℤ)) = -2360 := by
  decide

/-- **НОВОЕ**: h₁(59) = h(−59) = 3. -/
theorem h1_val_fiftynine_cl : OctalClose.h1 59 = 3 := by
  rw [OctalClose.h1_eq_dirichlet 59 (by norm_num)]
  unfold OctalClose.h1Dirichlet
  rw [ssum_dirichlet_fiftynine]
  norm_num

/-- Алиас `h₁(59) = 3` (голова `BerndtPilot3.h1`). -/
theorem h1_val_fiftynine : BerndtPilot3.h1 59 = 3 := h1_val_fiftynine_cl

/-- Алиас `h₁(59) = 3` (голова `BerndtPilot2.h1`). -/
theorem h1_val_fiftynine_2 : BerndtPilot2.h1 59 = 3 := h1_val_fiftynine_cl

/-- **НОВОЕ**: h₂(59) = h(−8·59) = h(−472) = 6 = −S2/472 (🏆 `K2pFinal.main_theorem_K2p`). -/
theorem h2_val_fiftynine : BerndtPilot2.h2 59 = 6 := by
  show ((NumberField.classNumber (K2pGround.K2P 59) : ℕ) : ℚ) = 6
  have hC : (NumberField.classNumber (K2pGround.K2P 59) : ℂ) = 6 := by
    rw [K2pFinal.main_theorem_K2p (p := 59)]
    have hbridge : K2pFinal.hMinus2P 59
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 59 % 4 = 3)) =
        K2pFinal.hMinus2P 59 (by norm_num) :=
      congrArg (fun (hp2 : (59 : ℕ) ≠ 2) => K2pFinal.hMinus2P 59 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    unfold K2pFinal.hMinus2P
    rw [K2pFinal.Ssum_chi2p_eq_zsum 59 (by norm_num), ssum_chi2p_fiftynine]
    norm_num
  exact_mod_cast hC

/-- **НОВОЕ**: h₅(59) = h(−5·59) = h(−295) = 8 = −S5/295 (🏆 `K5pFinal.main_theorem_K5p`). -/
theorem h5_val_fiftynine_cl : OctalClose.h2 59 = 8 := by
  show ((NumberField.classNumber (K5pGround.K5P 59) : ℕ) : ℚ) = 8
  have hC : (NumberField.classNumber (K5pGround.K5P 59) : ℂ) = 8 := by
    rw [K5pFinal.main_theorem_K5p (p := 59)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 59 (by norm_num), ssum_chi5p_fiftynine]
    norm_num
  exact_mod_cast hC

/-- Алиас `h₅(59) = 8` (голова `BerndtPilot3.h5`). -/
theorem h5_val_fiftynine : BerndtPilot3.h5 59 = 8 := h5_val_fiftynine_cl

-- ------ p = 71 (h₁, h₂ — переиспользование линии K2P-TH3-CLOSE) -----------------

/-- S5(71) = Σ_{a<355} χ_{−355}(a)·a = −1420 (ядро Lean). -/
theorem ssum_chi5p_seventyone :
    (∑ i ∈ Finset.range (5 * 71), K5pGround.chi5p 71 (i : ℤ) * (i : ℤ)) = -1420 := by
  decide

/-- h₁(71) = h(−71) = 7 (пере-экспорт `K2pTh3Close.h1_seventyone`; S1 = −497). -/
theorem h1_val_seventyone_cl : OctalClose.h1 71 = 7 :=
  show OctalClose.h1 71 = 7 from K2pTh3Close.h1_seventyone

/-- Алиас `h₁(71) = 7` (голова `BerndtPilot3.h1`). -/
theorem h1_val_seventyone : BerndtPilot3.h1 71 = 7 := h1_val_seventyone_cl

/-- Алиас `h₁(71) = 7` (голова `BerndtPilot2.h1`). -/
theorem h1_val_seventyone_2 : BerndtPilot2.h1 71 = 7 := h1_val_seventyone_cl

/-- h₂(71) = h(−8·71) = h(−568) = 4 (пере-экспорт `K2pTh3Close.h2_seventyone`). -/
theorem h2_val_seventyone : BerndtPilot2.h2 71 = 4 :=
  show BerndtPilot2.h2 71 = 4 from K2pTh3Close.h2_seventyone

/-- **НОВОЕ**: h₅(71) = h(−5·71) = h(−355) = 4 = −S5/355 (🏆 `K5pFinal.main_theorem_K5p`). -/
theorem h5_val_seventyone_cl : OctalClose.h2 71 = 4 := by
  show ((NumberField.classNumber (K5pGround.K5P 71) : ℕ) : ℚ) = 4
  have hC : (NumberField.classNumber (K5pGround.K5P 71) : ℂ) = 4 := by
    rw [K5pFinal.main_theorem_K5p (p := 71)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 71 (by norm_num), ssum_chi5p_seventyone]
    norm_num
  exact_mod_cast hC

/-- Алиас `h₅(71) = 4` (голова `BerndtPilot3.h5`). -/
theorem h5_val_seventyone : BerndtPilot3.h5 71 = 4 := h5_val_seventyone_cl

-- ------ значения χ новых простых (ℂ-форма; всё ядром) ---------------------------

theorem chi_fortythree_two : ((chi 43 2 : ℤ) : ℂ) = -1 := by
  rw [show chi 43 2 = -1 by decide]; norm_num
theorem chi_fortythree_five : ((chi 43 5 : ℤ) : ℂ) = -1 := by
  rw [show chi 43 5 = -1 by decide]; norm_num
theorem chi_fortythree_eight : ((chi 43 8 : ℤ) : ℂ) = -1 := by
  rw [show chi 43 8 = -1 by decide]; norm_num
theorem chi_fortythree_ten : ((chi 43 10 : ℤ) : ℂ) = 1 := by
  rw [show chi 43 10 = 1 by decide]; norm_num

theorem chi_fortyseven_two : ((chi 47 2 : ℤ) : ℂ) = 1 := by
  rw [show chi 47 2 = 1 by decide]; norm_num
theorem chi_fortyseven_five : ((chi 47 5 : ℤ) : ℂ) = -1 := by
  rw [show chi 47 5 = -1 by decide]; norm_num
theorem chi_fortyseven_eight : ((chi 47 8 : ℤ) : ℂ) = 1 := by
  rw [show chi 47 8 = 1 by decide]; norm_num
theorem chi_fortyseven_ten : ((chi 47 10 : ℤ) : ℂ) = -1 := by
  rw [show chi 47 10 = -1 by decide]; norm_num

theorem chi_fiftynine_two : ((chi 59 2 : ℤ) : ℂ) = -1 := by
  rw [show chi 59 2 = -1 by decide]; norm_num
theorem chi_fiftynine_five : ((chi 59 5 : ℤ) : ℂ) = 1 := by
  rw [show chi 59 5 = 1 by decide]; norm_num
theorem chi_fiftynine_eight : ((chi 59 8 : ℤ) : ℂ) = -1 := by
  rw [show chi 59 8 = -1 by decide]; norm_num
theorem chi_fiftynine_ten : ((chi 59 10 : ℤ) : ℂ) = -1 := by
  rw [show chi 59 10 = -1 by decide]; norm_num

theorem chi_seventyone_two : ((chi 71 2 : ℤ) : ℂ) = 1 := by
  rw [show chi 71 2 = 1 by decide]; norm_num
theorem chi_seventyone_five : ((chi 71 5 : ℤ) : ℂ) = 1 := by
  rw [show chi 71 5 = 1 by decide]; norm_num
theorem chi_seventyone_eight : ((chi 71 8 : ℤ) : ℂ) = 1 := by
  rw [show chi 71 8 = 1 by decide]; norm_num
theorem chi_seventyone_ten : ((chi 71 10 : ℤ) : ℂ) = 1 := by
  rw [show chi 71 10 = 1 by decide]; norm_num

-- ------ значения χ в ℚ-форме (для δ-витрин §4) --------------------------------

theorem chi_fortythree_two_q : (chi 43 2 : ℚ) = -1 := by
  rw [show chi 43 2 = -1 by decide]; norm_num
theorem chi_fortythree_five_q : (chi 43 5 : ℚ) = -1 := by
  rw [show chi 43 5 = -1 by decide]; norm_num
theorem chi_fortythree_ten_q : (chi 43 10 : ℚ) = 1 := by
  rw [show chi 43 10 = 1 by decide]; norm_num

theorem chi_fortyseven_two_q : (chi 47 2 : ℚ) = 1 := by
  rw [show chi 47 2 = 1 by decide]; norm_num
theorem chi_fortyseven_five_q : (chi 47 5 : ℚ) = -1 := by
  rw [show chi 47 5 = -1 by decide]; norm_num
theorem chi_fortyseven_ten_q : (chi 47 10 : ℚ) = -1 := by
  rw [show chi 47 10 = -1 by decide]; norm_num

theorem chi_fiftynine_two_q : (chi 59 2 : ℚ) = -1 := by
  rw [show chi 59 2 = -1 by decide]; norm_num
theorem chi_fiftynine_five_q : (chi 59 5 : ℚ) = 1 := by
  rw [show chi 59 5 = 1 by decide]; norm_num
theorem chi_fiftynine_ten_q : (chi 59 10 : ℚ) = -1 := by
  rw [show chi 59 10 = -1 by decide]; norm_num

theorem chi_seventyone_two_q : (chi 71 2 : ℚ) = 1 := by
  rw [show chi 71 2 = 1 by decide]; norm_num
theorem chi_seventyone_five_q : (chi 71 5 : ℚ) = 1 := by
  rw [show chi 71 5 = 1 by decide]; norm_num
theorem chi_seventyone_ten_q : (chi 71 10 : ℚ) = 1 := by
  rw [show chi 71 10 = 1 by decide]; norm_num

-- ------ B-числа новых простых ----------------------------------------------------

theorem BchiPsi5_fortythree : BerndtPilot4.BchiPsi5 43 = -14 := by
  rw [BerndtPilot4.BchiPsi_five_eq_neg_h2 43, h5_val_fortythree_cl]
  norm_num
theorem BchiPsi5_fortyseven : BerndtPilot4.BchiPsi5 47 = -2 := by
  rw [BerndtPilot4.BchiPsi_five_eq_neg_h2 47, h5_val_fortyseven_cl]
  norm_num
theorem BchiPsi5_fiftynine : BerndtPilot4.BchiPsi5 59 = -8 := by
  rw [BerndtPilot4.BchiPsi_five_eq_neg_h2 59, h5_val_fiftynine_cl]
  norm_num
theorem BchiPsi5_seventyone : BerndtPilot4.BchiPsi5 71 = -4 := by
  rw [BerndtPilot4.BchiPsi_five_eq_neg_h2 71, h5_val_seventyone_cl]
  norm_num

theorem BchiPsi8_fortythree : BerndtPilot4.BchiPsi8 43 = -10 := by
  rw [BerndtPilot4.BchiPsi_eight_eq_neg_h2 43, h2_val_fortythree]
  norm_num
theorem BchiPsi8_fortyseven : BerndtPilot4.BchiPsi8 47 = -8 := by
  rw [BerndtPilot4.BchiPsi_eight_eq_neg_h2 47, h2_val_fortyseven]
  norm_num
theorem BchiPsi8_fiftynine : BerndtPilot4.BchiPsi8 59 = -6 := by
  rw [BerndtPilot4.BchiPsi_eight_eq_neg_h2 59, h2_val_fiftynine]
  norm_num
theorem BchiPsi8_seventyone : BerndtPilot4.BchiPsi8 71 = -4 := by
  rw [BerndtPilot4.BchiPsi_eight_eq_neg_h2 71, h2_val_seventyone]
  norm_num

theorem BchiPsi5_zero_fortythree : BerndtPilot7.BchiPsi5_zero 43 = -2 := by
  rw [BerndtPilot7.BchiPsi5_zero_eq 43 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl,
    BerndtPilot7.chiP_eq_chi_cast 43 5, chi_fortythree_five]
  norm_num
theorem BchiPsi5_zero_fortyseven : BerndtPilot7.BchiPsi5_zero 47 = -10 := by
  rw [BerndtPilot7.BchiPsi5_zero_eq 47 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl,
    BerndtPilot7.chiP_eq_chi_cast 47 5, chi_fortyseven_five]
  norm_num
theorem BchiPsi5_zero_fiftynine : BerndtPilot7.BchiPsi5_zero 59 = 0 := by
  rw [BerndtPilot7.BchiPsi5_zero_eq 59 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl,
    BerndtPilot7.chiP_eq_chi_cast 59 5, chi_fiftynine_five]
  norm_num
theorem BchiPsi5_zero_seventyone : BerndtPilot7.BchiPsi5_zero 71 = 0 := by
  rw [BerndtPilot7.BchiPsi5_zero_eq 71 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl,
    BerndtPilot7.chiP_eq_chi_cast 71 5, chi_seventyone_five]
  norm_num

theorem BchiPsi8_zero_fortythree : BerndtPilot5.BchiPsi8_zero 43 = -2 := by
  rw [BerndtPilot5.BchiPsi8_zero_eq 43 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl,
    BerndtPilot7.chiP_eq_chi_cast 43 2, chi_fortythree_two]
  norm_num
theorem BchiPsi8_zero_fortyseven : BerndtPilot5.BchiPsi8_zero 47 = 0 := by
  rw [BerndtPilot5.BchiPsi8_zero_eq 47 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl,
    BerndtPilot7.chiP_eq_chi_cast 47 2, chi_fortyseven_two]
  norm_num
theorem BchiPsi8_zero_fiftynine : BerndtPilot5.BchiPsi8_zero 59 = -6 := by
  rw [BerndtPilot5.BchiPsi8_zero_eq 59 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl,
    BerndtPilot7.chiP_eq_chi_cast 59 2, chi_fiftynine_two]
  norm_num
theorem BchiPsi8_zero_seventyone : BerndtPilot5.BchiPsi8_zero 71 = 0 := by
  rw [BerndtPilot5.BchiPsi8_zero_eq 71 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl,
    BerndtPilot7.chiP_eq_chi_cast 71 2, chi_seventyone_two]
  norm_num

theorem BchiPsi10_zero_fortythree : BerndtPilot5.BchiPsi10_zero 43 = -4 := by
  rw [BerndtPilot5.BchiPsi10_zero_eq 43 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl,
    BerndtPilot7.chiP_eq_chi_cast 43 2, BerndtPilot7.chiP_eq_chi_cast 43 5,
    chi_fortythree_two, chi_fortythree_five]
  norm_num
theorem BchiPsi10_zero_fortyseven : BerndtPilot5.BchiPsi10_zero 47 = 0 := by
  rw [BerndtPilot5.BchiPsi10_zero_eq 47 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl,
    BerndtPilot7.chiP_eq_chi_cast 47 2, BerndtPilot7.chiP_eq_chi_cast 47 5,
    chi_fortyseven_two, chi_fortyseven_five]
  norm_num
theorem BchiPsi10_zero_fiftynine : BerndtPilot5.BchiPsi10_zero 59 = 0 := by
  rw [BerndtPilot5.BchiPsi10_zero_eq 59 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl,
    BerndtPilot7.chiP_eq_chi_cast 59 2, BerndtPilot7.chiP_eq_chi_cast 59 5,
    chi_fiftynine_two, chi_fiftynine_five]
  norm_num
theorem BchiPsi10_zero_seventyone : BerndtPilot5.BchiPsi10_zero 71 = 0 := by
  rw [BerndtPilot5.BchiPsi10_zero_eq 71 (by norm_num),
    BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl,
    BerndtPilot7.chiP_eq_chi_cast 71 2, BerndtPilot7.chiP_eq_chi_cast 71 5,
    chi_seventyone_two, chi_seventyone_five]
  norm_num

theorem BchiPsi10_five_fortythree : BerndtPilot5.BchiPsi10_five 43 = 0 := by
  rw [BerndtPilot5.BchiPsi10_five_eq 43 (by norm_num), BchiPsi5_fortythree,
    BerndtPilot7.chiP_eq_chi_cast 43 2, chi_fortythree_two,
    BerndtPilot5.chiP_five_two]
  norm_num
theorem BchiPsi10_five_fortyseven : BerndtPilot5.BchiPsi10_five 47 = -4 := by
  rw [BerndtPilot5.BchiPsi10_five_eq 47 (by norm_num), BchiPsi5_fortyseven,
    BerndtPilot7.chiP_eq_chi_cast 47 2, chi_fortyseven_two,
    BerndtPilot5.chiP_five_two]
  norm_num
theorem BchiPsi10_five_fiftynine : BerndtPilot5.BchiPsi10_five 59 = 0 := by
  rw [BerndtPilot5.BchiPsi10_five_eq 59 (by norm_num), BchiPsi5_fiftynine,
    BerndtPilot7.chiP_eq_chi_cast 59 2, chi_fiftynine_two,
    BerndtPilot5.chiP_five_two]
  norm_num
theorem BchiPsi10_five_seventyone : BerndtPilot5.BchiPsi10_five 71 = -8 := by
  rw [BerndtPilot5.BchiPsi10_five_eq 71 (by norm_num), BchiPsi5_seventyone,
    BerndtPilot7.chiP_eq_chi_cast 71 2, chi_seventyone_two,
    BerndtPilot5.chiP_five_two]
  norm_num

-- ============================================================
-- §2. E-БЛОК-ИНСТАНСЫ НОВЫХ ПРОСТЫХ (ядро Lean; сверка — berndt_b10_check.py)
-- ============================================================

-- ------ p = 43: база 5 -----------------------------------------------------------

/-- ВИТРИНА p = 43: `EblockB1_b5 43` (γ₅ = (−2, 5); B₀ = −2, B₅ = −14). -/
theorem EblockB1_b5_fortythree : BerndtPilot7.EblockB1_b5 43 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 43 = -2 := BchiPsi5_zero_fortythree
  constructor
  · have hg : (gamma 43 5 1 : ℂ) = -2 := by
      exact_mod_cast (show gamma 43 5 1 = -2 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 43 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 43)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 43 : ℕ) : ZMod 5) = -1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl, hB0,
      BchiPsi5_fortythree, chi_fortythree_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 43 5 2 : ℂ) = 5 := by
      exact_mod_cast (show gamma 43 5 2 = 5 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 43 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 86)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 43 : ℕ) : ZMod 5) = 1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl, hB0,
      BchiPsi5_fortythree, chi_fortythree_five, hpsi0, hpsi5]
    norm_num

-- ------ p = 43: база 8 -----------------------------------------------------------

/-- ВИТРИНА p = 43: `EblockB1_b8 43` (γ₈ = (−1, 4); B₀ = −2, B₈ = −10). -/
theorem EblockB1_b8_fortythree : BerndtPilot7.EblockB1_b8 43 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 43 = -2 := BchiPsi8_zero_fortythree
  constructor
  · have hg : (gamma 43 8 1 : ℂ) = -1 := by
      exact_mod_cast (show gamma 43 8 1 = -1 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 43 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 43)
    have h8 : K2pFinal.chi8C ((1 * 43 : ℕ) : ZMod 8) = -1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_three 43 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl, hB0,
      BchiPsi8_fortythree, chi_fortythree_eight, he, h8]
    norm_num
  · have hg : (gamma 43 8 3 : ℂ) = 4 := by
      exact_mod_cast (show gamma 43 8 3 = 4 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 43 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 129)
    have h8 : K2pFinal.chi8C ((3 * 43 : ℕ) : ZMod 8) = 1 := by
      have hh : ZMod.χ₈ ((129 : ℕ) : ZMod 8) = 1 := by decide
      show ((ZMod.χ₈ ((129 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl, hB0,
      BchiPsi8_fortythree, chi_fortythree_eight, he, h8]
    norm_num

-- ------ p = 43: база 10 ----------------------------------------------------------

/-- ВИТРИНА p = 43: `EblockB1_b10 43` (γ₁₀ = (0, 0); B₀ = −4, B₅⁽¹⁰⁾ = 0). -/
theorem EblockB1_b10_fortythree : BerndtPilot7.EblockB1_b10 43 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 43 = -4 := BchiPsi10_zero_fortythree
  have hB5 : BerndtPilot5.BchiPsi10_five 43 = 0 := BchiPsi10_five_fortythree
  constructor
  · have hg : (gamma 43 10 1 : ℂ) = 0 := by
      exact_mod_cast (show gamma 43 10 1 = 0 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 43 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 43) (by decide : ¬ 5 ∣ 43)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 43 : ℕ) : ZMod 10) = -1 := by
      rw [one_mul]
      have hu : IsUnit ((43 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 43).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl, hB0, hB5,
      chi_fortythree_ten, he, hpsi]
    norm_num
  · have hg : (gamma 43 10 3 : ℂ) = 0 := by
      exact_mod_cast (show gamma 43 10 3 = 0 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 43 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 129) (by decide : ¬ 5 ∣ 129)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 43 : ℕ) : ZMod 10) = 1 := by
      have hu : IsUnit ((129 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 129).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((129 : ℕ) : ZMod 10) = 1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 43 (by norm_num), h1_val_fortythree_cl, hB0, hB5,
      chi_fortythree_ten, he, hpsi]
    norm_num

-- ------ p = 47: база 5 -----------------------------------------------------------

/-- ВИТРИНА p = 47: `EblockB1_b5 47` (γ₅ = (7, 8); B₀ = −10, B₅ = −2). -/
theorem EblockB1_b5_fortyseven : BerndtPilot7.EblockB1_b5 47 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 47 = -10 := BchiPsi5_zero_fortyseven
  constructor
  · have hg : (gamma 47 5 1 : ℂ) = 7 := by
      exact_mod_cast (show gamma 47 5 1 = 7 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 47 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 47)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 47 : ℕ) : ZMod 5) = -1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl, hB0,
      BchiPsi5_fortyseven, chi_fortyseven_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 47 5 2 : ℂ) = 8 := by
      exact_mod_cast (show gamma 47 5 2 = 8 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 47 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 94)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 47 : ℕ) : ZMod 5) = 1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl, hB0,
      BchiPsi5_fortyseven, chi_fortyseven_five, hpsi0, hpsi5]
    norm_num

-- ------ p = 47: база 8 -----------------------------------------------------------

/-- ВИТРИНА p = 47: `EblockB1_b8 47` (γ₈ = (3, 7); B₀ = 0, B₈ = −8). -/
theorem EblockB1_b8_fortyseven : BerndtPilot7.EblockB1_b8 47 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 47 = 0 := BchiPsi8_zero_fortyseven
  constructor
  · have hg : (gamma 47 8 1 : ℂ) = 3 := by
      exact_mod_cast (show gamma 47 8 1 = 3 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 47 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 47)
    have h8 : K2pFinal.chi8C ((1 * 47 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_seven 47 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl, hB0,
      BchiPsi8_fortyseven, chi_fortyseven_eight, he, h8]
    norm_num
  · have hg : (gamma 47 8 3 : ℂ) = 7 := by
      exact_mod_cast (show gamma 47 8 3 = 7 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 47 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 141)
    have h8 : K2pFinal.chi8C ((3 * 47 : ℕ) : ZMod 8) = -1 := by
      have hh : ZMod.χ₈ ((141 : ℕ) : ZMod 8) = -1 := by decide
      show ((ZMod.χ₈ ((141 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl, hB0,
      BchiPsi8_fortyseven, chi_fortyseven_eight, he, h8]
    norm_num

-- ------ p = 47: база 10 ----------------------------------------------------------

/-- ВИТРИНА p = 47: `EblockB1_b10 47` (γ₁₀ = (4, 6); B₀ = 0, B₅⁽¹⁰⁾ = −4). -/
theorem EblockB1_b10_fortyseven : BerndtPilot7.EblockB1_b10 47 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 47 = 0 := BchiPsi10_zero_fortyseven
  have hB5 : BerndtPilot5.BchiPsi10_five 47 = -4 := BchiPsi10_five_fortyseven
  constructor
  · have hg : (gamma 47 10 1 : ℂ) = 4 := by
      exact_mod_cast (show gamma 47 10 1 = 4 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 47 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 47) (by decide : ¬ 5 ∣ 47)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 47 : ℕ) : ZMod 10) = -1 := by
      rw [one_mul]
      have hu : IsUnit ((47 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 47).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl, hB0, hB5,
      chi_fortyseven_ten, he, hpsi]
    norm_num
  · have hg : (gamma 47 10 3 : ℂ) = 6 := by
      exact_mod_cast (show gamma 47 10 3 = 6 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 47 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 141) (by decide : ¬ 5 ∣ 141)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 47 : ℕ) : ZMod 10) = 1 := by
      have hu : IsUnit ((141 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 141).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((141 : ℕ) : ZMod 10) = 1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 47 (by norm_num), h1_val_fortyseven_cl, hB0, hB5,
      chi_fortyseven_ten, he, hpsi]
    norm_num

-- ------ p = 59: база 5 -----------------------------------------------------------

/-- ВИТРИНА p = 59: `EblockB1_b5 59` (γ₅ = (1, 5); B₀ = 0, B₅ = −8). -/
theorem EblockB1_b5_fiftynine : BerndtPilot7.EblockB1_b5 59 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 59 = 0 := BchiPsi5_zero_fiftynine
  constructor
  · have hg : (gamma 59 5 1 : ℂ) = 1 := by
      exact_mod_cast (show gamma 59 5 1 = 1 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 59 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 59)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 59 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl, hB0,
      BchiPsi5_fiftynine, chi_fiftynine_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 59 5 2 : ℂ) = 5 := by
      exact_mod_cast (show gamma 59 5 2 = 5 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 59 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 118)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 59 : ℕ) : ZMod 5) = -1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl, hB0,
      BchiPsi5_fiftynine, chi_fiftynine_five, hpsi0, hpsi5]
    norm_num

-- ------ p = 59: база 8 -----------------------------------------------------------

/-- ВИТРИНА p = 59: `EblockB1_b8 59` (γ₈ = (3, 6); B₀ = −6, B₈ = −6). -/
theorem EblockB1_b8_fiftynine : BerndtPilot7.EblockB1_b8 59 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 59 = -6 := BchiPsi8_zero_fiftynine
  constructor
  · have hg : (gamma 59 8 1 : ℂ) = 3 := by
      exact_mod_cast (show gamma 59 8 1 = 3 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 59 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 59)
    have h8 : K2pFinal.chi8C ((1 * 59 : ℕ) : ZMod 8) = -1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_three 59 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl, hB0,
      BchiPsi8_fiftynine, chi_fiftynine_eight, he, h8]
    norm_num
  · have hg : (gamma 59 8 3 : ℂ) = 6 := by
      exact_mod_cast (show gamma 59 8 3 = 6 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 59 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 177)
    have h8 : K2pFinal.chi8C ((3 * 59 : ℕ) : ZMod 8) = 1 := by
      have hh : ZMod.χ₈ ((177 : ℕ) : ZMod 8) = 1 := by decide
      show ((ZMod.χ₈ ((177 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl, hB0,
      BchiPsi8_fiftynine, chi_fiftynine_eight, he, h8]
    norm_num

-- ------ p = 59: база 10 ----------------------------------------------------------

/-- ВИТРИНА p = 59: `EblockB1_b10 59` (γ₁₀ = (3, 3); B₀ = 0, B₅⁽¹⁰⁾ = 0). -/
theorem EblockB1_b10_fiftynine : BerndtPilot7.EblockB1_b10 59 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 59 = 0 := BchiPsi10_zero_fiftynine
  have hB5 : BerndtPilot5.BchiPsi10_five 59 = 0 := BchiPsi10_five_fiftynine
  constructor
  · have hg : (gamma 59 10 1 : ℂ) = 3 := by
      exact_mod_cast (show gamma 59 10 1 = 3 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 59 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 59) (by decide : ¬ 5 ∣ 59)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 59 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      have hu : IsUnit ((59 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 59).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl, hB0, hB5,
      chi_fiftynine_ten, he, hpsi]
    norm_num
  · have hg : (gamma 59 10 3 : ℂ) = 3 := by
      exact_mod_cast (show gamma 59 10 3 = 3 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 59 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 177) (by decide : ¬ 5 ∣ 177)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 59 : ℕ) : ZMod 10) = -1 := by
      have hu : IsUnit ((177 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 177).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((177 : ℕ) : ZMod 10) = -1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 59 (by norm_num), h1_val_fiftynine_cl, hB0, hB5,
      chi_fiftynine_ten, he, hpsi]
    norm_num

-- ------ p = 71: база 5 -----------------------------------------------------------

/-- ВИТРИНА p = 71: `EblockB1_b5 71` (γ₅ = (6, 8); B₀ = 0, B₅ = −4). -/
theorem EblockB1_b5_seventyone : BerndtPilot7.EblockB1_b5 71 := by
  have hB0 : BerndtPilot7.BchiPsi5_zero 71 = 0 := BchiPsi5_zero_seventyone
  constructor
  · have hg : (gamma 71 5 1 : ℂ) = 6 := by
      exact_mod_cast (show gamma 71 5 1 = 6 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 71 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 71)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 71 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl, hB0,
      BchiPsi5_seventyone, chi_seventyone_five, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 71 5 2 : ℂ) = 8 := by
      exact_mod_cast (show gamma 71 5 2 = 8 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 71 : ℕ) : ZMod 5) = 1 := by
      exact BerndtPilot7.e5c_eq_one (by decide : ¬ 5 ∣ 142)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 71 : ℕ) : ZMod 5) = -1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl, hB0,
      BchiPsi5_seventyone, chi_seventyone_five, hpsi0, hpsi5]
    norm_num

-- ------ p = 71: база 8 -----------------------------------------------------------

/-- ВИТРИНА p = 71: `EblockB1_b8 71` (γ₈ = (6, 8); B₀ = 0, B₈ = −4). -/
theorem EblockB1_b8_seventyone : BerndtPilot7.EblockB1_b8 71 := by
  have hB0 : BerndtPilot5.BchiPsi8_zero 71 = 0 := BchiPsi8_zero_seventyone
  constructor
  · have hg : (gamma 71 8 1 : ℂ) = 6 := by
      exact_mod_cast (show gamma 71 8 1 = 6 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 71 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 71)
    have h8 : K2pFinal.chi8C ((1 * 71 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact BerndtPilot7.chi8C_natCast_of_mod8_seven 71 (by norm_num)
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl, hB0,
      BchiPsi8_seventyone, chi_seventyone_eight, he, h8]
    norm_num
  · have hg : (gamma 71 8 3 : ℂ) = 8 := by
      exact_mod_cast (show gamma 71 8 3 = 8 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 71 : ℕ) : ZMod 8) = 1 := by
      exact BerndtPilot7.e8c_eq_one (by decide : ¬ 2 ∣ 213)
    have h8 : K2pFinal.chi8C ((3 * 71 : ℕ) : ZMod 8) = -1 := by
      have hh : ZMod.χ₈ ((213 : ℕ) : ZMod 8) = -1 := by decide
      show ((ZMod.χ₈ ((213 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
      rw [hh]; norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl, hB0,
      BchiPsi8_seventyone, chi_seventyone_eight, he, h8]
    norm_num

-- ------ p = 71: база 10 ----------------------------------------------------------

/-- ВИТРИНА p = 71: `EblockB1_b10 71` (γ₁₀ = (5, 9); B₀ = 0, B₅⁽¹⁰⁾ = −8). -/
theorem EblockB1_b10_seventyone : BerndtPilot7.EblockB1_b10 71 := by
  have hB0 : BerndtPilot5.BchiPsi10_zero 71 = 0 := BchiPsi10_zero_seventyone
  have hB5 : BerndtPilot5.BchiPsi10_five 71 = -8 := BchiPsi10_five_seventyone
  constructor
  · have hg : (gamma 71 10 1 : ℂ) = 5 := by
      exact_mod_cast (show gamma 71 10 1 = 5 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 71 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 71) (by decide : ¬ 5 ∣ 71)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 71 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]
      have hu : IsUnit ((71 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 71).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl, hB0, hB5,
      chi_seventyone_ten, he, hpsi]
    norm_num
  · have hg : (gamma 71 10 3 : ℂ) = 9 := by
      exact_mod_cast (show gamma 71 10 3 = 9 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 71 : ℕ) : ZMod 10) = 1 := by
      exact BerndtPilot7.e10c_eq_one (by decide : ¬ 2 ∣ 213) (by decide : ¬ 5 ∣ 213)
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 71 : ℕ) : ZMod 10) = -1 := by
      have hu : IsUnit ((213 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 213).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((213 : ℕ) : ZMod 10) = -1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, BerndtPilot7.Bchi_eq_neg_h1 71 (by norm_num), h1_val_seventyone_cl, hB0, hB5,
      chi_seventyone_ten, he, hpsi]
    norm_num

-- ============================================================
-- §3. ПОЛНЫЙ КОНВЕЙЕР: E-БЛОК ⇒ Th 7.1 / Th 8.1 (новые p)
-- ============================================================

theorem berndt_b8_fortythree_via_Eblock : BerndtPilot2.BerndtTh71_b8 43 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 43 (by norm_num) EblockB1_b8_fortythree

theorem berndt_b8_fortyseven_via_Eblock : BerndtPilot2.BerndtTh71_b8 47 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 47 (by norm_num) EblockB1_b8_fortyseven

theorem berndt_b8_fiftynine_via_Eblock : BerndtPilot2.BerndtTh71_b8 59 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 59 (by norm_num) EblockB1_b8_fiftynine

theorem berndt_b8_seventyone_via_Eblock : BerndtPilot2.BerndtTh71_b8 71 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 71 (by norm_num) EblockB1_b8_seventyone

theorem berndt_b10_fortythree_via_Eblock : BerndtPilot3.BerndtTh81_b10 43 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 43 (by norm_num) EblockB1_b5_fortythree
    EblockB1_b10_fortythree

theorem berndt_b10_fortyseven_via_Eblock : BerndtPilot3.BerndtTh81_b10 47 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 47 (by norm_num) EblockB1_b5_fortyseven
    EblockB1_b10_fortyseven

theorem berndt_b10_fiftynine_via_Eblock : BerndtPilot3.BerndtTh81_b10 59 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 59 (by norm_num) EblockB1_b5_fiftynine
    EblockB1_b10_fiftynine

theorem berndt_b10_seventyone_via_Eblock : BerndtPilot3.BerndtTh81_b10 71 :=
  BerndtPilot7.BerndtTh81_b10_of_Eblock 71 (by norm_num) EblockB1_b5_seventyone
    EblockB1_b10_seventyone

/-- ВИТРИНА: `EBAssembly 43` (интерфейс кирпича 6) из E-блок-инстансов. -/
theorem EBAssembly_fortythree : BerndtPilot6.EBAssembly 43 :=
  (EBAssembly_iff_EblockB1 43).mpr
    ⟨EblockB1_b5_fortythree, EblockB1_b8_fortythree, EblockB1_b10_fortythree⟩

theorem main_goals_fortythree_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 43 ∧ BerndtPilot2.BerndtTh71_b8 43 :=
  main_goals_of_EBAssembly 43 (by norm_num) EBAssembly_fortythree

/-- ВИТРИНА: `EBAssembly 47`. -/
theorem EBAssembly_fortyseven : BerndtPilot6.EBAssembly 47 :=
  (EBAssembly_iff_EblockB1 47).mpr
    ⟨EblockB1_b5_fortyseven, EblockB1_b8_fortyseven, EblockB1_b10_fortyseven⟩

theorem main_goals_fortyseven_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 47 ∧ BerndtPilot2.BerndtTh71_b8 47 :=
  main_goals_of_EBAssembly 47 (by norm_num) EBAssembly_fortyseven

/-- ВИТРИНА: `EBAssembly 59`. -/
theorem EBAssembly_fiftynine : BerndtPilot6.EBAssembly 59 :=
  (EBAssembly_iff_EblockB1 59).mpr
    ⟨EblockB1_b5_fiftynine, EblockB1_b8_fiftynine, EblockB1_b10_fiftynine⟩

theorem main_goals_fiftynine_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 59 ∧ BerndtPilot2.BerndtTh71_b8 59 :=
  main_goals_of_EBAssembly 59 (by norm_num) EBAssembly_fiftynine

/-- ВИТРИНА: `EBAssembly 71`. -/
theorem EBAssembly_seventyone : BerndtPilot6.EBAssembly 71 :=
  (EBAssembly_iff_EblockB1 71).mpr
    ⟨EblockB1_b5_seventyone, EblockB1_b8_seventyone, EblockB1_b10_seventyone⟩

theorem main_goals_seventyone_via_Eblock :
    BerndtPilot3.BerndtTh81_b10 71 ∧ BerndtPilot2.BerndtTh71_b8 71 :=
  main_goals_of_EBAssembly 71 (by norm_num) EBAssembly_seventyone

-- ============================================================
-- §4. ВИТРИНЫ: def-ЦЕЛИ GiriOctal, СУММЫ, δ-ВЕКТОРЫ, EBAssembly-ИНСТАНСЫ
-- ============================================================

-- ------ порядковые факты ---------------------------------------------------------

/-- ord₄₃(10) = 21 = (43−1)/2 (ветвь Th.1 реальна). -/
theorem orderOf_10_fortythree : orderOf (10 : ZMod 43) = (43 - 1) / 2 := by
  have h : (43 - 1) / 2 = 21 := by norm_num
  rw [h, orderOf_eq_iff (by norm_num : 0 < 21)]
  constructor
  · decide
  · intro m hm0 hm
    interval_cases m <;> decide

/-- ord₄₇(10) = 46 = 47−1 (Th.2; 10 — первообразный корень mod 47). -/
theorem orderOf_10_fortyseven : orderOf (10 : ZMod 47) = 47 - 1 := by
  have h : 47 - 1 = 46 := by norm_num
  rw [h, orderOf_eq_iff (by norm_num : 0 < 46)]
  constructor
  · decide
  · intro m hm0 hm
    interval_cases m <;> decide

/-- ord₅₉(10) = 58 = 59−1 (Th.2; 10 — первообразный корень mod 59). -/
theorem orderOf_10_fiftynine : orderOf (10 : ZMod 59) = 59 - 1 := by
  have h : 59 - 1 = 58 := by norm_num
  rw [h, orderOf_eq_iff (by norm_num : 0 < 58)]
  constructor
  · decide
  · intro m hm0 hm
    interval_cases m <;> decide

/-- ord₇₁(10) = 35 = (71−1)/2 (ветвь Th.1 реальна). -/
theorem orderOf_10_seventyone : orderOf (10 : ZMod 71) = (71 - 1) / 2 := by
  have h : (71 - 1) / 2 = 35 := by norm_num
  rw [h, orderOf_eq_iff (by norm_num : 0 < 35)]
  constructor
  · decide
  · intro m hm0 hm
    interval_cases m <;> decide

/-- ord₄₇(8) = 23 = (47−1)/2 (ветвь Th.3 реальна). -/
theorem orderOf_8_fortyseven : orderOf (8 : ZMod 47) = (47 - 1) / 2 := by
  have h : (47 - 1) / 2 = 23 := by norm_num
  rw [h, orderOf_eq_iff (by norm_num : 0 < 23)]
  constructor
  · decide
  · intro m hm0 hm
    interval_cases m <;> decide

/-- ord₇₁(8) = 35 = (71−1)/2 (ветвь Th.3 реальна). -/
theorem orderOf_8_seventyone : orderOf (8 : ZMod 71) = (71 - 1) / 2 := by
  have h : (71 - 1) / 2 = 35 := by norm_num
  rw [h, orderOf_eq_iff (by norm_num : 0 < 35)]
  constructor
  · decide
  · intro m hm0 hm
    interval_cases m <;> decide

-- ------ def-цели GiriOctal -------------------------------------------------------

/-- ВИТРИНА (p = 43, РЕАЛЬНАЯ ВЕТВЬ Th.1 при 3 mod 8): `th1_delta_goal_3mod8 43 1 14`;
гипотеза `ord₄₃(10) = 21` истинна. -/
theorem th1_delta_goal_3mod8_fortythree_via_Eblock :
    GiriOctal.th1_delta_goal_3mod8 43 1 14 := by
  have h := BerndtPilot8.th1_delta_goal_3mod8_of_BerndtTh81_b10 43
    berndt_b10_fortythree_via_Eblock
  simpa only [h1_val_fortythree, h5_val_fortythree] using h

/-- ВИТРИНА (p = 43, профиль Th.2 при 3 mod 8): гипотеза `ord₄₃(10) = 42` ЛОЖНА
(ord = 21) — «профиль, не ветвь». -/
theorem th2_delta_goal_3mod8_fortythree_via_Eblock :
    GiriOctal.th2_delta_goal_3mod8 43 1 14 := by
  have h := BerndtPilot8.th2_delta_goal_3mod8_of_BerndtTh81_b10 43
    berndt_b10_fortythree_via_Eblock
  simpa only [h1_val_fortythree, h5_val_fortythree] using h

/-- ВИТРИНА (p = 43, профиль Th.3): гипотеза `43 ≡ 7 mod 8` ложна — вакуумный профиль. -/
theorem th3_delta_goal_fortythree_via_Eblock :
    GiriOctal.th3_delta_goal 43 1 10 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 43 berndt_b8_fortythree_via_Eblock
  simpa only [h1_val_fortythree_2, h2_val_fortythree] using h

/-- ВИТРИНА (p = 47, профиль Th.1 при 7 mod 8): гипотеза `ord₄₇(10) = 23` ЛОЖНА
(ord = 46) — профиль. -/
theorem th1_delta_goal_7mod8_fortyseven_via_Eblock :
    GiriOctal.th1_delta_goal_7mod8 47 5 2 := by
  have h := BerndtPilot8.th1_delta_goal_7mod8_of_BerndtTh81_b10 47
    berndt_b10_fortyseven_via_Eblock
  simpa only [h1_val_fortyseven, h5_val_fortyseven] using h

/-- ВИТРИНА (p = 47, РЕАЛЬНАЯ ВЕТВЬ Th.2 при 7 mod 8): `th2_delta_goal_7mod8 47 5 2`. -/
theorem th2_delta_goal_7mod8_fortyseven_via_Eblock :
    GiriOctal.th2_delta_goal_7mod8 47 5 2 := by
  have h := BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10 47
    berndt_b10_fortyseven_via_Eblock
  simpa only [h1_val_fortyseven, h5_val_fortyseven] using h

/-- ВИТРИНА (p = 47, РЕАЛЬНАЯ ВЕТВЬ Th.3): `th3_delta_goal 47 5 8`
(ord₄₇(8) = 23 = (p−1)/2). -/
theorem th3_delta_goal_fortyseven_via_Eblock :
    GiriOctal.th3_delta_goal 47 5 8 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 47 berndt_b8_fortyseven_via_Eblock
  simpa only [h1_val_fortyseven_2, h2_val_fortyseven] using h

/-- ВИТРИНА (p = 59, профиль Th.1 при 3 mod 8): гипотеза `ord₅₉(10) = 29` ложна
(ord = 58) — профиль. -/
theorem th1_delta_goal_3mod8_fiftynine_via_Eblock :
    GiriOctal.th1_delta_goal_3mod8 59 3 8 := by
  have h := BerndtPilot8.th1_delta_goal_3mod8_of_BerndtTh81_b10 59
    berndt_b10_fiftynine_via_Eblock
  simpa only [h1_val_fiftynine, h5_val_fiftynine] using h

/-- ВИТРИНА (p = 59, РЕАЛЬНАЯ ВЕТВЬ Th.2 при 3 mod 8): `th2_delta_goal_3mod8 59 3 8`. -/
theorem th2_delta_goal_3mod8_fiftynine_via_Eblock :
    GiriOctal.th2_delta_goal_3mod8 59 3 8 := by
  have h := BerndtPilot8.th2_delta_goal_3mod8_of_BerndtTh81_b10 59
    berndt_b10_fiftynine_via_Eblock
  simpa only [h1_val_fiftynine, h5_val_fiftynine] using h

/-- ВИТРИНА (p = 59, профиль Th.3): гипотеза `59 ≡ 7 mod 8` ложна — вакуумный профиль. -/
theorem th3_delta_goal_fiftynine_via_Eblock :
    GiriOctal.th3_delta_goal 59 3 6 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 59 berndt_b8_fiftynine_via_Eblock
  simpa only [h1_val_fiftynine_2, h2_val_fiftynine] using h

/-- ВИТРИНА (p = 71, РЕАЛЬНАЯ ВЕТВЬ Th.1 при 7 mod 8): `th1_delta_goal_7mod8 71 7 4`. -/
theorem th1_delta_goal_7mod8_seventyone_via_Eblock :
    GiriOctal.th1_delta_goal_7mod8 71 7 4 := by
  have h := BerndtPilot8.th1_delta_goal_7mod8_of_BerndtTh81_b10 71
    berndt_b10_seventyone_via_Eblock
  simpa only [h1_val_seventyone, h5_val_seventyone] using h

/-- ВИТРИНА (p = 71, профиль Th.2 при 7 mod 8): гипотеза `ord₇₁(10) = 70` ложна
(ord = 35) — профиль. -/
theorem th2_delta_goal_7mod8_seventyone_via_Eblock :
    GiriOctal.th2_delta_goal_7mod8 71 7 4 := by
  have h := BerndtPilot8.th2_delta_goal_7mod8_of_BerndtTh81_b10 71
    berndt_b10_seventyone_via_Eblock
  simpa only [h1_val_seventyone, h5_val_seventyone] using h

/-- ВИТРИНА (p = 71, РЕАЛЬНАЯ ВЕТВЬ Th.3): `th3_delta_goal 71 7 4`
(ord₇₁(8) = 35 = (p−1)/2). -/
theorem th3_delta_goal_seventyone_via_Eblock :
    GiriOctal.th3_delta_goal 71 7 4 := by
  have h := BerndtPilot8.th3_delta_goal_of_BerndtTh71_b8 71 berndt_b8_seventyone_via_Eblock
  simpa only [h1_val_seventyone_2, h2_val_seventyone] using h

-- ------ взвешенные суммы (реальные ветви) ---------------------------------------

/-- ВИТРИНА (p = 43, ветвь Th.1): `Σ(9−2k)δ₁₀ = 9·h(−43) = 9`. -/
theorem sum9_ten_fortythree_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 43 10 k : ℚ))
      = 9 * OctalClose.h1 43 := by
  have h := GiriOctal.sum9_th1_3mod8 43 th1_delta_goal_3mod8_fortythree_via_Eblock
    (by norm_num) orderOf_10_fortythree
  rw [h, h1_val_fortythree_cl]

/-- ВИТРИНА (p = 47, ветвь Th.2): `Σ(9−2k)δ₁₀ = 11·h(−47) = 55`. -/
theorem sum11_ten_fortyseven_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 47 10 k : ℚ))
      = 11 * OctalClose.h1 47 := by
  have h := GiriOctal.sum11_th2_7mod8 47 th2_delta_goal_7mod8_fortyseven_via_Eblock
    (by norm_num) orderOf_10_fortyseven
  rw [h, h1_val_fortyseven_cl]

/-- ВИТРИНА (p = 59, ветвь Th.2): `Σ(9−2k)δ₁₀ = 11·h(−59) = 33`. -/
theorem sum11_ten_fiftynine_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 59 10 k : ℚ))
      = 11 * OctalClose.h1 59 := by
  have h := GiriOctal.sum11_th2_3mod8 59 th2_delta_goal_3mod8_fiftynine_via_Eblock
    (by norm_num) orderOf_10_fiftynine
  rw [h, h1_val_fiftynine_cl]

/-- ВИТРИНА (p = 71, ветвь Th.1): `Σ(9−2k)δ₁₀ = 9·h(−71) = 63`. -/
theorem sum9_ten_seventyone_via_Eblock :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 71 10 k : ℚ))
      = 9 * OctalClose.h1 71 := by
  have h := GiriOctal.sum9_th1_7mod8 71 th1_delta_goal_7mod8_seventyone_via_Eblock
    (by norm_num) orderOf_10_seventyone
  rw [h, h1_val_seventyone_cl]

-- ------ безусловные δ-векторы b = 10 (телескоп γ, БЕЗ гипотез о порядке) ---------

/-- ВИТРИНА p = 43: **безусловный** δ-вектор b = 10 (0, −2, 2, 5, −2). -/
theorem delta_ten_fortythree_via_Eblock :
    (delta 43 10 0 : ℚ) = 0 ∧ (delta 43 10 1 : ℚ) = -2 ∧
      (delta 43 10 2 : ℚ) = 2 ∧ (delta 43 10 3 : ℚ) = 5 ∧
      (delta 43 10 4 : ℚ) = -2 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_fortythree_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 43 hg1
  have d1 := BerndtPilot3.delta_ten_one 43 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 43 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 43 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 43 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, h1_val_fortythree, h5_val_fortythree, chi_fortythree_two_q,
      chi_fortythree_five_q, chi_fortythree_ten_q]; norm_num
  · rw [d1, h1_val_fortythree, h5_val_fortythree, chi_fortythree_two_q,
      chi_fortythree_five_q]; norm_num
  · rw [d2, h1_val_fortythree, h5_val_fortythree, chi_fortythree_two_q,
      chi_fortythree_five_q]; norm_num
  · rw [d3, h1_val_fortythree, h5_val_fortythree, chi_fortythree_two_q,
      chi_fortythree_five_q]; norm_num
  · rw [d4, h1_val_fortythree, h5_val_fortythree, chi_fortythree_two_q,
      chi_fortythree_five_q]; norm_num

/-- ВИТРИНА p = 47: **безусловный** δ-вектор b = 10 (4, 3, −1, 2, −3). -/
theorem delta_ten_fortyseven_via_Eblock :
    (delta 47 10 0 : ℚ) = 4 ∧ (delta 47 10 1 : ℚ) = 3 ∧
      (delta 47 10 2 : ℚ) = -1 ∧ (delta 47 10 3 : ℚ) = 2 ∧
      (delta 47 10 4 : ℚ) = -3 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_fortyseven_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 47 hg1
  have d1 := BerndtPilot3.delta_ten_one 47 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 47 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 47 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 47 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, h1_val_fortyseven, h5_val_fortyseven, chi_fortyseven_two_q,
      chi_fortyseven_five_q, chi_fortyseven_ten_q]; norm_num
  · rw [d1, h1_val_fortyseven, h5_val_fortyseven, chi_fortyseven_two_q,
      chi_fortyseven_five_q]; norm_num
  · rw [d2, h1_val_fortyseven, h5_val_fortyseven, chi_fortyseven_two_q,
      chi_fortyseven_five_q]; norm_num
  · rw [d3, h1_val_fortyseven, h5_val_fortyseven, chi_fortyseven_two_q,
      chi_fortyseven_five_q]; norm_num
  · rw [d4, h1_val_fortyseven, h5_val_fortyseven, chi_fortyseven_two_q,
      chi_fortyseven_five_q]; norm_num

/-- ВИТРИНА p = 59: **безусловный** δ-вектор b = 10 (3, −2, 2, 2, 4). -/
theorem delta_ten_fiftynine_via_Eblock :
    (delta 59 10 0 : ℚ) = 3 ∧ (delta 59 10 1 : ℚ) = -2 ∧
      (delta 59 10 2 : ℚ) = 2 ∧ (delta 59 10 3 : ℚ) = 2 ∧
      (delta 59 10 4 : ℚ) = 4 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_fiftynine_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 59 hg1
  have d1 := BerndtPilot3.delta_ten_one 59 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 59 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 59 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 59 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, h1_val_fiftynine, h5_val_fiftynine, chi_fiftynine_two_q,
      chi_fiftynine_five_q, chi_fiftynine_ten_q]; norm_num
  · rw [d1, h1_val_fiftynine, h5_val_fiftynine, chi_fiftynine_two_q,
      chi_fiftynine_five_q]; norm_num
  · rw [d2, h1_val_fiftynine, h5_val_fiftynine, chi_fiftynine_two_q,
      chi_fiftynine_five_q]; norm_num
  · rw [d3, h1_val_fiftynine, h5_val_fiftynine, chi_fiftynine_two_q,
      chi_fiftynine_five_q]; norm_num
  · rw [d4, h1_val_fiftynine, h5_val_fiftynine, chi_fiftynine_two_q,
      chi_fiftynine_five_q]; norm_num

/-- ВИТРИНА p = 71: **безусловный** δ-вектор b = 10 (5, 1, 3, −1, −1). -/
theorem delta_ten_seventyone_via_Eblock :
    (delta 71 10 0 : ℚ) = 5 ∧ (delta 71 10 1 : ℚ) = 1 ∧
      (delta 71 10 2 : ℚ) = 3 ∧ (delta 71 10 3 : ℚ) = -1 ∧
      (delta 71 10 4 : ℚ) = -1 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := berndt_b10_seventyone_via_Eblock
  have d0 := BerndtPilot3.delta_ten_zero 71 hg1
  have d1 := BerndtPilot3.delta_ten_one 71 hg1 hg2
  have d2 := BerndtPilot3.delta_ten_two 71 hg2 hg3
  have d3 := BerndtPilot3.delta_ten_three 71 hg3 hg4
  have d4 := BerndtPilot3.delta_ten_four 71 hg4 hg5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d0, h1_val_seventyone, h5_val_seventyone, chi_seventyone_two_q,
      chi_seventyone_five_q, chi_seventyone_ten_q]; norm_num
  · rw [d1, h1_val_seventyone, h5_val_seventyone, chi_seventyone_two_q,
      chi_seventyone_five_q]; norm_num
  · rw [d2, h1_val_seventyone, h5_val_seventyone, chi_seventyone_two_q,
      chi_seventyone_five_q]; norm_num
  · rw [d3, h1_val_seventyone, h5_val_seventyone, chi_seventyone_two_q,
      chi_seventyone_five_q]; norm_num
  · rw [d4, h1_val_seventyone, h5_val_seventyone, chi_seventyone_two_q,
      chi_seventyone_five_q]; norm_num

-- ------ δ-векторы b = 8 ----------------------------------------------------------

/-- ВИТРИНА p = 43: H8-вектор b = 8 (−1, 1, 4, −1) (общая ветвь 3 mod 8,
из входа Th 7.1; ср. численную сверку `berndt_b10_check.py`). -/
theorem delta_eight_h8_fortythree_via_Eblock :
    (delta 43 8 0 : ℚ) = -1 ∧ (delta 43 8 1 : ℚ) = 1 ∧
      (delta 43 8 2 : ℚ) = 4 ∧ (delta 43 8 3 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3⟩ :=
    BerndtPilot2.delta_eight_h8 43 berndt_b8_fortythree_via_Eblock (by norm_num)
      (by norm_num)
  simp only [h1_val_fortythree_2, h2_val_fortythree] at d0 d1 d2 d3
  norm_num at d0 d1 d2 d3
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2, by exact_mod_cast d3⟩

/-- ВИТРИНА p = 47 (РЕАЛЬНАЯ ВЕТВЬ Th.3): δ₈ = (3, 2, 2, −2). -/
theorem delta_eight_th3_fortyseven_via_Eblock :
    (delta 47 8 0 : ℚ) = 3 ∧ (delta 47 8 1 : ℚ) = 2 ∧
      (delta 47 8 2 : ℚ) = 2 ∧ (delta 47 8 3 : ℚ) = -2 := by
  obtain ⟨d0, d1, d2, d3⟩ :=
    BerndtPilot2.delta_eight_th3 47 berndt_b8_fortyseven_via_Eblock (by norm_num)
  simp only [h1_val_fortyseven_2, h2_val_fortyseven] at d0 d1 d2 d3
  norm_num at d0 d1 d2 d3
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2, by exact_mod_cast d3⟩

/-- ВИТРИНА p = 59: H8-вектор b = 8 (3, −3, 6, 3) (ветвь 3 mod 8). -/
theorem delta_eight_h8_fiftynine_via_Eblock :
    (delta 59 8 0 : ℚ) = 3 ∧ (delta 59 8 1 : ℚ) = -3 ∧
      (delta 59 8 2 : ℚ) = 6 ∧ (delta 59 8 3 : ℚ) = 3 := by
  obtain ⟨d0, d1, d2, d3⟩ :=
    BerndtPilot2.delta_eight_h8 59 berndt_b8_fiftynine_via_Eblock (by norm_num)
      (by norm_num)
  simp only [h1_val_fiftynine_2, h2_val_fiftynine] at d0 d1 d2 d3
  norm_num at d0 d1 d2 d3
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2, by exact_mod_cast d3⟩

/-- ВИТРИНА p = 71 (РЕАЛЬНАЯ ВЕТВЬ Th.3): δ₈ = (6, 1, 1, −1). -/
theorem delta_eight_th3_seventyone_via_Eblock :
    (delta 71 8 0 : ℚ) = 6 ∧ (delta 71 8 1 : ℚ) = 1 ∧
      (delta 71 8 2 : ℚ) = 1 ∧ (delta 71 8 3 : ℚ) = -1 := by
  obtain ⟨d0, d1, d2, d3⟩ :=
    BerndtPilot2.delta_eight_th3 71 berndt_b8_seventyone_via_Eblock (by norm_num)
  simp only [h1_val_seventyone_2, h2_val_seventyone] at d0 d1 d2 d3
  norm_num at d0 d1 d2 d3
  exact ⟨by exact_mod_cast d0, by exact_mod_cast d1, by exact_mod_cast d2, by exact_mod_cast d3⟩

-- ------ следствия Th.3 (ветви 7 mod 8) ------------------------------------------

/-- ВИТРИНА (p = 47, следствия Th.3): `4(n₁−n₆) = h(−94) = 8`,
`n₀+n₁−n₆−n₇ = h(−47) = 5`. -/
theorem th3_consequences_fortyseven_via_Eblock :
    4 * ((ncount 47 8 1 : ℚ) - (ncount 47 8 6 : ℚ)) = 8 ∧
      ((ncount 47 8 0 : ℚ) + (ncount 47 8 1 : ℚ) - (ncount 47 8 6 : ℚ)
        - (ncount 47 8 7 : ℚ)) = 5 := by
  obtain ⟨c1, c2⟩ :=
    BerndtPilot2.th3_consequences_of_b8 47 berndt_b8_fortyseven_via_Eblock (by norm_num)
  exact ⟨calc 4 * ((ncount 47 8 1 : ℚ) - (ncount 47 8 6 : ℚ)) = BerndtPilot2.h2 47 := c1
           _ = 8 := h2_val_fortyseven,
         calc ((ncount 47 8 0 : ℚ) + (ncount 47 8 1 : ℚ) - (ncount 47 8 6 : ℚ)
              - (ncount 47 8 7 : ℚ)) = BerndtPilot2.h1 47 := c2
           _ = 5 := h1_val_fortyseven_2⟩

/-- ВИТРИНА (p = 71, следствия Th.3): `4(n₁−n₆) = h(−142) = 4`,
`n₀+n₁−n₆−n₇ = h(−71) = 7`. -/
theorem th3_consequences_seventyone_via_Eblock :
    4 * ((ncount 71 8 1 : ℚ) - (ncount 71 8 6 : ℚ)) = 4 ∧
      ((ncount 71 8 0 : ℚ) + (ncount 71 8 1 : ℚ) - (ncount 71 8 6 : ℚ)
        - (ncount 71 8 7 : ℚ)) = 7 := by
  obtain ⟨c1, c2⟩ :=
    BerndtPilot2.th3_consequences_of_b8 71 berndt_b8_seventyone_via_Eblock (by norm_num)
  exact ⟨calc 4 * ((ncount 71 8 1 : ℚ) - (ncount 71 8 6 : ℚ)) = BerndtPilot2.h2 71 := c1
           _ = 4 := h2_val_seventyone,
         calc ((ncount 71 8 0 : ℚ) + (ncount 71 8 1 : ℚ) - (ncount 71 8 6 : ℚ)
              - (ncount 71 8 7 : ℚ)) = BerndtPilot2.h1 71 := c2
           _ = 7 := h1_val_seventyone_2⟩

-- ------ новые инстансы EBAssembly и сквозные витрины K2P-TH3 ---------------------

/-- ВИТРИНА (p = 47): скаляр Th.3 `EBlockB8K1 47` из E-блок-инстанса базы 8
(второй маршрут к `K2pTh3Close.eblock_fortyseven`). -/
theorem EBlockB8K1_fortyseven_via_Eblock : K2pTh3Close.EBlockB8K1 47 :=
  EBlockB8K1_of_EblockB1_b8 47 (by norm_num) EblockB1_b8_fortyseven

/-- ВИТРИНА (p = 47): **Th3Remainder 47 через сквозную сшивку**
`EblockB1_b8 ⇒ EBlockB8K1 ⇒ Th3Remainder` (второй маршрут к
`K2pTh3Close.eblock_fortyseven`/`remainder_fortyseven`). -/
theorem th3_remainder_fortyseven_via_Eblock : K2pTh3.Th3Remainder 47 :=
  th3_remainder_of_EBAssembly 47 (by norm_num) EBAssembly_fortyseven

/-- ВИТРИНА (p = 71): скаляр Th.3 `EBlockB8K1 71` из E-блок-инстанса базы 8. -/
theorem EBlockB8K1_seventyone_via_Eblock : K2pTh3Close.EBlockB8K1 71 :=
  EBlockB8K1_of_EblockB1_b8 71 (by norm_num) EblockB1_b8_seventyone

/-- ВИТРИНА (p = 71): **Th3Remainder 71 через сквозную сшивку**. -/
theorem th3_remainder_seventyone_via_Eblock : K2pTh3.Th3Remainder 71 :=
  th3_remainder_of_EBAssembly 71 (by norm_num) EBAssembly_seventyone

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms BerndtPilot10.EBAssembly_iff_EblockB1
#print axioms BerndtPilot10.EBlockB8K1_of_EblockB1_b8
#print axioms BerndtPilot10.main_goals_of_EBAssembly
#print axioms BerndtPilot10.h2_val_fortythree
#print axioms BerndtPilot10.h2_val_fiftynine
#print axioms BerndtPilot10.h5_val_seventyone_cl
#print axioms BerndtPilot10.EblockB1_b5_fortyseven
#print axioms BerndtPilot10.EblockB1_b8_seventyone
#print axioms BerndtPilot10.EblockB1_b10_fiftynine
#print axioms BerndtPilot10.berndt_b10_fortyseven_via_Eblock
#print axioms BerndtPilot10.sum11_ten_fortyseven_via_Eblock
#print axioms BerndtPilot10.delta_ten_seventyone_via_Eblock
#print axioms BerndtPilot10.th3_remainder_fortyseven_via_Eblock
#print axioms BerndtPilot10.EBlockB8K1_of_EB8_one
#print axioms BerndtPilot10.EB8_one_of_EBlockB8K1
#print axioms BerndtPilot10.th2_delta_goal_3mod8_fiftynine_via_Eblock
#print axioms BerndtPilot10.th3_delta_goal_seventyone_via_Eblock
#print axioms BerndtPilot10.delta_eight_th3_fortyseven_via_Eblock
#print axioms BerndtPilot10.th3_consequences_seventyone_via_Eblock
#print axioms BerndtPilot10.orderOf_10_fiftynine
#print axioms BerndtPilot10.EBAssembly_seventyone
#print axioms BerndtPilot10.h1_val_fiftynine_cl

end BerndtPilot10
