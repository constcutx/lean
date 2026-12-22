import k2p_th3_close
import berndt_pilot6
import berndt_pilot7

/-!
# k2p_th3_close2.lean — K2P-52-CHECK: №52 ревизии LEANIFY = ТОЧКА `EB8 1` серии Берндта

Задача K2P-52-CHECK (14.09.2026, вечер). Свежая локализация остатка пункта №52
(«K2p: δ-гэп — интервальные суммы Берндта (δ₀, δ₁)») ПОСЛЕ серии Берндта
(`berndt_pilot.lean … berndt_pilot9.lean`, см. `ath/docs/BERNDT_SERIES_REPORT.md`).

## Что доказывается в этом файле (всё безусловно, 0 sorry)

1. **Мост к серии Берндта**: остаточный E-блок `K2pTh3Close.EBlockB8K1` (одна
   B-суммовая идентичность SUZ'95 Eq. (6) при (b,k) = (8,1), к которой k2p_th3_close
   свёл весь скаляр Th.3) равносилен ровно точке `EB8 1` кирпича 6
   (`BerndtPilot6.EB8 1`) — `eblockB8K1_iff_EB8one`. Никаких новых допущений:
   обе стороны после трёх доказанных мостов §1 `k2p_th3_close` суть одно и то же
   уравнение `γ_{8,1} = h₁ − h₂/4`.

2. **Три формы №52 ⟺ EB8 1**: `Th3Remainder` (R1, δ₁ = h₂/4), `δ₀ = h₁ − h₂/4` (R3)
   и `γ_{8,1} = h₁ − h₂/4` (R2) — каждая равносильна точке `EB8 1`:

   * `th3_remainder_iff_EB8one` (R1 ⟺ EB8 1);
   * `deltaZero_iff_EB8one` (R3 ⟺ EB8 1) — прямой ответ на вопрос задачи «δ₀ = h₁−h₂/4?»:
     да, это ровно та же одна точка;
   * `gammaOne_iff_EB8one` (R2 ⟺ EB8 1);
   * сводка `k2p_52_remainder_forms_iff_EB8one`.

3. **Полный b=8-блок**: `EBlockB8K1 p` равносилен не только одной точке `EB8 1`,
   но и всему блоку базы 8 (две точки `EB8 1 ∧ EB8 3`) в упаковке кирпича 7:
   `eblockB8K1_iff_EblockB1_b8`. Это уточняет минимальность: скаляр Th.3 эквивалентен
   полному b=8-входу (вторая точка выводится из скаляра через MOVE + P2, обратно —
   тривиально); ср. `k2p_th3_close` §4.

4. **Потребители**: из шести точек `BerndtPilot6.EBAssembly` (единственный содержательный
   барьер всей серии, см. BERNDT_SERIES_REPORT §2.2) остаток №52 следует автоматически —
   `th3_remainder_of_EBAssembly`; из полного b=8-блока — `th3_remainder_of_EblockB1_b8`,
   и обратно `eblockB1_b8_of_th3_remainder`.

5. **Новые безусловные витрины** (полный сквозной вывод числами ядра: h₁ через форму
   Дирихле, h₂ через 🏆 `main_theorem_K2p`, δ₁ через `decide`):
   * p = 79 (h₁ = 5, h₂ = 8, δ₁ = 2) и p = 103 (h₁ = 5, h₂ = 20, δ₁ = 5) — скаляр
     `Th3Remainder`, E-блок, `EB8 1`, `EblockB1_b8` и полный вход `BerndtTh71_b8`;
     всего витрин скаляра теперь 7: p = 7, 23, 31, 47, 71, 79, 103
     (`th3_remainder_seven_instances`);
   * **апгрейд p = 47, 71**: прежние безусловные скаляры (`k2p_th3_close`) поднимаются
     до полного входа Берндта `BerndtPilot2.BerndtTh71_b8` 47/71
     (`BerndtTh71_b8_fortyseven` / `BerndtTh71_b8_seventyone`) — инстансы
     кирпича 7 `EblockB1_b8` 47/71 (в серии до вечерней волны были 7, 67, 11, 19,
     23, 31; параллельный кирпич 10 закрыл 47/71 и своим маршрутом — независимая
     сходимость).

Замечание о параллельной волне: кирпич 10 (`berndt_pilot10.lean`, 14.09 ~19:00)
независимо получил ту же точечную эквивалентность (`BerndtPilot10.EB8_one_iff_EBlockB8K1`)
и односторонний мост `EblockB1_b8 ⇒ EBlockB8K1`; здесь она усилена до полного `↔`
с `EblockB1_b8` и дополнена формами δ₀/γ₁ и сводкой §1.

## Честный статус (что осталось в №52)

Аналитическое ядро точки `EB8 1` для ПРОИЗВОЛЬНОГО p по-прежнему не доказано — это
research-барьер (характерные аналоги суммирования Пуассона + Washington/Hasse;
оценка серии: 600–1500 строк, 2–4 сессии). Данный файл доводит «карту» до предела:
№52 эквивалентен РОВНО одной именованной точке; всё остальное (мосты B-чисел,
класс-числовое содержание, профиль Th.3, следствия) — безусловно.
Подробная свежая оценка — `ath/research/k2p_52_check.md`.

Сборка (cwd = ath/lean; oleans: k2p_th3_close, berndt_pilot6, berndt_pilot7 —
все в дереве):
  python3 m2_compile.py k2p_th3_close2.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

noncomputable section

open scoped BigOperators

namespace K2pTh3Close2

-- ============================================================
-- §1. ТОЧКА EB8 1 (кирпич 6) И E-БЛОК K2P-TH3-CLOSE — ОДНО И ТО ЖЕ
-- ============================================================

/-- **RHS точки `EB8 1` = h₁ − h₂/4** (p ≡ 7 mod 8): подстановка трёх мостов §1
`k2p_th3_close` при тривиальных весах `χ_p(8) = 1`, `e8c(p) = 1`, `χ₈(p) = 1`.
Аналог `K2pTh3Close.eblock_rhs_eq_h1_sub` для определения кирпича 6. -/
theorem eb8one_rhs_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp8 : p % 8 = 7) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
        (BerndtPilot5.e8c (((1 * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
          + K2pFinal.chi8C (((1 * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p)
      = ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ) := by
  have hp7 : 7 ≤ p := by omega
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((1 * p : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.one_mul, BerndtPilot5.e8c_natCast,
      if_pos (BerndtPilot6.not_two_dvd_of_ne p hp2)]
  have hc8 : K2pFinal.chi8C (((1 * p : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.one_mul]
    exact BerndtPilot7.chi8C_natCast_of_mod8_seven p hp8
  rw [K2pTh3Close.chiP_eight_eq_one p hp8, he8, hc8,
    K2pTh3Close.Bchi_eq_neg_h1 p hp7, K2pTh3Close.BchiPsi8_zero_eq_zero p hp8,
    K2pTh3Close.BchiPsi8_eq_neg_h2 p]
  push_cast
  ring

/-- ⭐ **№52 = точка `EB8 1`**: E-блок `EBlockB8K1` (k2p_th3_close) равносилен
точке `EB8 1` кирпича 6 серии Берндта — при p ≡ 7 mod 8 это буквально одно
уравнение после тривиализации весов (см. `eb8one_rhs_eq` и
`K2pTh3Close.eblock_rhs_eq_h1_sub`). -/
theorem eblockB8K1_iff_EB8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    K2pTh3Close.EBlockB8K1 p ↔ BerndtPilot6.EB8 1 p := by
  have h1 := K2pTh3Close.eblock_rhs_eq_h1_sub p hp8
  have h2 := eb8one_rhs_eq p hp8
  unfold K2pTh3Close.EBlockB8K1 BerndtPilot6.EB8
  rw [h1, h2]

/-- **R1 ⟺ EB8 1**: остаток Th.3 (`δ₁ = h₂/4`) равносилен точке `EB8 1`. -/
theorem th3_remainder_iff_EB8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    K2pTh3.Th3Remainder p ↔ BerndtPilot6.EB8 1 p :=
  (K2pTh3Close.th3_remainder_iff_EBlock p hp8).trans (eblockB8K1_iff_EB8one p hp8)

/-- Из точки `EB8 1` — остаток Th.3. -/
theorem th3_remainder_of_EB8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : BerndtPilot6.EB8 1 p) :
    K2pTh3.Th3Remainder p :=
  (th3_remainder_iff_EB8one p hp8).mpr h

/-- Из остатка Th.3 — точка `EB8 1` (обратная сторона). -/
theorem eb8one_of_th3_remainder (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : K2pTh3.Th3Remainder p) :
    BerndtPilot6.EB8 1 p :=
  (th3_remainder_iff_EB8one p hp8).mp h

/-- **R3 ⟺ EB8 1** (прямой ответ на вопрос «δ₀ = h₁−h₂/4?»): δ₀-форма остатка
равносильна ровно точке `EB8 1`. -/
theorem deltaZero_iff_EB8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    (K2pTh3.δ0 p = K2pTh3.h1 p - K2pTh3.h2 p / 4) ↔ BerndtPilot6.EB8 1 p := by
  have hp7 : 7 ≤ p := by omega
  exact (K2pTh3Close.th3_remainder_iff_deltaZero p hp8 hp7).symm.trans
    (th3_remainder_iff_EB8one p hp8)

/-- **R2 ⟺ EB8 1**: γ₁-форма остатка (`γ_{8,1} = h₁ − h₂/4`) равносильна точке `EB8 1`. -/
theorem gammaOne_iff_EB8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    ((GiriFreq.gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4)
      ↔ BerndtPilot6.EB8 1 p := by
  show K2pTh3Close.GammaOneForm p ↔ BerndtPilot6.EB8 1 p
  exact (K2pTh3Close.eblock_iff_gammaOne p hp8).symm.trans (eblockB8K1_iff_EB8one p hp8)

/-- **СВОДКА №52**: все три формы остатка Th.3 (R1 — скаляр δ₁, R3 — δ₀,
R2 — γ₁) равносильны ОДНОЙ и той же точке `EB8 1` серии Берндта. -/
theorem k2p_52_remainder_forms_iff_EB8one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    (K2pTh3.Th3Remainder p ↔ BerndtPilot6.EB8 1 p)
      ∧ ((K2pTh3.δ0 p = K2pTh3.h1 p - K2pTh3.h2 p / 4) ↔ BerndtPilot6.EB8 1 p)
      ∧ (((GiriFreq.gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4)
          ↔ BerndtPilot6.EB8 1 p) :=
  ⟨th3_remainder_iff_EB8one p hp8, deltaZero_iff_EB8one p hp8,
    gammaOne_iff_EB8one p hp8⟩

-- ============================================================
-- §2. ПОЛНЫЙ b=8-БЛОК: EBlockB8K1 ⟺ EblockB1_b8 (две точки кирпича 7)
-- ============================================================

/-- **RHS компоненты k=1 блока `EblockB1_b8` = h₁ − h₂/4** (p ≡ 7 mod 8). -/
theorem eb1b8_c1_rhs_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + (((GiriFreq.chi p 8 : ℤ) : ℂ) / 4)
        * ((1 : MulChar (ZMod 8) ℂ) ((1 * p : ℕ) : ZMod 8)
            * BerndtPilot5.BchiPsi8_zero p
          + K2pFinal.chi8C ((1 * p : ℕ) : ZMod 8) * BerndtPilot4.BchiPsi8 p)
      = ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ) := by
  have hp7 : 7 ≤ p := by omega
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hchi8 : ((GiriFreq.chi p 8 : ℤ) : ℂ) = 1 := by
    rw [BerndtPilot7.chi_eight_eq_chi_two p hp2,
      OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hpsi0 : (1 : MulChar (ZMod 8) ℂ) ((1 * p : ℕ) : ZMod 8) = 1 := by
    rw [Nat.one_mul]
    exact BerndtPilot7.e8c_eq_one
      (BerndtPilot7.not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3))
  have hc8 : K2pFinal.chi8C ((1 * p : ℕ) : ZMod 8) = 1 := by
    rw [Nat.one_mul]
    exact BerndtPilot7.chi8C_natCast_of_mod8_seven p hp8
  rw [hchi8, hpsi0, hc8, K2pTh3Close.Bchi_eq_neg_h1 p hp7,
    K2pTh3Close.BchiPsi8_zero_eq_zero p hp8, K2pTh3Close.BchiPsi8_eq_neg_h2 p]
  push_cast
  ring

/-- **RHS компоненты k=3 блока `EblockB1_b8` = h₁ + h₂/4** (p ≡ 7 mod 8;
здесь `χ₈(3p) = −1`). -/
theorem eb1b8_c2_rhs_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + (((GiriFreq.chi p 8 : ℤ) : ℂ) / 4)
        * ((1 : MulChar (ZMod 8) ℂ) ((3 * p : ℕ) : ZMod 8)
            * BerndtPilot5.BchiPsi8_zero p
          + K2pFinal.chi8C ((3 * p : ℕ) : ZMod 8) * BerndtPilot4.BchiPsi8 p)
      = ((K2pTh3.h1 p + K2pTh3.h2 p / 4 : ℚ) : ℂ) := by
  have hp7 : 7 ≤ p := by omega
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hchi8 : ((GiriFreq.chi p 8 : ℤ) : ℂ) = 1 := by
    rw [BerndtPilot7.chi_eight_eq_chi_two p hp2,
      OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hpsi0 : (1 : MulChar (ZMod 8) ℂ) ((3 * p : ℕ) : ZMod 8) = 1 := by
    have hk : ¬ 2 ∣ 3 * p := by
      intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
      · norm_num at h3
      · exact BerndtPilot7.not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3) hp
    exact BerndtPilot7.e8c_eq_one hk
  have hc8 : K2pFinal.chi8C ((3 * p : ℕ) : ZMod 8) = -1 := by
    have hcast : ((3 * p : ℕ) : ZMod 8)
        = ((3 : ℕ) : ZMod 8) * ((p : ℕ) : ZMod 8) := by
      push_cast
      ring
    rw [hcast, map_mul, BerndtPilot7.chi8C_three,
      BerndtPilot7.chi8C_natCast_of_mod8_seven p hp8]
    norm_num
  rw [hchi8, hpsi0, hc8, K2pTh3Close.Bchi_eq_neg_h1 p hp7,
    K2pTh3Close.BchiPsi8_zero_eq_zero p hp8, K2pTh3Close.BchiPsi8_eq_neg_h2 p]
  push_cast
  ring

/-- ⭐ **Скаляр Th.3 ⟺ полный b=8-блок**: `EBlockB8K1 p` равносилен
`BerndtPilot7.EblockB1_b8 p` = (`EB8 1` ∧ `EB8 3`) в упаковке кирпича 7.
Вперёд: первая точка — `eblockB8K1_iff_EB8one`; вторая — из скаляра через
`gamma_three_of_EBlock` (MOVE + P2). Обратно: достаточно первой точки. -/
theorem eblockB8K1_iff_EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    K2pTh3Close.EBlockB8K1 p ↔ BerndtPilot7.EblockB1_b8 p := by
  constructor
  · intro h
    have hE := (eblockB8K1_iff_EB8one p hp8).mp h
    have h3 : (GiriFreq.gamma p 8 3 : ℂ)
        = ((K2pTh3.h1 p + K2pTh3.h2 p / 4 : ℚ) : ℂ) := by
      have hq := K2pTh3Close.gamma_three_of_EBlock p hp8 h
      have hc := congrArg (fun q : ℚ => (q : ℂ)) hq
      rwa [show ((GiriFreq.gamma p 8 3 : ℚ) : ℂ) = (GiriFreq.gamma p 8 3 : ℂ) by
        push_cast
        ring] at hc
    constructor
    · rw [eb1b8_c1_rhs_eq p hp8]
      unfold BerndtPilot6.EB8 at hE
      rw [eb8one_rhs_eq p hp8] at hE
      exact hE
    · rw [eb1b8_c2_rhs_eq p hp8]
      exact h3
  · intro h
    refine (eblockB8K1_iff_EB8one p hp8).mpr ?_
    unfold BerndtPilot6.EB8
    rw [eb8one_rhs_eq p hp8]
    have h1 := h.1
    rw [eb1b8_c1_rhs_eq p hp8] at h1
    exact h1

/-- **R1 ⟺ полный b=8-блок** `EblockB1_b8`. -/
theorem th3_remainder_iff_EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    K2pTh3.Th3Remainder p ↔ BerndtPilot7.EblockB1_b8 p :=
  (K2pTh3Close.th3_remainder_iff_EBlock p hp8).trans (eblockB8K1_iff_EblockB1_b8 p hp8)

/-- Из полного b=8-блока — остаток Th.3. -/
theorem th3_remainder_of_EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : BerndtPilot7.EblockB1_b8 p) :
    K2pTh3.Th3Remainder p :=
  (th3_remainder_iff_EblockB1_b8 p hp8).mpr h

/-- Из остатка Th.3 — полный b=8-блок (обратная сторона). -/
theorem eblockB1_b8_of_th3_remainder (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : K2pTh3.Th3Remainder p) :
    BerndtPilot7.EblockB1_b8 p :=
  (th3_remainder_iff_EblockB1_b8 p hp8).mp h

/-- **Из EBAssembly (шесть точек (B1), кирпич 6) — остаток №52**: компонента
`EB8 1` = `h.2.2.1`. Замыкание №52 автоматически после доказательства
содержательного барьера серии. -/
theorem th3_remainder_of_EBAssembly (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : BerndtPilot6.EBAssembly p) :
    K2pTh3.Th3Remainder p :=
  th3_remainder_of_EB8one p hp8 h.2.2.1

-- ============================================================
-- §3. ВИТРИНЫ: АПГРЕЙД p = 47, 71 (полный вход Берндта) + НОВЫЕ p = 79, 103
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
local instance : Fact (47 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 79) := ⟨by norm_num⟩
local instance : Fact (79 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 103) := ⟨by norm_num⟩
local instance : Fact (103 % 4 = 3) := ⟨by norm_num⟩

-- ------ Апгрейд p = 47, 71: скаляр ⇒ полный b=8-блок ⇒ BerndtTh71_b8 -------

/-- ВИТРИНА p = 47: полный b=8-блок (`EblockB1_b8 47`) — из безусловного скаляра
`k2p_th3_close.eblock_fortyseven` через эквивалентность §2. -/
theorem EblockB1_b8_fortyseven : BerndtPilot7.EblockB1_b8 47 :=
  (eblockB8K1_iff_EblockB1_b8 47 (by norm_num)).mp K2pTh3Close.eblock_fortyseven

/-- ВИТРИНА p = 47 (НОВОЕ): полный вход Берндта Th 7.1 `BerndtTh71_b8 47`
(ранее в серии — только p = 7, 67, 11, 19, 23, 31). -/
theorem BerndtTh71_b8_fortyseven : BerndtPilot2.BerndtTh71_b8 47 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 47 (by norm_num) EblockB1_b8_fortyseven

/-- ВИТРИНА p = 71: полный b=8-блок — из скаляра `k2p_th3_close.eblock_seventyone`. -/
theorem EblockB1_b8_seventyone : BerndtPilot7.EblockB1_b8 71 :=
  (eblockB8K1_iff_EblockB1_b8 71 (by norm_num)).mp K2pTh3Close.eblock_seventyone

/-- ВИТРИНА p = 71 (НОВОЕ): полный вход Берндта Th 7.1 `BerndtTh71_b8 71`. -/
theorem BerndtTh71_b8_seventyone : BerndtPilot2.BerndtTh71_b8 71 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 71 (by norm_num) EblockB1_b8_seventyone

-- ------ НОВАЯ ВИТРИНА p = 79 (h₁ = 5, h₂ = h(−158) = 8, δ₁ = 2) -------------

/-- h(−79) = 5: h₁(79) через форму Дирихле, ядро Lean (`dirichletSum 79 = −395`). -/
theorem h1_seventynine : K2pTh3.h1 79 = 5 := by
  have hp7 : 7 ≤ 79 := by norm_num
  have h : OctalClose.h1 79 = 5 := by
    rw [OctalClose.h1_eq_dirichlet 79 hp7]
    unfold OctalClose.h1Dirichlet
    have hS : XAltHminus.dirichletSum 79 = -395 := by decide
    rw [hS]
    norm_num
  exact h

set_option maxRecDepth 120000 in
/-- S2(79) = Σ_{a<632} χ_{−632}(a)·a = −5056 (ядро Lean). -/
theorem ssum_chi2p_seventynine :
    (∑ i ∈ Finset.range (8 * 79), K2pGround.chi2p 79 (i : ℤ) * (i : ℤ)) = -5056 := by
  decide

/-- h(−2p) = h(−158) = −S2/(8·79) = 5056/632 = 8 (форма Дирихле). -/
theorem hMinus2P_seventynine_gen (h : (79 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 79 h = 8 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 79 h, ssum_chi2p_seventynine]
  norm_num

/-- h₂(79) = h(−158) = 8 = classNumber ℚ(√−158) (через 🏆 `main_theorem_K2p`). -/
theorem h2_seventynine : K2pTh3.h2 79 = 8 := by
  have hC : (K2pTh3.h2 79 : ℂ) = 8 := by
    rw [BerndtPilot2.h2_eq_hMinus2P 79]
    have hbridge : K2pFinal.hMinus2P 79
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 79 % 4 = 3)) =
        K2pFinal.hMinus2P 79 (by norm_num : (79 : ℕ) ≠ 2) :=
      congrArg (fun (hp2 : (79 : ℕ) ≠ 2) => K2pFinal.hMinus2P 79 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_seventynine_gen (by norm_num : (79 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- Ядро Lean: δ₁(79) = 2. -/
theorem delta1_seventynine : K2pTh3.δ1 79 = 2 := by
  show (GiriFreq.delta 79 8 1 : ℚ) = 2
  exact_mod_cast (show GiriFreq.delta 79 8 1 = (2 : ℤ) by decide)

/-- ОСТАТОК p = 79: δ₁ = h(−158)/4 = 2 — безусловно. -/
theorem remainder_seventynine : K2pTh3.Th3Remainder 79 := by
  show K2pTh3.δ1 79 = K2pTh3.h2 79 / 4
  rw [delta1_seventynine, h2_seventynine]
  norm_num

/-- E-блок p = 79 — из скаляра. -/
theorem eblock_seventynine : K2pTh3Close.EBlockB8K1 79 :=
  K2pTh3Close.eblock_of_th3_remainder 79 (by norm_num) remainder_seventynine

/-- Точка `EB8 1` p = 79 — из скаляра (эквивалентность §1). -/
theorem EB8one_seventynine : BerndtPilot6.EB8 1 79 :=
  (eblockB8K1_iff_EB8one 79 (by norm_num)).mp eblock_seventynine

/-- Полный b=8-блок p = 79 — из скаляра (эквивалентность §2). -/
theorem EblockB1_b8_seventynine : BerndtPilot7.EblockB1_b8 79 :=
  (eblockB8K1_iff_EblockB1_b8 79 (by norm_num)).mp eblock_seventynine

/-- ВИТРИНА p = 79: полный вход Берндта Th 7.1 `BerndtTh71_b8 79`. -/
theorem BerndtTh71_b8_seventynine : BerndtPilot2.BerndtTh71_b8 79 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 79 (by norm_num) EblockB1_b8_seventynine

-- ------ НОВАЯ ВИТРИНА p = 103 (h₁ = 5, h₂ = h(−206) = 20, δ₁ = 5) -----------

/-- h(−103) = 5: h₁(103) через форму Дирихле, ядро Lean (`dirichletSum 103 = −515`). -/
theorem h1_hundredthree : K2pTh3.h1 103 = 5 := by
  have hp7 : 7 ≤ 103 := by norm_num
  have h : OctalClose.h1 103 = 5 := by
    rw [OctalClose.h1_eq_dirichlet 103 hp7]
    unfold OctalClose.h1Dirichlet
    have hS : XAltHminus.dirichletSum 103 = -515 := by decide
    rw [hS]
    norm_num
  exact h

set_option maxRecDepth 120000 in
/-- S2(103) = Σ_{a<824} χ_{−824}(a)·a = −16480 (ядро Lean). -/
theorem ssum_chi2p_hundredthree :
    (∑ i ∈ Finset.range (8 * 103), K2pGround.chi2p 103 (i : ℤ) * (i : ℤ)) = -16480 := by
  decide

/-- h(−2p) = h(−206) = −S2/(8·103) = 16480/824 = 20 (форма Дирихле). -/
theorem hMinus2P_hundredthree_gen (h : (103 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 103 h = 20 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 103 h, ssum_chi2p_hundredthree]
  norm_num

/-- h₂(103) = h(−206) = 20 = classNumber ℚ(√−206) (через 🏆 `main_theorem_K2p`). -/
theorem h2_hundredthree : K2pTh3.h2 103 = 20 := by
  have hC : (K2pTh3.h2 103 : ℂ) = 20 := by
    rw [BerndtPilot2.h2_eq_hMinus2P 103]
    have hbridge : K2pFinal.hMinus2P 103
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 103 % 4 = 3)) =
        K2pFinal.hMinus2P 103 (by norm_num : (103 : ℕ) ≠ 2) :=
      congrArg (fun (hp2 : (103 : ℕ) ≠ 2) => K2pFinal.hMinus2P 103 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_hundredthree_gen (by norm_num : (103 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- Ядро Lean: δ₁(103) = 5. -/
theorem delta1_hundredthree : K2pTh3.δ1 103 = 5 := by
  show (GiriFreq.delta 103 8 1 : ℚ) = 5
  exact_mod_cast (show GiriFreq.delta 103 8 1 = (5 : ℤ) by decide)

/-- ОСТАТОК p = 103: δ₁ = h(−206)/4 = 5 — безусловно. -/
theorem remainder_hundredthree : K2pTh3.Th3Remainder 103 := by
  show K2pTh3.δ1 103 = K2pTh3.h2 103 / 4
  rw [delta1_hundredthree, h2_hundredthree]
  norm_num

/-- E-блок p = 103 — из скаляра. -/
theorem eblock_hundredthree : K2pTh3Close.EBlockB8K1 103 :=
  K2pTh3Close.eblock_of_th3_remainder 103 (by norm_num) remainder_hundredthree

/-- Точка `EB8 1` p = 103 — из скаляра (эквивалентность §1). -/
theorem EB8one_hundredthree : BerndtPilot6.EB8 1 103 :=
  (eblockB8K1_iff_EB8one 103 (by norm_num)).mp eblock_hundredthree

/-- Полный b=8-блок p = 103 — из скаляра (эквивалентность §2). -/
theorem EblockB1_b8_hundredthree : BerndtPilot7.EblockB1_b8 103 :=
  (eblockB8K1_iff_EblockB1_b8 103 (by norm_num)).mp eblock_hundredthree

/-- ВИТРИНА p = 103: полный вход Берндта Th 7.1 `BerndtTh71_b8 103`. -/
theorem BerndtTh71_b8_hundredthree : BerndtPilot2.BerndtTh71_b8 103 :=
  BerndtPilot7.BerndtTh71_b8_of_Eblock 103 (by norm_num) EblockB1_b8_hundredthree

-- ------ Сводка: семь безусловных витрин скаляра ------------------------------

/-- **СЕМЬ безусловных витрин скаляра Th.3**: `Th3Remainder p` для
p = 7, 23, 31, 47, 71, 79, 103 (все p ≡ 7 mod 8, p < 104; 79, 103 — новые). -/
theorem th3_remainder_seven_instances :
    K2pTh3.Th3Remainder 7 ∧ K2pTh3.Th3Remainder 23 ∧ K2pTh3.Th3Remainder 31
      ∧ K2pTh3.Th3Remainder 47 ∧ K2pTh3.Th3Remainder 71
      ∧ K2pTh3.Th3Remainder 79 ∧ K2pTh3.Th3Remainder 103 :=
  ⟨K2pTh3Close.remainder_seven, K2pTh3Close.remainder_twentythree,
    K2pTh3Close.remainder_thirtyone, K2pTh3Close.remainder_fortyseven,
    K2pTh3Close.remainder_seventyone, remainder_seventynine, remainder_hundredthree⟩

end Showcases

-- ============================================================
-- §4. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms K2pTh3Close2.eblockB8K1_iff_EB8one
#print axioms K2pTh3Close2.th3_remainder_iff_EB8one
#print axioms K2pTh3Close2.deltaZero_iff_EB8one
#print axioms K2pTh3Close2.gammaOne_iff_EB8one
#print axioms K2pTh3Close2.eblockB8K1_iff_EblockB1_b8
#print axioms K2pTh3Close2.th3_remainder_of_EBAssembly
#print axioms K2pTh3Close2.BerndtTh71_b8_fortyseven
#print axioms K2pTh3Close2.BerndtTh71_b8_seventyone
#print axioms K2pTh3Close2.remainder_seventynine
#print axioms K2pTh3Close2.remainder_hundredthree
#print axioms K2pTh3Close2.th3_remainder_seven_instances

end K2pTh3Close2
