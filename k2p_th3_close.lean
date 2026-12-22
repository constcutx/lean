import k2p_th3
import berndt_pilot4
import berndt_pilot5
import octal_quarter
import param_qr

/-!
# k2p_th3_close.lean — K2P-TH3-CLOSE: остаток Th.3 Гирстмейра = ОДИН скаляр
`δ₁ = h₂/4` (= `h(−2p)/4`)

Финальный кирпич направления K2P-TH3 (см. `ath/research/k2p_th3.md`,
`ath/research/k2p_th3_lean_report.md`, `ath/docs/CONSOL_REPORT_4.md` §3):
после кирпичей P1/P2/MOVE и главной леммы `K2pTh3.th3_profile_iff_scalar`
весь δ-профиль Th.3 (arXiv:2510.07873v4, §3)
`δ₀ = h₁ − h₂/4, δ₁ = δ₂ = h₂/4, δ₃ = −h₂/4` равносилен ОДНОМУ скаляру
`δ₁ = h(−2p)/4`. Здесь закрыта вся «посильная часть» этого остатка:

1. **Точная связь с h(−2p)** — три безусловных B-моста:
   * `Bchi_eq_neg_h1` — `B_χ = −h₁ = −h(−p)` (формула Майе/Дирихле; композиция
     точечного равенства χ_p = χ₂ с мостом `OctalQuarter.Bchi_chi2_eq_neg_classNumber`);
   * `BchiPsi8_zero_eq_zero` — `B_{χψ₀} = (1−χ(2))·B_χ = 0` при p ≡ 7 mod 8
     (лифт (B3) кирпича 5 + χ_p(2) = 1);
   * `BchiPsi8_eq_neg_h2` — `B_{χψ₈} = −h₂ = −h(−2p)` (кирпич 4; композиция с
     🏆 `K2pFinal.main_theorem_K2p`).
2. **Именованный остаточный вход** `EBlockB8K1 p` — в точности E-блок
   SUZ'95 Eq. (6) при (b,k) = (8,1):
   `γ_{8,1} = −B_χ + (χ(8)/φ(8))·Σ_{ψ∈X₈⁺} ψ̄(kp)·B_{χψ}`;
   при p ≡ 7 mod 8 веса тривиальны: `χ(8) = χ(2)³ = 1` (`chiP_eight_eq_one`),
   `ψ̄₈(p) = χ₈(p) = 1` (`chi8C_seven`), `φ(8) = 4`. Это ровно тот аналитический
   вход, который статья закрывает через Berndt76 Th 7.1 / SUZ'95 Eq. (6).
3. **ГЛАВНЫЙ РЕЗУЛЬТАТ** — `th3_remainder_iff_EBlock`:
   `K2pTh3.Th3Remainder p ↔ EBlockB8K1 p` (p ≡ 7 mod 8) — остаток равносилен
   ровно ОДНОЙ B-суммовой идентичности, БЕЗ ord-гипотезы и без полного входа
   `BerndtTh71_b8`; всё класс-числовое содержание E-блока снято мостами п. 1
   (`eblock_rhs_eq_h1_sub`: RHS = `h₁ − h₂/4`).
4. **Сборка**: из одного `EBlockB8K1` — полный δ-профиль Th.3
   (`th3_profile_of_EBlock`), γ₃-форма (`gamma_three_of_EBlock`), первое
   следствие статьи `4(n₁−n₆) = h₂` (`first_consequence_of_EBlock`); из полного
   входа Берндта — остаток без ord-гипотезы (`th3_remainder_of_berndt_b8`).
5. **Витрины** (безусловно): p = 7, 23, 31 (переэкспорт из `k2p_th3`) и НОВЫЕ
   p = 47, 71 — полный сквозной вывод (h₁ через `h1_eq_dirichlet` + ядро,
   h₂ через 🏆 `main_theorem_K2p` + ядро, δ₁ ядром `decide`, скаляр и профиль),
   плюс `EBlockB8K1` для p = 7, 23, 47, 71.

**Честный статус.** Сам скаляр (`EBlockB8K1`, он же `Th3Remainder`) для
ПРОИЗВОЛЬНОГО p НЕ доказан: это аналитический research-барьер (характерные
суммы Пуассона + Washington/Hasse; класс F3, ср. `k2p_th3.md` §4 шаг 2,
600–1500 строк при удачном маршруте). Закрыто здесь: точная именованная
формулировка остатка, полное снятие класс-числового содержания, эквивалентность
скаляру, сборка профиля/следствий, безусловные витрины p = 7, 23, 31, 47, 71
(5 простых вместо 3 в `k2p_th3.lean`).

0 sorry / 0 axiom / 0 admit.

Сборка (cwd = ath/lean; olean-цепочка: k2p_th3, berndt_pilot4/5, octal_quarter,
param_qr):
  python3 m2_compile.py k2p_th3_close.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

noncomputable section

open scoped BigOperators

namespace K2pTh3Close

-- ============================================================
-- §0. ТРИ ФОРМЫ ОДНОГО СКАЛЯРА (R1/R2/R3)
-- ============================================================

/-- **γ₁-форма остатка (R2)**: `γ_{8,1} = h₁ − h₂/4` — минимальная форма
скаляра Th.3 (одна интервальная сумма `Σ_{r ≤ p/8} χ_p(r)`). R1-форма —
`K2pTh3.Th3Remainder` (`δ₁ = h₂/4`), R3-форма — δ₀ (`th3_remainder_iff_deltaZero`). -/
def GammaOneForm (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (GiriFreq.gamma p 8 1 : ℚ) = K2pTh3.h1 p - K2pTh3.h2 p / 4

/-- **R1 ⟺ R2**: остаток `δ₁ = h₂/4` равносилен γ₁-форме `γ₁ = h₁ − h₂/4` —
БЕЗУСЛОВНО (телескоп `δ₁ = γ₂ − γ₁` + P2 `γ₂ = h₁`;
`K2pTh3.scalar_iff_gamma_one`). -/
theorem th3_remainder_iff_gammaOne (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    K2pTh3.Th3Remainder p ↔ GammaOneForm p := by
  unfold K2pTh3.Th3Remainder GammaOneForm
  exact K2pTh3.scalar_iff_gamma_one p hp8 hp7 (K2pTh3.h2 p)

/-- **R1 ⟺ R3**: остаток ⟺ δ₀-форма `δ₀ = h₁ − h₂/4` — БЕЗУСЛОВНО (P2: δ₀+δ₁ = h₁;
`K2pTh3.scalar_iff_delta_zero`). -/
theorem th3_remainder_iff_deltaZero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    K2pTh3.Th3Remainder p ↔ K2pTh3.δ0 p = K2pTh3.h1 p - K2pTh3.h2 p / 4 := by
  unfold K2pTh3.Th3Remainder
  exact K2pTh3.scalar_iff_delta_zero p hp8 hp7 (K2pTh3.h2 p)

-- ============================================================
-- §1. B-СЛОЙ: КЛАСС-ЧИСЛОВЫЕ ЗНАЧЕНИЯ B-ЧИСЕЛ (ВСЁ БЕЗУСЛОВНО)
-- ============================================================

/-- χ_p(2) = 1 при p ≡ 7 (mod 8) (доп. закон: (2/p) = 1 ⟺ p ≡ ±1 mod 8;
мост `ParamQR.legendre_two`). -/
theorem chiP_two_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp8 : p % 8 = 7) :
    OctalSpike.chiP p ((2 : ℕ) : ZMod p) = 1 := by
  have h : legendreSym p ((2 : ℕ) : ℤ) = 1 := by
    have h' := (ParamQR.legendre_two (p := p) (Fact.out : p % 4 = 3)).mpr hp8
    simpa using h'
  rw [OctalSpike.chiP_natCast_eq_legendreSym, h]
  norm_num

/-- χ_p(8) = χ_p(2)³ = 1 — вес `χ(8)/φ(8) = 1/4` в (B1) при b = 8 тривиален. -/
theorem chiP_eight_eq_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp8 : p % 8 = 7) :
    OctalSpike.chiP p ((8 : ℕ) : ZMod p) = 1 := by
  have h2 := chiP_two_seven p hp8
  have hcast : ((8 : ℕ) : ZMod p) = (((2 : ℕ) : ZMod p)) ^ 3 := by
    push_cast
    ring
  rw [hcast, map_pow, h2]
  norm_num

/-- ψ̄₈(p) = χ₈(p) = 1 при p ≡ 7 (mod 8) — вес `ψ̄(kp)`, k = 1, в (B1) тривиален. -/
theorem chi8C_seven (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) :
    K2pFinal.chi8C ((p : ℕ) : ZMod 8) = 1 := by
  rw [K2pFinal.chi8C_natCast_eq p, ZMod.χ₈_int_eq_if_mod_eight]
  rw [ite_eq_right (by omega : ¬ (p : ℤ) % 2 = 0),
    ite_eq_left (by omega : (p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 7)]
  norm_num

/-- **МОСТ B_χ = −h₁**: `B_χ = (1/p)·Σ_{k<p} k·χ_p(k) = −h(−p)` — БЕЗУСЛОВНО
(p ≡ 3 mod 4, p ≥ 7). Композиция: точечное равенство χ_p = χ₂ (Лежандр),
`GiriSurvey.Bchi`-мост `OctalQuarter.Bchi_chi2_eq_neg_classNumber` (Майе/Дирихле)
и развёртка h₁ = classNumber ℚ(√−p). -/
theorem Bchi_eq_neg_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    VarianceTh2.Bchi p (OctalSpike.chiP p) = -((K2pTh3.h1 p : ℚ) : ℂ) := by
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) =
      GiriSurvey.Bchi p (GiriSurvey.chi2 p) := by
    unfold VarianceTh2.Bchi GiriSurvey.Bchi GiriSurvey.Ssum
    apply congrArg (fun s => (p : ℂ)⁻¹ * s)
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rw [hB, OctalQuarter.Bchi_chi2_eq_neg_classNumber p hp7]
  have h1c : ((K2pTh3.h1 p : ℚ) : ℂ) = (NumberField.classNumber (ParamGround.KP p) : ℂ) := by
    have h := BerndtPilot2.h1_eq_classNumber p
    have h' : ((K2pTh3.h1 p : ℚ) : ℂ) =
        ((((NumberField.classNumber (ParamGround.KP p) : ℤ)) : ℚ) : ℂ) :=
      congrArg (fun q : ℚ => (q : ℂ)) h
    rw [h']
    push_cast
    ring
  rw [h1c]

/-- **МОСТ B_{χψ₀} = 0** (p ≡ 7 mod 8): лифт (B3) кирпича 5 даёт
`B_{χψ₀} = (1−χ_p(2))·B_χ`, а χ_p(2) = 1. -/
theorem BchiPsi8_zero_eq_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    BerndtPilot5.BchiPsi8_zero p = 0 := by
  rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3), chiP_two_seven p hp8]
  ring

/-- **МОСТ B_{χψ₈} = −h₂ = −h(−2p)** — переэкспорт кирпича 4
(`BerndtPilot4.BchiPsi_eight_eq_neg_h2`) в координатах `K2pTh3.h2`. -/
theorem BchiPsi8_eq_neg_h2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    BerndtPilot4.BchiPsi8 p = -((K2pTh3.h2 p : ℚ) : ℂ) :=
  BerndtPilot4.BchiPsi_eight_eq_neg_h2 p

-- ============================================================
-- §2. E-БЛОК: ИМЕНОВАННЫЙ ОСТАТОЧНЫЙ ВХОД И ЭКВИВАЛЕНТНОСТЬ СКАЛЯРУ
-- ============================================================

/-- **ИМЕНОВАННЫЙ АНАЛИТИЧЕСКИЙ ВХОД (E-блок SUZ'95 Eq. (6), (b,k) = (8,1))**
для p ≡ 7 (mod 8):
`γ_{8,1} = −B_χ + (1/4)·(B_{χψ₀} + B_{χψ₈})`
(в общем виде `γ_{b,k} = −B_χ + (χ(b)/φ(b))·Σ_{ψ∈X_b⁺} ψ̄(kp)·B_{χψ}`;
здесь χ(8) = 1, φ(8) = 4, ψ̄₈(p) = 1 — веса тривиальны, см. §1).

Это ЕДИНСТВЕННЫЙ неформализованный вход остатка Th.3 (исследовательский
барьер: характерные суммы Пуассона + Washington/Hasse; ср. `k2p_th3.md` §4).
Все класс-числовые значения B-чисел уже доказаны (§1), поэтому
`th3_remainder_iff_EBlock` показывает: скаляр ⟺ ровно это тождество. -/
def EBlockB8K1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (GiriFreq.gamma p 8 1 : ℂ) = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + (1/4) * (BerndtPilot5.BchiPsi8_zero p + BerndtPilot4.BchiPsi8 p)

/-- **RHS E-блока = h₁ − h₂/4**: подстановка трёх мостов §1:
`−B_χ + ¼(B_{χψ₀}+B_{χψ₈}) = h₁ + ¼(0 + (−h₂)) = h₁ − h₂/4` — БЕЗУСЛОВНО
(класс-числовое содержание входа снято; «связь с h(−2p)» явная). -/
theorem eblock_rhs_eq_h1_sub (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + (1/4) * (BerndtPilot5.BchiPsi8_zero p + BerndtPilot4.BchiPsi8 p)
      = ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ) := by
  have hp7 : 7 ≤ p := by omega
  rw [Bchi_eq_neg_h1 p hp7, BchiPsi8_zero_eq_zero p hp8, BchiPsi8_eq_neg_h2 p]
  push_cast
  ring

/-- **E-блок ⟺ γ₁-форма (R2)** — БЕЗУСЛОВНО: обе стороны — скаляр;
слева лишь явная B-суммовая запись. -/
theorem eblock_iff_gammaOne (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    EBlockB8K1 p ↔ GammaOneForm p := by
  have hgc : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ) = (GiriFreq.gamma p 8 1 : ℂ) := by
    push_cast
    ring
  constructor
  · intro h
    have hc : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ)
        = ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ) := by
      rw [hgc, ← eblock_rhs_eq_h1_sub p hp8]
      exact h
    exact_mod_cast hc
  · intro h
    have hc : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ)
        = ((K2pTh3.h1 p - K2pTh3.h2 p / 4 : ℚ) : ℂ) :=
      congrArg (fun q : ℚ => (q : ℂ)) h
    rw [hgc, ← eblock_rhs_eq_h1_sub p hp8] at hc
    exact hc

/-- ⭐ **ГЛАВНЫЙ РЕЗУЛЬТАТ K2P-TH3-CLOSE**: остаток Th.3 (`δ₁ = h₂/4`)
равносилен РОВНО ОДНОЙ B-суммовой идентичности — E-блоку SUZ'95 Eq. (6)
при (b,k) = (8,1) — БЕЗ ord-гипотезы и БЕЗ полного входа `BerndtTh71_b8`.
Вся разница между скаляром и E-блоком — доказанные мосты §1. -/
theorem th3_remainder_iff_EBlock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    K2pTh3.Th3Remainder p ↔ EBlockB8K1 p := by
  have hp7 : 7 ≤ p := by omega
  exact (th3_remainder_iff_gammaOne p hp8 hp7).trans (eblock_iff_gammaOne p hp8).symm

/-- Из E-блока — остаток Th.3. -/
theorem th3_remainder_of_EBlock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : EBlockB8K1 p) :
    K2pTh3.Th3Remainder p :=
  (th3_remainder_iff_EBlock p hp8).mpr h

/-- Из остатка — E-блок (обратная сторона эквивалентности). -/
theorem eblock_of_th3_remainder (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : K2pTh3.Th3Remainder p) :
    EBlockB8K1 p :=
  (th3_remainder_iff_EBlock p hp8).mp h

-- ============================================================
-- §3. СБОРКА: ИЗ ОДНОГО СКАЛЯРА — ПРОФИЛЬ, γ₃, СЛЕДСТВИЯ
-- ============================================================

/-- **Полный δ-профиль Th.3 из одного E-блока**:
`δ₀ = h₁ − h₂/4, δ₁ = δ₂ = h₂/4, δ₃ = −h₂/4` — через P1/P2/MOVE
(`K2pTh3.th3_profile_of_remainder`). -/
theorem th3_profile_of_EBlock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : EBlockB8K1 p) :
    K2pTh3.δ0 p = K2pTh3.h1 p - K2pTh3.h2 p / 4 ∧ K2pTh3.δ1 p = K2pTh3.h2 p / 4
      ∧ K2pTh3.δ2 p = K2pTh3.h2 p / 4 ∧ K2pTh3.δ3 p = -(K2pTh3.h2 p / 4) := by
  have hp7 : 7 ≤ p := by omega
  exact K2pTh3.th3_profile_of_remainder p hp8 hp7 (th3_remainder_of_EBlock p hp8 h)

/-- **Первое следствие статьи из одного E-блока**: `4(n₁ − n₆) = h(−2p)`. -/
theorem first_consequence_of_EBlock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : EBlockB8K1 p) :
    4 * ((GiriFreq.ncount p 8 1 : ℚ) - (GiriFreq.ncount p 8 6 : ℚ)) = K2pTh3.h2 p :=
  (K2pTh3.first_consequence_iff_scalar p hp8 (by omega) (K2pTh3.h2 p)).mpr
    (th3_remainder_of_EBlock p hp8 h)

/-- **γ₃-форма из одного E-блока**: `γ_{8,3} = h₁ + h₂/4` (δ₂ = δ₁ = h₂/4 по MOVE;
телескоп δ₂ = γ₃ − γ₂; γ₂ = h₁ — P2). -/
theorem gamma_three_of_EBlock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (h : EBlockB8K1 p) :
    (GiriFreq.gamma p 8 3 : ℚ) = K2pTh3.h1 p + K2pTh3.h2 p / 4 := by
  have hp7 : 7 ≤ p := by omega
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hprof := K2pTh3.th3_profile_of_remainder p hp8 hp7
    (th3_remainder_of_EBlock p hp8 h)
  have hd2 : (GiriFreq.delta p 8 2 : ℚ) = K2pTh3.h2 p / 4 := hprof.2.2.1
  have hP2 : (GiriFreq.gamma p 8 2 : ℚ) = K2pTh3.h1 p :=
    OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7
  have htel := BerndtPilot2.delta_eight_cast p hp2 (k := 2) (by norm_num)
  linarith

-- ============================================================
-- §4. СВЯЗЬ С ПОЛНЫМ ВХОДОМ БЕРНДТА (Th 7.1, все четыре γ)
-- ============================================================

/-- Из полного входа Берндта `BerndtTh71_b8` — остаток Th.3 (ветвь 7 mod 8),
БЕЗ ord-гипотезы: покоординатная лемма `delta_eight_th3` даёт `δ₁ = h₂/4`
напрямую (вход нужен лишь для γ₁, γ₃; γ₂ — P2, γ₄ — P1). -/
theorem th3_remainder_of_berndt_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot2.BerndtTh71_b8 p) (hp8 : p % 8 = 7) :
    K2pTh3.Th3Remainder p := by
  obtain ⟨-, hd1, -, -⟩ := BerndtPilot2.delta_eight_th3 p h hp8
  exact hd1

/-- Из полного входа Берндта — E-блок (через остаток и эквивалентность). -/
theorem eblock_of_berndt_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h : BerndtPilot2.BerndtTh71_b8 p) (hp8 : p % 8 = 7) :
    EBlockB8K1 p :=
  eblock_of_th3_remainder p hp8 (th3_remainder_of_berndt_b8 p h hp8)

-- ============================================================
-- §5. ВИТРИНЫ p = 7, 23, 31 (переэкспорт) + НОВЫЕ p = 47, 71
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

-- ------ переэкспорт p = 7, 23, 31 из `k2p_th3` -----------------------------

/-- ОСТАТОК p = 7: δ₁ = h(−14)/4 = 1 (из `K2pTh3`). -/
theorem remainder_seven : K2pTh3.Th3Remainder 7 := K2pTh3.remainder_seven

/-- ОСТАТОК p = 23: δ₁ = h(−46)/4 = 1 (из `K2pTh3`). -/
theorem remainder_twentythree : K2pTh3.Th3Remainder 23 := K2pTh3.remainder_twentythree

/-- ОСТАТОК p = 31: δ₁ = h(−62)/4 = 2 (из `K2pTh3`). -/
theorem remainder_thirtyone : K2pTh3.Th3Remainder 31 := K2pTh3.remainder_thirtyone

/-- E-блок p = 7 — из скаляра (эквивалентность). -/
theorem eblock_seven : EBlockB8K1 7 :=
  eblock_of_th3_remainder 7 (by norm_num) remainder_seven

/-- E-блок p = 23 — из скаляра (эквивалентность). -/
theorem eblock_twentythree : EBlockB8K1 23 :=
  eblock_of_th3_remainder 23 (by norm_num) remainder_twentythree

-- ------ НОВАЯ ВИТРИНА p = 47 (h₁ = 5, h₂ = h(−94) = h(−376) = 8) -----------

/-- h(−47) = 5: h₁(47) через форму Дирихле `−S(p)/p`, ядро Lean
(`dirichletSum 47 = −235`). -/
theorem h1_fortyseven : K2pTh3.h1 47 = 5 := by
  have hp7 : 7 ≤ 47 := by norm_num
  have h : OctalClose.h1 47 = 5 := by
    rw [OctalClose.h1_eq_dirichlet 47 hp7]
    unfold OctalClose.h1Dirichlet
    have hS : XAltHminus.dirichletSum 47 = -235 := by decide
    rw [hS]
    norm_num
  exact h

set_option maxRecDepth 60000 in
/-- S2(47) = Σ_{a<376} χ_{−376}(a)·a = −3008 (ядро Lean). -/
theorem ssum_chi2p_fortyseven :
    (∑ i ∈ Finset.range (8 * 47), K2pGround.chi2p 47 (i : ℤ) * (i : ℤ)) = -3008 := by
  decide

/-- h(−2p) = h(−94) = −S2/(8·47) = 3008/376 = 8 (форма Дирихле). -/
theorem hMinus2P_fortyseven_gen (h : (47 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 47 h = 8 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 47 h, ssum_chi2p_fortyseven]
  norm_num

/-- h₂(47) = h(−94) = 8 = classNumber ℚ(√−94) (через 🏆 `main_theorem_K2p`). -/
theorem h2_fortyseven : K2pTh3.h2 47 = 8 := by
  have hC : (K2pTh3.h2 47 : ℂ) = 8 := by
    rw [BerndtPilot2.h2_eq_hMinus2P 47]
    have hbridge : K2pFinal.hMinus2P 47
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 47 % 4 = 3)) =
        K2pFinal.hMinus2P 47 (by norm_num : (47 : ℕ) ≠ 2) :=
      congrArg (fun (hp2 : (47 : ℕ) ≠ 2) => K2pFinal.hMinus2P 47 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_fortyseven_gen (by norm_num : (47 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- Ядро Lean: δ₁(47) = 2. -/
theorem delta1_fortyseven : K2pTh3.δ1 47 = 2 := by
  show (GiriFreq.delta 47 8 1 : ℚ) = 2
  exact_mod_cast (show GiriFreq.delta 47 8 1 = (2 : ℤ) by decide)

/-- ОСТАТОК p = 47: δ₁ = h(−94)/4 = 2 — безусловно. -/
theorem remainder_fortyseven : K2pTh3.Th3Remainder 47 := by
  show K2pTh3.δ1 47 = K2pTh3.h2 47 / 4
  rw [delta1_fortyseven, h2_fortyseven]
  norm_num

/-- E-блок p = 47 — из скаляра. -/
theorem eblock_fortyseven : EBlockB8K1 47 :=
  eblock_of_th3_remainder 47 (by norm_num) remainder_fortyseven

/-- ВИТРИНА p = 47: δ₈ = (3, 2, 2, −2) — из одного скаляра + h₁/h₂ ядром. -/
theorem th3_profile_fortyseven :
    K2pTh3.δ0 47 = 3 ∧ K2pTh3.δ1 47 = 2 ∧ K2pTh3.δ2 47 = 2 ∧ K2pTh3.δ3 47 = -2 := by
  obtain ⟨q0, q1, q2, q3⟩ := th3_profile_of_EBlock 47 (by norm_num) eblock_fortyseven
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0, h1_fortyseven, h2_fortyseven]; norm_num
  · rw [q1, h2_fortyseven]; norm_num
  · rw [q2, h2_fortyseven]; norm_num
  · rw [q3, h2_fortyseven]; norm_num

-- ------ НОВАЯ ВИТРИНА p = 71 (h₁ = 7, h₂ = h(−142) = h(−568) = 4) ----------

/-- h(−71) = 7: h₁(71) через форму Дирихле, ядро Lean (`dirichletSum 71 = −497`). -/
theorem h1_seventyone : K2pTh3.h1 71 = 7 := by
  have hp7 : 7 ≤ 71 := by norm_num
  have h : OctalClose.h1 71 = 7 := by
    rw [OctalClose.h1_eq_dirichlet 71 hp7]
    unfold OctalClose.h1Dirichlet
    have hS : XAltHminus.dirichletSum 71 = -497 := by decide
    rw [hS]
    norm_num
  exact h

set_option maxRecDepth 60000 in
/-- S2(71) = Σ_{a<568} χ_{−568}(a)·a = −2272 (ядро Lean). -/
theorem ssum_chi2p_seventyone :
    (∑ i ∈ Finset.range (8 * 71), K2pGround.chi2p 71 (i : ℤ) * (i : ℤ)) = -2272 := by
  decide

/-- h(−2p) = h(−142) = −S2/(8·71) = 2272/568 = 4 (форма Дирихле). -/
theorem hMinus2P_seventyone_gen (h : (71 : ℕ) ≠ 2) :
    K2pFinal.hMinus2P 71 h = 4 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 71 h, ssum_chi2p_seventyone]
  norm_num

/-- h₂(71) = h(−142) = 4 = classNumber ℚ(√−142) (через 🏆 `main_theorem_K2p`). -/
theorem h2_seventyone : K2pTh3.h2 71 = 4 := by
  have hC : (K2pTh3.h2 71 : ℂ) = 4 := by
    rw [BerndtPilot2.h2_eq_hMinus2P 71]
    have hbridge : K2pFinal.hMinus2P 71
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 71 % 4 = 3)) =
        K2pFinal.hMinus2P 71 (by norm_num : (71 : ℕ) ≠ 2) :=
      congrArg (fun (hp2 : (71 : ℕ) ≠ 2) => K2pFinal.hMinus2P 71 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    exact hMinus2P_seventyone_gen (by norm_num : (71 : ℕ) ≠ 2)
  exact_mod_cast hC

/-- Ядро Lean: δ₁(71) = 1. -/
theorem delta1_seventyone : K2pTh3.δ1 71 = 1 := by
  show (GiriFreq.delta 71 8 1 : ℚ) = 1
  exact_mod_cast (show GiriFreq.delta 71 8 1 = (1 : ℤ) by decide)

/-- ОСТАТОК p = 71: δ₁ = h(−142)/4 = 1 — безусловно. -/
theorem remainder_seventyone : K2pTh3.Th3Remainder 71 := by
  show K2pTh3.δ1 71 = K2pTh3.h2 71 / 4
  rw [delta1_seventyone, h2_seventyone]
  norm_num

/-- E-блок p = 71 — из скаляра. -/
theorem eblock_seventyone : EBlockB8K1 71 :=
  eblock_of_th3_remainder 71 (by norm_num) remainder_seventyone

/-- ВИТРИНА p = 71: δ₈ = (6, 1, 1, −1) — из одного скаляра + h₁/h₂ ядром. -/
theorem th3_profile_seventyone :
    K2pTh3.δ0 71 = 6 ∧ K2pTh3.δ1 71 = 1 ∧ K2pTh3.δ2 71 = 1 ∧ K2pTh3.δ3 71 = -1 := by
  obtain ⟨q0, q1, q2, q3⟩ := th3_profile_of_EBlock 71 (by norm_num) eblock_seventyone
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q0, h1_seventyone, h2_seventyone]; norm_num
  · rw [q1, h2_seventyone]; norm_num
  · rw [q2, h2_seventyone]; norm_num
  · rw [q3, h2_seventyone]; norm_num

-- ------ сводка: пять безусловных точек скаляра ------------------------------

/-- **Пять безусловных витрин скаляра**: `Th3Remainder p` доказан для
p = 7, 23, 31, 47, 71 (все p ≡ 7 mod 8, p < 100; p = 47, 71 — новые). -/
theorem th3_remainder_instances :
    K2pTh3.Th3Remainder 7 ∧ K2pTh3.Th3Remainder 23 ∧ K2pTh3.Th3Remainder 31
      ∧ K2pTh3.Th3Remainder 47 ∧ K2pTh3.Th3Remainder 71 :=
  ⟨remainder_seven, remainder_twentythree, remainder_thirtyone,
    remainder_fortyseven, remainder_seventyone⟩

end Showcases

-- ============================================================
-- §6. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms K2pTh3Close.Bchi_eq_neg_h1
#print axioms K2pTh3Close.BchiPsi8_zero_eq_zero
#print axioms K2pTh3Close.BchiPsi8_eq_neg_h2
#print axioms K2pTh3Close.eblock_rhs_eq_h1_sub
#print axioms K2pTh3Close.th3_remainder_iff_EBlock
#print axioms K2pTh3Close.th3_profile_of_EBlock
#print axioms K2pTh3Close.gamma_three_of_EBlock
#print axioms K2pTh3Close.first_consequence_of_EBlock
#print axioms K2pTh3Close.th3_remainder_of_berndt_b8
#print axioms K2pTh3Close.remainder_fortyseven
#print axioms K2pTh3Close.eblock_fortyseven
#print axioms K2pTh3Close.th3_profile_fortyseven
#print axioms K2pTh3Close.th3_remainder_instances

end K2pTh3Close
