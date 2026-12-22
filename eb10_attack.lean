import delta_adv3

/-!
# eb10_attack.lean — EB-ATTACK-10-REDO: ветви 3 mod 8 точки `EB10 1` ЗАКРЫТЫ

**Дата:** 2026-09-15 (ночь). **Задача:** EB-ATTACK-10-REDO — атака на точку `EB10 1`
(δ₀ = γ_{10,1}, LEANIFY №90/91) с фокусом на ветви `p ≡ 3 (mod 8)`, где дихотомия
δ₀ = 0 / h₁. Отчёт: `ath/research/eb10_attack_report.md`. 0 sorry / axiom / admit.

## Главный результат (неожиданно элементарный)

Ветви **3 mod 8 закрываются БЕЗ аналитического ядра E-блока** (без точки K1 =
`EBlockB10K1`): дихотомия «0 / h₁» выводится из четырёх уже доказанных кирпичей.

**Структурное тождество** (`two_delta_ten_zero_eq`, безусловно при `p ≡ 3 mod 8`):

    2·δ₀ = Σ_{k<5}(9−2k)·δ_k − 3·Σ_{k<5}δ_k            (★)

(раскрытие: δ₂ = −δ₁, δ₄ = 2δ₀+δ₁ — `OctalAdv2`; коэффициенты сворачиваются в 2δ₀).

**Входы правой части (все безусловные):**

* `Σ_{k<5}δ_k = 3h₁` (3 mod 8) — `OctalGammaBridge.sum_delta10_five_3mod8` (P1/γ₅-сумма);
* `Σ_{k<5}(9−2k)δ_k = 9h₁` (ord₁₀ = (p−1)/2) — `OctalUltimate.sum9_ten_classNumber`
  (Th.1-ветвь satz11; h₁ = h(−p) = номер класса ℚ(√−p));
* `Σ_{k<5}(9−2k)δ_k = 11h₁` (ord₁₀ = p−1) — `OctalUltimate.sum11_ten_classNumber`
  (Th.2-ветвь satz11).

**Следствия:**

* Th.1 (ord₁₀ = (p−1)/2): 2δ₀ = 9h₁ − 9h₁ = 0 **⟹ δ₀ = 0**;
* Th.2 (ord₁₀ = p−1):   2δ₀ = 11h₁ − 9h₁ = 2h₁ **⟹ δ₀ = h₁**.

Поскольку δ₀ = γ_{10,1} (`DeltaAdv3.delta_ten_zero_eq_gamma_ten_one`) и на 3 mod 8
(χ₂ = −1) RHS точки K1 равен `(1+χ₅)h₁/2`, получаем **саму точку `EB10 1` на 3 mod 8**:

* `EBlockB10K1_th1_of_ord` : K1 при `p % 8 = 3`, ord = (p−1)/2 (χ₅ = −1);
* `EBlockB10K1_th2_of_ord` : K1 при `p % 8 = 3`, ord = p−1 (χ₅ = +1).

**Дополнительно** (сжатие интерфейса def-целей): поскольку δ₀ закрыт, а
`δ₁ = γ_{5,1} − γ_{10,1}` (редукция (B4)):

* `th1_delta_goal_3mod8_of_K51` / `th2_delta_goal_3mod8_of_K51` — **полный δ-профиль
  Th.1/Th.2 (3 mod 8) из ОДНОЙ точки** `K51 = EblockB1_b5.1` (было: две точки K1 ∧ K51);
* `delta_ten_one_th1/th2_of_K51` — те же сборки на уровне скаляра δ₁.

Остаток по точке EB10 1 — только ветвь **7 mod 8** (δ₀ = h₁ − h₂/2, требует h₂ = h(−5p);
там (★) даёт лишь δ₀ + 2δ₁ = h₁ / 2h₁ — одного уравнения не хватает).

## Техническое

* §1 — (★); §2 — δ₀ = 0 / h₁; §3 — γ_{10,1} и сама точка K1; §4 — редукция def-целей
  к K51; §5 — витрины (ядро Lean): p = 67 (Th.1), p = 19 (Th.2) — впервые БЕЗ гипотез
  `EblockB1_b10`; §6 — kernel-аудит.
* Численная сверка: `ath/research/eb10_attack_check4.py` (точная арифметика, все
  простые p ≡ 3 mod 8 до 25000: (★) + 0/h₁ + ветви satz11 — 0 расхождений).
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace Eb10Attack

open GiriFreq

-- ============================================================
-- §1. СТРУКТУРНОЕ ЯДРО: 2·δ₀ = W − 3·S  (p ≡ 3 mod 8)
-- ============================================================

/-- **(★) 2·δ_{10,0} = Σ(9−2k)δ_k − 3·Σδ_k** (безусловно при `p ≡ 3 (mod 8)`):
чистая комбинация структурных тождеств `δ₂ = −δ₁` и `δ₄ = 2δ₀+δ₁`
(`OctalAdv2.delta10_two_eq_neg_one`, `OctalAdv2.delta10_four_eq`). -/
lemma two_delta_ten_zero_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp8 : p % 8 = 3) :
    2 * (delta p 10 0 : ℚ)
      = (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
        - 3 * (∑ k ∈ Finset.range 5, (delta p 10 k : ℚ)) := by
  have h21 : (delta p 10 2 : ℚ) = -(delta p 10 1 : ℚ) := by
    have h := OctalAdv2.delta10_two_eq_neg_one p hp8
    exact_mod_cast h
  have h40 : (delta p 10 4 : ℚ) = 2 * (delta p 10 0 : ℚ) + (delta p 10 1 : ℚ) := by
    have h := OctalAdv2.delta10_four_eq p hp8
    exact_mod_cast h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h21, h40]
  ring

-- ============================================================
-- §2. δ₀ НА ВЕТВЯХ 3 mod 8: 0 (Th.1) / h₁ (Th.2) — БЕЗ E-БЛОКА
-- ============================================================

/-- **δ₀ = 0** (Th.1: `p ≡ 3 (mod 8)`, `ord_p(10) = (p−1)/2`). Из (★) и двух
безусловных сумм (`Σδ = 3h₁`, `Σ(9−2k)δ = 9h₁`). Это LEANIFY №90, ветвь Th.1 —
БЕЗ точки `EBlockB10K1`. -/
theorem delta_ten_zero_th1_of_ord (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (delta p 10 0 : ℚ) = 0 := by
  have h2 := two_delta_ten_zero_eq p hp8
  have hW := OctalUltimate.sum9_ten_classNumber p hp7 hord
  have hS := OctalGammaBridge.sum_delta10_five_3mod8 p hp8 hp7
  rw [hW, hS] at h2
  linarith

/-- **δ₀ = h₁** (Th.2: `p ≡ 3 (mod 8)`, 10 — первообразный корень). Из (★) и двух
безусловных сумм (`Σδ = 3h₁`, `Σ(9−2k)δ = 11h₁`). LEANIFY №90, ветвь Th.2 —
БЕЗ точки `EBlockB10K1`. -/
theorem delta_ten_zero_th2_of_ord (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    (delta p 10 0 : ℚ) = OctalClose.h1 p := by
  have h2 := two_delta_ten_zero_eq p hp8
  have hW := OctalUltimate.sum11_ten_classNumber p hp7 hord
  have hS := OctalGammaBridge.sum_delta10_five_3mod8 p hp8 hp7
  rw [hW, hS] at h2
  linarith

-- ============================================================
-- §3. γ_{10,1} И САМА ТОЧКА EB10 1 НА 3 mod 8
-- ============================================================

/-- `γ_{10,1} = 0` (Th.1, 3 mod 8) — без E-блока (δ₀ = γ_{10,1}). -/
theorem gamma_ten_one_th1_of_ord (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (gamma p 10 1 : ℚ) = 0 := by
  rw [← DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p]
  exact delta_ten_zero_th1_of_ord p hp7 hp8 hord

/-- `γ_{10,1} = h₁` (Th.2, 3 mod 8) — без E-блока. -/
theorem gamma_ten_one_th2_of_ord (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    (gamma p 10 1 : ℚ) = OctalClose.h1 p := by
  rw [← DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p]
  exact delta_ten_zero_th2_of_ord p hp7 hp8 hord

/-- **ТОЧКА `EB10 1` (K1) при `p ≡ 3 mod 8`, Th.1** — ДОКАЗАНА (не гипотеза!):
на ветви χ₂ = −1, χ₅ = −1 (Эйлер) и RHS K1 = `(1+χ₅)h₁/2 = 0`, совпадая с γ_{10,1}. -/
theorem EBlockB10K1_th1_of_ord (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    DeltaAdv3.EBlockB10K1 p := by
  rw [DeltaAdv3.eblockB10_iff_gamma_one p hp7]
  have hd0 := delta_ten_zero_th1_of_ord p hp7 hp8 hord
  rw [← DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p, hd0]
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th1_three p hp8 hord]
    norm_num
  have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
    BerndtPilot3.chi_ten_eq_mul_q p
  simp only [hc2, hc5, hc10]
  ring

/-- **ТОЧКА `EB10 1` (K1) при `p ≡ 3 mod 8`, Th.2** — ДОКАЗАНА: χ₅ = +1,
RHS K1 = `(1+χ₅)h₁/2 = h₁` = γ_{10,1}. -/
theorem EBlockB10K1_th2_of_ord (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1) :
    DeltaAdv3.EBlockB10K1 p := by
  rw [DeltaAdv3.eblockB10_iff_gamma_one p hp7]
  have hd0 := delta_ten_zero_th2_of_ord p hp7 hp8 hord
  rw [← DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p, hd0]
  have hc2 : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th2_three p hp8 hord]
    norm_num
  have hc10 : (chi p 10 : ℚ) = (chi p 2 : ℚ) * (chi p 5 : ℚ) :=
    BerndtPilot3.chi_ten_eq_mul_q p
  simp only [hc2, hc5, hc10]
  ring

-- ============================================================
-- §4. РЕДУКЦИЯ DEF-ЦЕЛЕЙ 3 mod 8 К ОДНОЙ ТОЧКЕ K51
-- ============================================================

/-- **δ₁ = 3h₁/2 − h₂/4** (Th.1, 3 mod 8) из ОДНОЙ точки `K51` (γ_{5,1}):
δ₁ = γ_{5,1} − γ_{10,1} = γ_{5,1} − δ₀ = γ_{5,1} (δ₀ = 0 — §2). h₂ = h₅ = h(−5p). -/
theorem delta_ten_one_th1_of_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h5 : BerndtPilot7.EblockB1_b5 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (delta p 10 1 : ℚ) = 3 * OctalClose.h1 p / 2 - OctalClose.h2 p / 4 := by
  have hd0 := delta_ten_zero_th1_of_ord p hp7 hp8 hord
  have hg5 := BerndtPilot7.gamma_five_one_of_Eblock p hp7 h5
  have hc5 : (chi p 5 : ℚ) = -1 := by
    rw [BerndtPilot3.chi_five_th1_three p hp8 hord]
    norm_num
  rw [DeltaAdv3.delta_ten_one_eq_gamma_five_one_sub p,
    ← DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p, hd0, hg5, hc5]
  ring

/-- **δ₁ = −h₂/4** (Th.2, 3 mod 8) из ОДНОЙ точки `K51`: δ₁ = γ_{5,1} − h₁. -/
theorem delta_ten_one_th2_of_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h5 : BerndtPilot7.EblockB1_b5 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (delta p 10 1 : ℚ) = -(OctalClose.h2 p / 4) := by
  have hd0 := delta_ten_zero_th2_of_ord p hp7 hp8 hord
  have hg5 := BerndtPilot7.gamma_five_one_of_Eblock p hp7 h5
  have hc5 : (chi p 5 : ℚ) = 1 := by
    rw [BerndtPilot3.chi_five_th2_three p hp8 hord]
    norm_num
  rw [DeltaAdv3.delta_ten_one_eq_gamma_five_one_sub p,
    ← DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p, hd0, hg5, hc5]
  ring

/-- **def-цель Th.1 (b = 10, 3 mod 8) из ОДНОЙ точки K51** (было: K1 ∧ K51):
δ₀ = 0 закрыт безусловно (§2), остаётся δ₁ = 3h₁/2 − h₂/4 (γ_{5,1}). -/
theorem th1_delta_goal_3mod8_of_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h5 : BerndtPilot7.EblockB1_b5 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    GiriOctal.th1_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) := by
  rw [OctalGammaBridge.th1_delta_goal_3mod8_iff p hp8 hp7 hord (OctalClose.h2 p)]
  exact ⟨delta_ten_zero_th1_of_ord p hp7 hp8 hord,
    delta_ten_one_th1_of_K51 p hp7 h5 hp8 hord⟩

/-- **def-цель Th.2 (b = 10, 3 mod 8) из ОДНОЙ точки K51** (было: K1 ∧ K51). -/
theorem th2_delta_goal_3mod8_of_K51 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h5 : BerndtPilot7.EblockB1_b5 p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    GiriOctal.th2_delta_goal_3mod8 p (OctalClose.h1 p) (OctalClose.h2 p) := by
  rw [OctalGammaBridge.th2_delta_goal_3mod8_iff p hp8 hp7 hord (OctalClose.h2 p)]
  exact ⟨delta_ten_zero_th2_of_ord p hp7 hp8 hord,
    delta_ten_one_th2_of_K51 p hp7 h5 hp8 hord⟩

-- ============================================================
-- §5. ВИТРИНЫ (ядро Lean; БЕЗ гипотез EblockB1_b10)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА: δ₀ = 0 при p = 67 (Th.1, ord₁₀ = 33) — ТОЛЬКО из ord-факта (без K1). -/
theorem delta_ten_zero_sixtyseven_via_ord : (delta 67 10 0 : ℚ) = 0 :=
  delta_ten_zero_th1_of_ord 67 (by norm_num) (by norm_num) OctalUltimate.orderOf_10_sixtyseven

/-- ВИТРИНА: сама точка `EB10 1` при p = 67 — доказана (без `EblockB1_b10_67`!). -/
theorem EBlockB10K1_sixtyseven_via_ord : DeltaAdv3.EBlockB10K1 67 :=
  EBlockB10K1_th1_of_ord 67 (by norm_num) (by norm_num) OctalUltimate.orderOf_10_sixtyseven

/-- ВИТРИНА: δ₁ = −3 при p = 67 из ОДНОЙ точки K51 (было нужно K1 ∧ K51). -/
theorem delta_ten_one_sixtyseven_via_K51 : (delta 67 10 1 : ℚ) = -3 := by
  have h := delta_ten_one_th1_of_K51 67 (by norm_num)
    BerndtPilot7.EblockB1_b5_sixtyseven (by norm_num) OctalUltimate.orderOf_10_sixtyseven
  have h1v : OctalClose.h1 67 = 1 := BerndtPilot3.h1_val_sixtyseven
  have h5v : OctalClose.h2 67 = 18 := BerndtPilot3.h5_val_sixtyseven
  rw [h, h1v, h5v]
  norm_num

/-- ВИТРИНА: полный δ-профиль Th.1 (b = 10) при p = 67 из ОДНОЙ точки K51. -/
theorem th1_goal_sixtyseven_via_K51 :
    GiriOctal.th1_delta_goal_3mod8 67 (OctalClose.h1 67) (OctalClose.h2 67) :=
  th1_delta_goal_3mod8_of_K51 67 (by norm_num)
    BerndtPilot7.EblockB1_b5_sixtyseven (by norm_num) OctalUltimate.orderOf_10_sixtyseven

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА: δ₀ = h₁ = 1 при p = 19 (Th.2, ord₁₀ = 18) — без K1. -/
theorem delta_ten_zero_nineteen_via_ord : (delta 19 10 0 : ℚ) = 1 := by
  have h := delta_ten_zero_th2_of_ord 19 (by norm_num) (by norm_num)
    (by simpa using OctalClose.orderOf_10_nineteen)
  have h1v : OctalClose.h1 19 = 1 := BerndtPilot2.h1_val_nineteen
  rw [h, h1v]

/-- ВИТРИНА: сама точка `EB10 1` при p = 19 (Th.2) — доказана (без гипотез). -/
theorem EBlockB10K1_nineteen_via_ord : DeltaAdv3.EBlockB10K1 19 :=
  EBlockB10K1_th2_of_ord 19 (by norm_num) (by norm_num)
    (by simpa using OctalClose.orderOf_10_nineteen)

end Showcases

-- ============================================================
-- §6. АУДИТ ЯДРА
-- ============================================================

#print axioms Eb10Attack.two_delta_ten_zero_eq
#print axioms Eb10Attack.delta_ten_zero_th1_of_ord
#print axioms Eb10Attack.delta_ten_zero_th2_of_ord
#print axioms Eb10Attack.gamma_ten_one_th1_of_ord
#print axioms Eb10Attack.gamma_ten_one_th2_of_ord
#print axioms Eb10Attack.EBlockB10K1_th1_of_ord
#print axioms Eb10Attack.EBlockB10K1_th2_of_ord
#print axioms Eb10Attack.delta_ten_one_th1_of_K51
#print axioms Eb10Attack.delta_ten_one_th2_of_K51
#print axioms Eb10Attack.th1_delta_goal_3mod8_of_K51
#print axioms Eb10Attack.th2_delta_goal_3mod8_of_K51
#print axioms Eb10Attack.EBlockB10K1_sixtyseven_via_ord

end Eb10Attack
