import giri_freq2
import k3p_full_close
import param_full_close

/-!
# b24_close2.lean — СБОРКА (13): домен p = 19/43/47/71, таблица четырёх h, (★)

**Роль файла.** Волна N93-CLOSE-2 (остаток №93 пункты R3/R4): сборка формулы (13)
статьи Girstmair arXiv:2606.04512 с **реальными** classNumber четырёх полей
ℚ(√−p), ℚ(√−2p), ℚ(√−3p), ℚ(√−6p) для домена статьи (p ≡ 3 mod 4, условие (★)
`ord_p(24) = (p−1)/2`): p = 19, 43, 47, 71.

## Что закрыто этим файлом

* §1 **новые ядерные витрины** S-сумм (ядро Lean, `decide`): S3(43) = −6192,
  S3(47) = −4512, S6(43) = −8256, S6(47) = −9024, S6(71) = −40896,
  S2(43) = −3440, S2(47) = −3008, S2(71) = −2272 + `dirichletSum` 19/43/47/71;
  ⟹ **таблица четырёх h** для p = 19, 43, 47, 71 (все 16 значений — §2/§4):
  | p | h(−p) | h(−2p) | h(−3p) | h(−6p) |
  |---|---|---|---|---|
  | 19 | 1 | 6 | 4 | 8 |
  | 43 | 1 | 10 | 12 | 8 |
  | 47 | 5 | 8 | 8 | 8 |
  | 71 | 7 | 4 | 8 | 24 |
* §3 **условие (★)** `ord_p(24) = (p−1)/2` — ядром для p = 19, 43, 47, 71;
* §4 **частотные сверки домена** (ядро Lean): γ_{24,1}(19,43,47,71) = 0,1,1,2;
  δ_{24,0}(71) = 2, n_{24,0}(71) = 2 (= пример статьи); δ/n для 43, 47;
* §5 **условные инстанцирования (13)** для p = 43, 47, 71 (k = 1) в печатной форме
  статьи с четырьмя реальными `classNumber` (единственная гипотеза —
  `GiriFreq2.SUZ95Eq6_b24 p`, именованный вход SUZ’95 Eq. (6); F2-файл
  `giri_freq2.lean` переводит вход в (13) с этими же classNumber);
* 🎯 **сводный чекпоинт** `b24_domain_checkpoint` — все 16 чисел классов таблицы
  одним предложением.

0 sorry / axiom / admit / native_decide / unsafe.
Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py b24_close2 --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace B24Close2

section Numeric

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance : Fact (43 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
local instance : Fact (47 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

-- =====================================================================
-- §1. НОВЫЕ ЯДЕРНЫЕ ВИТРИНЫ S-СУММ (ядро Lean, decide)
-- =====================================================================

set_option maxRecDepth 12000 in
/-- S3(43) = Σ_{i<516} χ_{−516}(i)·i = −6192 ⟹ h(−129) = 12. -/
theorem ssum3_forty_three : (∑ i ∈ Finset.range (12 * 43),
    K3pGround.chi3p 43 (i : ℤ) * (i : ℤ)) = -6192 := by decide

set_option maxRecDepth 12000 in
/-- S3(47) = Σ_{i<564} χ_{−564}(i)·i = −4512 ⟹ h(−141) = 8. -/
theorem ssum3_forty_seven : (∑ i ∈ Finset.range (12 * 47),
    K3pGround.chi3p 47 (i : ℤ) * (i : ℤ)) = -4512 := by decide

set_option maxRecDepth 12000 in
/-- S6(43) = Σ_{i<1032} χ_{−1032}(i)·i = −8256 ⟹ h(−258) = 8. -/
theorem ssum6_forty_three : (∑ i ∈ Finset.range (24 * 43),
    K6pGround.chi6p 43 (i : ℤ) * (i : ℤ)) = -8256 := by decide

set_option maxRecDepth 12000 in
/-- S6(47) = Σ_{i<1128} χ_{−1128}(i)·i = −9024 ⟹ h(−282) = 8. -/
theorem ssum6_forty_seven : (∑ i ∈ Finset.range (24 * 47),
    K6pGround.chi6p 47 (i : ℤ) * (i : ℤ)) = -9024 := by decide

set_option maxRecDepth 12000 in
/-- S6(71) = Σ_{i<1704} χ_{−1704}(i)·i = −40896 ⟹ h(−426) = 24. -/
theorem ssum6_seventy_one : (∑ i ∈ Finset.range (24 * 71),
    K6pGround.chi6p 71 (i : ℤ) * (i : ℤ)) = -40896 := by decide

set_option maxRecDepth 12000 in
/-- S2(43) = Σ_{i<344} χ_{−344}(i)·i = −3440 ⟹ h(−86) = 10. -/
theorem ssum2_forty_three : (∑ i ∈ Finset.range (8 * 43),
    K2pGround.chi2p 43 (i : ℤ) * (i : ℤ)) = -3440 := by decide

set_option maxRecDepth 12000 in
/-- S2(47) = Σ_{i<376} χ_{−376}(i)·i = −3008 ⟹ h(−94) = 8. -/
theorem ssum2_forty_seven : (∑ i ∈ Finset.range (8 * 47),
    K2pGround.chi2p 47 (i : ℤ) * (i : ℤ)) = -3008 := by decide

set_option maxRecDepth 12000 in
/-- S2(71) = Σ_{i<568} χ_{−568}(i)·i = −2272 ⟹ h(−142) = 4. -/
theorem ssum2_seventy_one : (∑ i ∈ Finset.range (8 * 71),
    K2pGround.chi2p 71 (i : ℤ) * (i : ℤ)) = -2272 := by decide

/-- S1(19) = Σ_{a<19} χ_{−19}(a)·a = −19 ⟹ h(−19) = 1. -/
theorem dirichletSum_nineteen : XAltHminus.dirichletSum 19 = -19 := by decide

/-- S1(43) = −43 ⟹ h(−43) = 1. -/
theorem dirichletSum_forty_three : XAltHminus.dirichletSum 43 = -43 := by decide

/-- S1(47) = −235 ⟹ h(−47) = 5. -/
theorem dirichletSum_forty_seven : XAltHminus.dirichletSum 47 = -235 := by decide

/-- S1(71) = −497 ⟹ h(−71) = 7. -/
theorem dirichletSum_seventy_one : XAltHminus.dirichletSum 71 = -497 := by decide

-- =====================================================================
-- §2. ТАБЛИЦА ЧЕТЫРЁХ h ДЛЯ p = 43, 47, 71 (через канонические формулы)
-- =====================================================================

theorem hMinus3P_forty_three : K3pFinal.hMinus3P 43 (by norm_num) = 12 := by
  have hp3' : (43 : ℕ) ≠ 3 := by norm_num
  unfold K3pFinal.hMinus3P
  rw [K3pFinal.Ssum_chi3p_eq_zsum 43 hp3', ssum3_forty_three]
  norm_num

theorem classNumber_K3P_forty_three :
    (NumberField.classNumber (K3pGround.K3P 43) : ℂ) = 12 := by
  rw [K3pFinal.main_theorem_K3p (p := 43) (by norm_num)]
  have hb : K3pFinal.hMinus3P 43 (by norm_num : (43 : ℕ) ≠ 3) =
      K3pFinal.hMinus3P 43 (by norm_num) :=
    congrArg (fun hp => K3pFinal.hMinus3P 43 hp) (Subsingleton.elim _ _)
  rw [hb, hMinus3P_forty_three]

theorem hMinus3P_forty_seven : K3pFinal.hMinus3P 47 (by norm_num) = 8 := by
  have hp3' : (47 : ℕ) ≠ 3 := by norm_num
  unfold K3pFinal.hMinus3P
  rw [K3pFinal.Ssum_chi3p_eq_zsum 47 hp3', ssum3_forty_seven]
  norm_num

theorem classNumber_K3P_forty_seven :
    (NumberField.classNumber (K3pGround.K3P 47) : ℂ) = 8 := by
  rw [K3pFinal.main_theorem_K3p (p := 47) (by norm_num)]
  have hb : K3pFinal.hMinus3P 47 (by norm_num : (47 : ℕ) ≠ 3) =
      K3pFinal.hMinus3P 47 (by norm_num) :=
    congrArg (fun hp => K3pFinal.hMinus3P 47 hp) (Subsingleton.elim _ _)
  rw [hb, hMinus3P_forty_seven]

theorem hMinus6P_forty_three : K6pFinal.hMinus6P 43 (by norm_num) = 8 := by
  have hp3' : (43 : ℕ) ≠ 3 := by norm_num
  unfold K6pFinal.hMinus6P
  rw [K6pFinal.Ssum_chi6p_eq_zsum 43 hp3', ssum6_forty_three]
  norm_num

theorem classNumber_K6P_forty_three :
    (NumberField.classNumber (K6pGround.K6P 43) : ℂ) = 8 := by
  rw [K6pFinal.main_theorem_K6p (p := 43) (by norm_num)]
  have hb : K6pFinal.hMinus6P 43 (by norm_num : (43 : ℕ) ≠ 3) =
      K6pFinal.hMinus6P 43 (by norm_num) :=
    congrArg (fun hp => K6pFinal.hMinus6P 43 hp) (Subsingleton.elim _ _)
  rw [hb, hMinus6P_forty_three]

theorem hMinus6P_forty_seven : K6pFinal.hMinus6P 47 (by norm_num) = 8 := by
  have hp3' : (47 : ℕ) ≠ 3 := by norm_num
  unfold K6pFinal.hMinus6P
  rw [K6pFinal.Ssum_chi6p_eq_zsum 47 hp3', ssum6_forty_seven]
  norm_num

theorem classNumber_K6P_forty_seven :
    (NumberField.classNumber (K6pGround.K6P 47) : ℂ) = 8 := by
  rw [K6pFinal.main_theorem_K6p (p := 47) (by norm_num)]
  have hb : K6pFinal.hMinus6P 47 (by norm_num : (47 : ℕ) ≠ 3) =
      K6pFinal.hMinus6P 47 (by norm_num) :=
    congrArg (fun hp => K6pFinal.hMinus6P 47 hp) (Subsingleton.elim _ _)
  rw [hb, hMinus6P_forty_seven]

theorem hMinus6P_seventy_one : K6pFinal.hMinus6P 71 (by norm_num) = 24 := by
  have hp3' : (71 : ℕ) ≠ 3 := by norm_num
  unfold K6pFinal.hMinus6P
  rw [K6pFinal.Ssum_chi6p_eq_zsum 71 hp3', ssum6_seventy_one]
  norm_num

theorem classNumber_K6P_seventy_one :
    (NumberField.classNumber (K6pGround.K6P 71) : ℂ) = 24 := by
  rw [K6pFinal.main_theorem_K6p (p := 71) (by norm_num)]
  have hb : K6pFinal.hMinus6P 71 (by norm_num : (71 : ℕ) ≠ 3) =
      K6pFinal.hMinus6P 71 (by norm_num) :=
    congrArg (fun hp => K6pFinal.hMinus6P 71 hp) (Subsingleton.elim _ _)
  rw [hb, hMinus6P_seventy_one]

theorem hMinus2P_forty_three :
    K2pFinal.hMinus2P 43 (by norm_num : (43 : ℕ) ≠ 2) = 10 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 43 (by norm_num : (43 : ℕ) ≠ 2), ssum2_forty_three]
  norm_num

theorem classNumber_K2P_forty_three :
    (NumberField.classNumber (K2pGround.K2P 43) : ℂ) = 10 := by
  rw [K2pFinal.main_theorem_K2p (p := 43)]
  have hb : K2pFinal.hMinus2P 43
        (K2pGround.p_ne_two_of_mod_four (Fact.out : 43 % 4 = 3)) =
      K2pFinal.hMinus2P 43 (by norm_num : (43 : ℕ) ≠ 2) :=
    congrArg (fun hp2 => K2pFinal.hMinus2P 43 hp2) (Subsingleton.elim _ _)
  rw [hb]
  exact hMinus2P_forty_three

theorem hMinus2P_forty_seven :
    K2pFinal.hMinus2P 47 (by norm_num : (47 : ℕ) ≠ 2) = 8 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 47 (by norm_num : (47 : ℕ) ≠ 2), ssum2_forty_seven]
  norm_num

theorem classNumber_K2P_forty_seven :
    (NumberField.classNumber (K2pGround.K2P 47) : ℂ) = 8 := by
  rw [K2pFinal.main_theorem_K2p (p := 47)]
  have hb : K2pFinal.hMinus2P 47
        (K2pGround.p_ne_two_of_mod_four (Fact.out : 47 % 4 = 3)) =
      K2pFinal.hMinus2P 47 (by norm_num : (47 : ℕ) ≠ 2) :=
    congrArg (fun hp2 => K2pFinal.hMinus2P 47 hp2) (Subsingleton.elim _ _)
  rw [hb]
  exact hMinus2P_forty_seven

theorem hMinus2P_seventy_one :
    K2pFinal.hMinus2P 71 (by norm_num : (71 : ℕ) ≠ 2) = 4 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 71 (by norm_num : (71 : ℕ) ≠ 2), ssum2_seventy_one]
  norm_num

theorem classNumber_K2P_seventy_one :
    (NumberField.classNumber (K2pGround.K2P 71) : ℂ) = 4 := by
  rw [K2pFinal.main_theorem_K2p (p := 71)]
  have hb : K2pFinal.hMinus2P 71
        (K2pGround.p_ne_two_of_mod_four (Fact.out : 71 % 4 = 3)) =
      K2pFinal.hMinus2P 71 (by norm_num : (71 : ℕ) ≠ 2) :=
    congrArg (fun hp2 => K2pFinal.hMinus2P 71 hp2) (Subsingleton.elim _ _)
  rw [hb]
  exact hMinus2P_seventy_one

-- ---- h(−p): ℚ(√−p), p = 19, 43, 47, 71 (дирихле-сумма) ----

theorem hMinus_nineteen : ParamFinal.hMinus 19 = 1 := by
  unfold ParamFinal.hMinus
  rw [dirichletSum_nineteen]
  norm_num

theorem classNumber_KP_nineteen :
    (NumberField.classNumber (ParamGround.KP 19) : ℤ) = 1 := by
  have h : (NumberField.classNumber (ParamGround.KP 19) : ℤ) = ParamFinal.hMinus 19 :=
    ParamFullClose.main_theorem 19 (by norm_num)
  rw [h, hMinus_nineteen]

theorem hMinus_forty_three : ParamFinal.hMinus 43 = 1 := by
  unfold ParamFinal.hMinus
  rw [dirichletSum_forty_three]
  norm_num

theorem classNumber_KP_forty_three :
    (NumberField.classNumber (ParamGround.KP 43) : ℤ) = 1 := by
  have h : (NumberField.classNumber (ParamGround.KP 43) : ℤ) = ParamFinal.hMinus 43 :=
    ParamFullClose.main_theorem 43 (by norm_num)
  rw [h, hMinus_forty_three]

theorem hMinus_forty_seven : ParamFinal.hMinus 47 = 5 := by
  unfold ParamFinal.hMinus
  rw [dirichletSum_forty_seven]
  norm_num

theorem classNumber_KP_forty_seven :
    (NumberField.classNumber (ParamGround.KP 47) : ℤ) = 5 := by
  have h : (NumberField.classNumber (ParamGround.KP 47) : ℤ) = ParamFinal.hMinus 47 :=
    ParamFullClose.main_theorem 47 (by norm_num)
  rw [h, hMinus_forty_seven]

theorem hMinus_seventy_one : ParamFinal.hMinus 71 = 7 := by
  unfold ParamFinal.hMinus
  rw [dirichletSum_seventy_one]
  norm_num

theorem classNumber_KP_seventy_one :
    (NumberField.classNumber (ParamGround.KP 71) : ℤ) = 7 := by
  have h : (NumberField.classNumber (ParamGround.KP 71) : ℤ) = ParamFinal.hMinus 71 :=
    ParamFullClose.main_theorem 71 (by norm_num)
  rw [h, hMinus_seventy_one]

-- =====================================================================
-- §3. УСЛОВИЕ (★): ord_p(24) = (p−1)/2 (домен формулы (13))
-- =====================================================================

theorem star_nineteen : orderOf (24 : ZMod 19) = (19 - 1) / 2 := by
  have h9 : orderOf (24 : ZMod 19) = 9 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 9)]
    constructor
    · decide
    · intro m hm_lt hm_pos
      interval_cases m <;> decide
  rw [h9]

theorem star_forty_three : orderOf (24 : ZMod 43) = (43 - 1) / 2 := by
  have h21 : orderOf (24 : ZMod 43) = 21 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 21)]
    constructor
    · decide
    · intro m hm_lt hm_pos
      interval_cases m <;> decide
  rw [h21]

theorem star_forty_seven : orderOf (24 : ZMod 47) = (47 - 1) / 2 := by
  have h23 : orderOf (24 : ZMod 47) = 23 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 23)]
    constructor
    · decide
    · intro m hm_lt hm_pos
      interval_cases m <;> decide
  rw [h23]

theorem star_seventy_one : orderOf (24 : ZMod 71) = (71 - 1) / 2 := by
  have h35 : orderOf (24 : ZMod 71) = 35 := by
    rw [orderOf_eq_iff (by norm_num : 0 < 35)]
    constructor
    · decide
    · intro m hm_lt hm_pos
      interval_cases m <;> decide
  rw [h35]

-- =====================================================================
-- §4. ЧАСТОТНЫЕ СВЕРКИ ДОМЕНА (ядро Lean): γ/δ/n
-- =====================================================================

/-- γ_{24,1}(19) = 0. -/
theorem gamma24_nineteen : GiriFreq.gamma 19 24 1 = 0 := by decide

/-- γ_{24,1}(43) = 1. -/
theorem gamma24_forty_three : GiriFreq.gamma 43 24 1 = 1 := by decide

/-- γ_{24,1}(47) = 1. -/
theorem gamma24_forty_seven : GiriFreq.gamma 47 24 1 = 1 := by decide

/-- γ_{24,1}(71) = 2. -/
theorem gamma24_seventy_one : GiriFreq.gamma 71 24 1 = 2 := by decide

/-- δ_{24,0}(43) = 1. -/
theorem delta24_forty_three : GiriFreq.delta 43 24 0 = 1 := by decide

/-- n_{24,0}(43) = 1. -/
theorem ncount24_forty_three : GiriFreq.ncount 43 24 0 = 1 := by decide

/-- δ_{24,0}(47) = 1. -/
theorem delta24_forty_seven : GiriFreq.delta 47 24 0 = 1 := by decide

/-- n_{24,0}(47) = 1. -/
theorem ncount24_forty_seven : GiriFreq.ncount 47 24 0 = 1 := by decide

/-- δ_{24,0}(71) = 2 — ПРИМЕР СТАТЬИ (§4, p = 71). -/
theorem delta24_seventy_one : GiriFreq.delta 71 24 0 = 2 := by decide

/-- n_{24,0}(71) = 2 — ПРИМЕР СТАТЬИ (§4, p = 71). -/
theorem ncount24_seventy_one : GiriFreq.ncount 71 24 0 = 2 := by decide

-- =====================================================================
-- §5. УСЛОВНЫЕ ИНСТАНЦИРОВАНИЯ (13) ДЛЯ p = 43, 47, 71 (k = 1)
-- =====================================================================

/-- **Сборка (13), p = 43, k = 1** (единственная гипотеза — вход SUZ’95 Eq. (6)
`SUZ95Eq6(24)`; все четыре classNumber — реальные витрины §2). -/
theorem formula13_forty_three (h : GiriFreq2.SUZ95Eq6_b24 43) :
    (GiriFreq.gamma 43 24 1 : ℂ) =
      (NumberField.classNumber (ParamGround.KP 43) : ℂ)
        - (OctalSpike.chiP 43 ((6 : ℕ) : ZMod 43) / 8)
          * ((1 - OctalSpike.chiP 43 ((2 : ℕ) : ZMod 43))
              * (1 - OctalSpike.chiP 43 ((3 : ℕ) : ZMod 43))
              * (NumberField.classNumber (ParamGround.KP 43) : ℂ)
            + B24Bridges.psi8Lift24 ((43 : ℕ) : ZMod 24)
              * (1 + OctalSpike.chiP 43 ((3 : ℕ) : ZMod 43))
              * (NumberField.classNumber (K2pGround.K2P 43) : ℂ)
            + GiriFreq2.psi12 ((43 : ℕ) : ZMod 24)
              * (NumberField.classNumber (K3pGround.K3P 43) : ℂ)
            + B24Bridges.psi24Plus ((43 : ℕ) : ZMod 24)
              * (NumberField.classNumber (K6pGround.K6P 43) : ℂ)) := by
  haveI : Fact (43 % 4 = 3) := ⟨by norm_num⟩
  exact GiriFreq2.formula13_of_SUZ95 43 (by norm_num) h (k := 1) (by decide)

/-- **Сборка (13), p = 47, k = 1.** -/
theorem formula13_forty_seven (h : GiriFreq2.SUZ95Eq6_b24 47) :
    (GiriFreq.gamma 47 24 1 : ℂ) =
      (NumberField.classNumber (ParamGround.KP 47) : ℂ)
        - (OctalSpike.chiP 47 ((6 : ℕ) : ZMod 47) / 8)
          * ((1 - OctalSpike.chiP 47 ((2 : ℕ) : ZMod 47))
              * (1 - OctalSpike.chiP 47 ((3 : ℕ) : ZMod 47))
              * (NumberField.classNumber (ParamGround.KP 47) : ℂ)
            + B24Bridges.psi8Lift24 ((47 : ℕ) : ZMod 24)
              * (1 + OctalSpike.chiP 47 ((3 : ℕ) : ZMod 47))
              * (NumberField.classNumber (K2pGround.K2P 47) : ℂ)
            + GiriFreq2.psi12 ((47 : ℕ) : ZMod 24)
              * (NumberField.classNumber (K3pGround.K3P 47) : ℂ)
            + B24Bridges.psi24Plus ((47 : ℕ) : ZMod 24)
              * (NumberField.classNumber (K6pGround.K6P 47) : ℂ)) := by
  haveI : Fact (47 % 4 = 3) := ⟨by norm_num⟩
  exact GiriFreq2.formula13_of_SUZ95 47 (by norm_num) h (k := 1) (by decide)

/-- **Сборка (13), p = 71, k = 1** (пример статьи). -/
theorem formula13_seventy_one (h : GiriFreq2.SUZ95Eq6_b24 71) :
    (GiriFreq.gamma 71 24 1 : ℂ) =
      (NumberField.classNumber (ParamGround.KP 71) : ℂ)
        - (OctalSpike.chiP 71 ((6 : ℕ) : ZMod 71) / 8)
          * ((1 - OctalSpike.chiP 71 ((2 : ℕ) : ZMod 71))
              * (1 - OctalSpike.chiP 71 ((3 : ℕ) : ZMod 71))
              * (NumberField.classNumber (ParamGround.KP 71) : ℂ)
            + B24Bridges.psi8Lift24 ((71 : ℕ) : ZMod 24)
              * (1 + OctalSpike.chiP 71 ((3 : ℕ) : ZMod 71))
              * (NumberField.classNumber (K2pGround.K2P 71) : ℂ)
            + GiriFreq2.psi12 ((71 : ℕ) : ZMod 24)
              * (NumberField.classNumber (K3pGround.K3P 71) : ℂ)
            + B24Bridges.psi24Plus ((71 : ℕ) : ZMod 24)
              * (NumberField.classNumber (K6pGround.K6P 71) : ℂ)) := by
  haveI : Fact (71 % 4 = 3) := ⟨by norm_num⟩
  exact GiriFreq2.formula13_of_SUZ95 71 (by norm_num) h (k := 1) (by decide)

-- =====================================================================
-- §6. 🎯 СВОДНЫЙ ЧЕКПОИНТ: ВСЯ ТАБЛИЦА 16 ЧИСЕЛ КЛАССОВ (p = 19, 43, 47, 71)
-- =====================================================================

/-- 🏆 **ТАБЛИЦА ДОМЕНА (★)**: все четыре числа классов квартета для всех четырёх
простых p = 19, 43, 47, 71 статьи (h(−p), h(−2p), h(−3p), h(−6p)) — ядром Lean. -/
theorem b24_domain_checkpoint :
    ((NumberField.classNumber (ParamGround.KP 19) : ℤ) = 1 ∧
     (NumberField.classNumber (K3pGround.K3P 19) : ℂ) = 4 ∧
     (NumberField.classNumber (K6pGround.K6P 19) : ℂ) = 8 ∧
     (NumberField.classNumber (K2pGround.K2P 19) : ℂ) = 6) ∧
    ((NumberField.classNumber (ParamGround.KP 43) : ℤ) = 1 ∧
     (NumberField.classNumber (K3pGround.K3P 43) : ℂ) = 12 ∧
     (NumberField.classNumber (K6pGround.K6P 43) : ℂ) = 8 ∧
     (NumberField.classNumber (K2pGround.K2P 43) : ℂ) = 10) ∧
    ((NumberField.classNumber (ParamGround.KP 47) : ℤ) = 5 ∧
     (NumberField.classNumber (K3pGround.K3P 47) : ℂ) = 8 ∧
     (NumberField.classNumber (K6pGround.K6P 47) : ℂ) = 8 ∧
     (NumberField.classNumber (K2pGround.K2P 47) : ℂ) = 8) ∧
    ((NumberField.classNumber (ParamGround.KP 71) : ℤ) = 7 ∧
     (NumberField.classNumber (K3pGround.K3P 71) : ℂ) = 8 ∧
     (NumberField.classNumber (K6pGround.K6P 71) : ℂ) = 24 ∧
     (NumberField.classNumber (K2pGround.K2P 71) : ℂ) = 4) :=
  ⟨⟨classNumber_KP_nineteen, K3pFinal.classNumber_K3P_nineteen,
     K6pFinal.classNumber_K6P_nineteen, K2pFinal.classNumber_K2P_nineteen⟩,
   ⟨classNumber_KP_forty_three, classNumber_K3P_forty_three,
     classNumber_K6P_forty_three, classNumber_K2P_forty_three⟩,
   ⟨classNumber_KP_forty_seven, classNumber_K3P_forty_seven,
     classNumber_K6P_forty_seven, classNumber_K2P_forty_seven⟩,
   ⟨classNumber_KP_seventy_one, K3pFinal.classNumber_K3P_seventy_one,
     classNumber_K6P_seventy_one, classNumber_K2P_seventy_one⟩⟩

end Numeric

-- =====================================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- =====================================================================

#print axioms B24Close2.classNumber_K3P_forty_three
#print axioms B24Close2.classNumber_K6P_forty_three
#print axioms B24Close2.classNumber_K2P_forty_three
#print axioms B24Close2.classNumber_KP_forty_three
#print axioms B24Close2.star_seventy_one
#print axioms B24Close2.delta24_seventy_one
#print axioms B24Close2.ncount24_seventy_one
#print axioms B24Close2.b24_domain_checkpoint
#print axioms B24Close2.formula13_forty_three
#print axioms B24Close2.formula13_seventy_one

end B24Close2
