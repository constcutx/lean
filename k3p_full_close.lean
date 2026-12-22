import k3p_final

/-!
# k3p_full_close.lean — R4: ℚ-форма K3p (`K3pGround.main_goal` ЗАКРЫТА)

**Роль файла.** Последний формальный шаг K3p-конвейера из остатка №93
(пункт R4 верификации `n93_verify.md` §3): упаковка 🏆 `K3pFinal.main_theorem_K3p`
(ℂ-форма `classNumber (K3P p) = −S3/(12p)`) в ℚ-форму — ровно ту def-цель
`K3pGround.main_goal (hMinus3P : ℕ → ℚ)`, которая была объявлена в `k3p_ground.lean`
(§4; первый из конвейеров, у которого такая упаковка реально закрывается).

* `h3Rat p = −(S3 : ℚ)/(12p)`, `S3 = Σ_{i<12p} χ_{−12p}(i)·i` — ядерная ℤ-сумма,
  та же нормировка, что в витринах `k3p_final.lean` §10 (для не-простых `p` — 0,
  т.к. `main_goal` требует функцию `ℕ → ℚ`);
* `main_goal_proved : K3pGround.main_goal h3Rat` — 🎯 закрытие def-цели;
* `main_theorem_K3p_full` — главная теорема в ℚ-форме;
* витрины ℚ: `h3Rat 7 = 4`, `h3Rat 71 = 8` (через ℂ-витрины `k3p_final` §10).

0 sorry / axiom / admit / native_decide / unsafe.
Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k3p_full_close --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace K3pFullClose

/-- Ядро ℚ-формы: `−(S3 : ℚ)/(12p)`, `S3 = Σ_{i<12p} χ_{−12p}(i)·i`
(Fact-инстанс простоты передаётся явным аргументом). -/
noncomputable def h3Core (p : ℕ) (hp : Fact p.Prime) : ℚ :=
  -(((∑ i ∈ Finset.range (12 * p), K3pGround.chi3p p (i : ℤ) * (i : ℤ) : ℤ)) : ℚ)
    / ((12 * p : ℕ) : ℚ)

/-- ℚ-форма h(−3p): `h3Core` для простых `p`, иначе 0. -/
noncomputable def h3Rat (p : ℕ) : ℚ :=
  if hp : Nat.Prime p then h3Core p ⟨hp⟩ else 0

/-- 🎯 **ЦЕЛЬ `K3pGround.main_goal` ЗАКРЫТА**: `h(−3p) = h3Rat p` в ℚ-форме для
всех простых p ≡ 3 (mod 4), p ≠ 3 (мост ℂ-финала `K3pFinal.main_theorem_K3p` +
`Ssum_chi3p_eq_zsum` + инъективность ℚ → ℂ). -/
theorem main_goal_proved : K3pGround.main_goal h3Rat := by
  intro p hpp hmod hp3'
  have hp' : Nat.Prime p := hpp.out
  haveI : Fact p.Prime := ⟨hp'⟩
  haveI : Fact (p % 4 = 3) := hmod
  have hval : h3Rat p =
      -(((∑ i ∈ Finset.range (12 * p), K3pGround.chi3p p (i : ℤ) * (i : ℤ) : ℤ)) : ℚ)
        / ((12 * p : ℕ) : ℚ) := by
    unfold h3Rat
    rw [dif_pos hp']
    unfold h3Core
    rfl
  have h1 : (NumberField.classNumber (K3pGround.K3P p) : ℂ) =
      -(((∑ i ∈ Finset.range (12 * p), K3pGround.chi3p p (i : ℤ) * (i : ℤ) : ℤ)) : ℂ)
        / ((12 * p : ℕ) : ℂ) := by
    rw [K3pFinal.main_theorem_K3p p hp3']
    unfold K3pFinal.hMinus3P
    rw [K3pFinal.Ssum_chi3p_eq_zsum p hp3']
  have h2 : (((NumberField.classNumber (K3pGround.K3P p) : ℚ)) : ℂ) =
      ((-(((∑ i ∈ Finset.range (12 * p), K3pGround.chi3p p (i : ℤ) * (i : ℤ) : ℤ)) : ℚ)
        / ((12 * p : ℕ) : ℚ) : ℚ) : ℂ) := by
    push_cast
    push_cast at h1
    rw [div_eq_mul_inv] at h1
    rw [div_eq_mul_inv]
    exact h1
  rw [hval]
  exact Rat.cast_injective h2

/-- 🏆 **Главная теорема K3p в ℚ-форме** (инстанс `main_goal_proved`):
`classNumber ℚ(√−3p) = h3Rat p = −S3/(12p)`. -/
theorem main_theorem_K3p_full (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    (NumberField.classNumber (K3pGround.K3P p) : ℚ) = h3Rat p :=
  main_goal_proved p hp3'

-- =====================================================================
-- ВИТРИНЫ ℚ (через ℂ-витрины k3p_final §10: h(−84)=4, h(−852)=8)
-- =====================================================================

/-- Витрина p = 7: `h3Rat 7 = 4`. -/
theorem h3Rat_seven : h3Rat 7 = 4 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (7 % 4 = 3) := ⟨by norm_num⟩
  have h := main_theorem_K3p_full 7 (by norm_num)
  rw [← h]
  have h2 : (((NumberField.classNumber (K3pGround.K3P 7) : ℚ)) : ℂ) =
      (((4 : ℚ)) : ℂ) := by
    push_cast
    exact K3pFinal.classNumber_K3P_seven
  exact Rat.cast_injective h2

/-- Витрина p = 71: `h3Rat 71 = 8`. -/
theorem h3Rat_seventy_one : h3Rat 71 = 8 := by
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  haveI : Fact (71 % 4 = 3) := ⟨by norm_num⟩
  have h := main_theorem_K3p_full 71 (by norm_num)
  rw [← h]
  have h2 : (((NumberField.classNumber (K3pGround.K3P 71) : ℚ)) : ℂ) =
      (((8 : ℚ)) : ℂ) := by
    push_cast
    exact K3pFinal.classNumber_K3P_seventy_one
  exact Rat.cast_injective h2

-- =====================================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- =====================================================================

#print axioms K3pFullClose.main_goal_proved
#print axioms K3pFullClose.main_theorem_K3p_full
#print axioms K3pFullClose.h3Rat_seven
#print axioms K3pFullClose.h3Rat_seventy_one

end K3pFullClose
