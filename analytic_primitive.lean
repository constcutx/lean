import analytic_L

/-!
# analytic_primitive.lean — E-B (W-B3 + W-B4): примитивность χ_p = (·/p)

Задача из ath/docs/ROADMAP_MULTIMACHINE.md (блок E, E-B) и
ath/docs/SWARM_HANDOFF_v2_20260908.md (§5б, строки W-B3/W-B4): для L-функций Дирихле
(применения в E-C/E-D) к характеру `AnalyticL.chi_p p : DirichletCharacter ℂ p`
(p — простое, χ_p = (·/p) — квадратичный характер) нужно **функциональное уравнение**
`DirichletCharacter.IsPrimitive.completedLFunction_one_sub`, а оно требует
**примитивности** χ_p.

## Определение IsPrimitive в mathlib (Mathlib/NumberTheory/DirichletCharacter/Basic.lean)

    def FactorsThrough (d : ℕ) : Prop :=
      ∃ (h : d ∣ n) (χ₀ : DirichletCharacter R d), χ = changeLevel h χ₀     -- стр. 115
    def conductorSet : Set ℕ := {d : ℕ | FactorsThrough χ d}                -- стр. 234
    noncomputable def conductor : ℕ := sInf (conductorSet χ)                 -- стр. 246
    def IsPrimitive : Prop := conductor χ = n                                -- стр. 292
    lemma isPrimitive_def : IsPrimitive χ ↔ conductor χ = n := Iff.rfl       -- стр. 294

т.е. **примитивность = «уровень n равен conductor'у»**, где conductor — наименьший
модуль d, через который χ индуцирован (`FactorsThrough`, поднятие вдоль `changeLevel`).
Ключевые готовые леммы: `conductor_dvd_level : conductor χ ∣ n` (стр. 251),
`eq_one_iff_conductor_eq_one : χ = 1 ↔ conductor χ = 1` (стр. 268),
`factorsThrough_one_iff : FactorsThrough χ 1 ↔ χ = 1` (стр. 224).

## Математика и маршрут доказательства (p — простое, p ≠ 2)

χ_p — квадратичный характер простого модуля p. p простое ⟹ делители p это 1 и p;
conductor χ_p ∣ p (всегда), и conductor χ_p ≠ 1: иначе (conductor = 1)
χ_p = 1 (`eq_one_iff_conductor_eq_one`), но χ_p **нетривиален**: ringChar (ZMod p) = p ≠ 2,
поэтому квадратичный характер конечного поля `(ZMod p)` принимает значение −1
(`quadraticChar_exists_neg_one'`), откуда `χ_p ≠ 1`. Следовательно conductor χ_p = p,
т.е. `IsPrimitive (chi_p p)` — в точности цель W-B3.

Замечание о p = 2: (ZMod 2)ˣ = {1}, квадратичный характер mod 2 тривиален,
conductor (chi_p 2) = 1 ≠ 2, так что `IsPrimitive (chi_p 2)` ложно; поэтому во всех
леммах гипотеза `hp : p ≠ 2` (в приложениях E-C/E-D p ≡ 3 (mod 4), и hp получается
автоматически; см. `chi_p_primitive_of_three_mod_four`).

## Что доказано в этом файле (rc = 0, 0 sorry / axiom / admit / unsafe)

* `chi_p_ne_one` : χ_p ≠ 1 для p ≠ 2 (нетривиальность — сердце аргумента);
* `chi_p_conductor` : conductor (chi_p p) = p;
* `chi_p_primitive` : **`DirichletCharacter.IsPrimitive (chi_p p)`** (цель W-B3);
* `chi_p_primitive_of_three_mod_four` : вариант для p ≡ 3 (mod 4) без hp;
* `chi_p_not_factorsThrough_one` / `chi_p_not_factorsThrough_of_lt` : рабочие
  эквиваленты «χ_p не индуцирован характером меньшего модуля» (d ∣ p, d < p);
* `fe_one_sub_p_inv` : W-B4 — ФУ для χ_p в форме mathlib
  (`completedLFunction χ_p (1−s) = p^(s−1/2) · rootNumber χ_p · completedLFunction (χ_p)⁻¹ s`);
* `fe_one_sub_p` : та же ФУ после подстановки `chi_p_inv` ((χ_p)⁻¹ = χ_p) — форма
  `feGoal` из analytic_L.lean;
* примеры: гипотеза `IsPrimitive` внутри `AnalyticL.feGoal` закрывается
  `chi_p_primitive` (E-B(в) по существу доказан; остаток E-B — разложение
  `rootNumber` через сумму Гаусса, W-B6).

Что осталось (вне рамок этого файла): E-B-шаг W-B6 (явные Γ/π/√p/gaussSum-константы
ФУ), E-C (residue ζ_K и L(1, χ_p) = π·h(K)/√p), E-D (h₋ = classNumber) — см.
analytic_L.lean, цели `zetaFactorGoal`/`residueGoal`/`specialValueGoal`/`glueGoal`.
-/

noncomputable section

open AnalyticL

namespace AnalyticPrimitive

-- =====================================================================
-- §1. Нетривиальность χ_p (p ≠ 2)
-- =====================================================================

/-- ringChar (ZMod p) = p ≠ 2 для нечётного простого p. -/
lemma ringChar_zmod_prime_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n p]
  exact hp

/-- χ_p = (·/p) **нетривиален** при p ≠ 2: (ZMod p)ˣ — группа чётного порядка,
квадратичный характер конечного поля характеристики ≠ 2 принимает значение −1
(`quadraticChar_exists_neg_one'`), а значения χ_p = подъём quadraticChar в ℂ. -/
theorem chi_p_ne_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : chi_p p ≠ 1 := by
  -- 1) есть единица a : (ZMod p)ˣ с quadraticChar (ZMod p) a = -1
  rcases quadraticChar_exists_neg_one' (F := ZMod p) (ringChar_zmod_prime_ne_two p hp) with
    ⟨a, ha⟩
  -- 2) на этой единице χ_p принимает значение -1 ≠ 1, значит χ_p ≠ 1
  --    (MulChar.ne_one_iff: χ ≠ 1 ↔ ∃ a : Rˣ, χ a ≠ 1)
  refine (MulChar.ne_one_iff (χ := chi_p p)).mpr ⟨a, ?_⟩
  have hχa : chi_p p a = (-1 : ℂ) := by
    simp [chi_p, ha]
  rw [hχa]
  norm_num

-- =====================================================================
-- §2. conductor (chi_p p) = p  и  IsPrimitive (цель W-B3)
-- =====================================================================

/-- conductor (chi_p p) = p для нечётного простого p: conductor ∣ p (всегда) и
conductor ≠ 1 (иначе χ_p = 1 по `eq_one_iff_conductor_eq_one`, противоречие с
`chi_p_ne_one`); у простого p нет других делителей (`Nat.Prime.eq_one_or_self_of_dvd`). -/
theorem chi_p_conductor (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (chi_p p).conductor = p := by
  -- conductor ∣ уровень = p
  have hdiv : (chi_p p).conductor ∣ p :=
    DirichletCharacter.conductor_dvd_level (chi_p p)
  -- conductor ≠ 1
  have hne1 : (chi_p p).conductor ≠ 1 := by
    intro hc1
    exact (chi_p_ne_one p hp)
      ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := chi_p p)).mpr hc1)
  -- p простое ⟹ conductor = 1 ∨ conductor = p; первое исключено
  exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd ((chi_p p).conductor) hdiv).resolve_left hne1

/-- **ЦЕЛЬ W-B3**: χ_p примитивен для нечётного простого p: в mathlib
`IsPrimitive χ := conductor χ = n` (уровень равен conductor'у). -/
theorem chi_p_primitive (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    DirichletCharacter.IsPrimitive (chi_p p) := by
  rw [DirichletCharacter.isPrimitive_def]
  exact chi_p_conductor p hp

/-- Вариант для контекста E-C/E-D: p ≡ 3 (mod 4) (тогда автоматически p ≠ 2). -/
theorem chi_p_primitive_of_three_mod_four (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    DirichletCharacter.IsPrimitive (chi_p p) := by
  apply chi_p_primitive
  intro hp2
  subst p
  norm_num at hp4

-- =====================================================================
-- §3. Рабочие эквиваленты: χ_p не индуцирован характером меньшего модуля
-- =====================================================================

/-- «Не индуцирован модулем 1»: `FactorsThrough (chi_p p) 1` равносильно χ_p = 1
(`factorsThrough_one_iff`), а χ_p нетривиален. -/
theorem chi_p_not_factorsThrough_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ¬ DirichletCharacter.FactorsThrough (chi_p p) 1 := by
  intro h
  exact (chi_p_ne_one p hp)
    ((DirichletCharacter.factorsThrough_one_iff (χ := chi_p p)).mp h)

/-- χ_p не индуцирован характером НИКАКОГО меньшего модуля: у простого p собственные
делители — только 1, а mod 1 всякий характер тривиален (`factorsThrough_one_iff`). -/
theorem chi_p_not_factorsThrough_of_lt (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {d : ℕ}
    (hd : d ∣ p) (hd_lt : d < p) : ¬ DirichletCharacter.FactorsThrough (chi_p p) d := by
  have hd1 : d = 1 :=
    ((Fact.out : p.Prime).eq_one_or_self_of_dvd d hd).resolve_right (by omega)
  subst d
  exact chi_p_not_factorsThrough_one p hp

-- =====================================================================
-- §4. W-B4: функциональное уравнение для примитивного χ_p
-- =====================================================================

/-- **W-B4**: ФУ для χ_p в форме mathlib (с χ⁻¹):
`completedLFunction χ_p (1−s) = p^(s−1/2) · rootNumber χ_p · completedLFunction (χ_p)⁻¹ s`.
Это прямое применение `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`
к `chi_p_primitive`. -/
theorem fe_one_sub_p_inv (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (s : ℂ) :
    DirichletCharacter.completedLFunction (chi_p p) (1 - s) =
      (p : ℂ) ^ (s - (1 / 2 : ℂ)) * DirichletCharacter.rootNumber (chi_p p) *
        DirichletCharacter.completedLFunction (chi_p p)⁻¹ s := by
  exact DirichletCharacter.IsPrimitive.completedLFunction_one_sub
    (χ := chi_p p) (chi_p_primitive p hp) s

/-- **W-B4'**: та же ФУ после подстановки (χ_p)⁻¹ = χ_p (`AnalyticL.chi_p_inv`;
квадратичный характер самосопряжён) — ровно форма `AnalyticL.feGoal`. -/
theorem fe_one_sub_p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (s : ℂ) :
    DirichletCharacter.completedLFunction (chi_p p) (1 - s) =
      (p : ℂ) ^ (s - (1 / 2 : ℂ)) * DirichletCharacter.rootNumber (chi_p p) *
        DirichletCharacter.completedLFunction (chi_p p) s := by
  rw [DirichletCharacter.IsPrimitive.completedLFunction_one_sub
    (χ := chi_p p) (chi_p_primitive p hp) s]
  rw [chi_p_inv p]

/-- E-B(в) по существу: гипотеза `IsPrimitive` в def-цели `AnalyticL.feGoal`
закрывается `chi_p_primitive`; остальное содержимое feGoal — ровно `fe_one_sub_p_inv`. -/
example (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : AnalyticL.feGoal p := by
  intro _hprim s
  exact fe_one_sub_p_inv p hp s

end AnalyticPrimitive
