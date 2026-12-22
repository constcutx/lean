import gauss_sums_probe

/-!
# gauss_sign_steps.lean — ШАГ B знака гауссовой суммы: |G|² = p для G = quadraticGaussSum

Продолжение `gauss_sums_probe.lean` (namespace GaussSums; чужой файл не тронут —
всё новое здесь). Мост уже доказан в probe:
`tau_eq_quadraticGaussSum p hp2 : tau p = quadraticGaussSum p` (τ(χ_p) = G(p) =
Σ_{a mod p} e^{2πi·a²/p}), а на τ доказаны `gauss_abs_sq` (|τ|² = p),
`gauss_sq` (τ² = χ_p(−1)·p) и `gauss_sq_of_mod_four` (τ² = −p при p % 4 = 3).

**Проверка rw-пути (п. 1 задачи): |G|² = p ВЫВОДИТСЯ ПЕРЕПИСЫВАНИЕМ** — прямой счёт
(замена (a,b) ↦ (u,v) = (a+b, a−b) в ZMod p) НЕ нужен: из моста `tau p = quadraticGaussSum p`
и `gauss_abs_sq : tau p * star (tau p) = (p : ℂ)` получаем подстановкой (rw заменяет
`quadraticGaussSum p` ↦ `tau p`, в том числе под `star` — по конгруэнтности)
`quadraticGaussSum p * star (quadraticGaussSum p) = (p : ℂ)`. Аналогично переписываются
`gauss_sq` ⟹ G² = χ(−1)p и `gauss_sq_of_mod_four` ⟹ G² = −p (p % 4 = 3).

Следствия для знака (шаг C):
* `quadratic_ne_zero`: G ≠ 0 (из |G|² = p ≠ 0);
* `quadratic_star_neg_of_mod_four`: при p % 4 = 3 conj(G) = −G (из G² = −p, |G|² = p
  и G ≠ 0) — G чисто мнимый, т.е. G = ±i·√p (выбор ветки «+» — шаг C);
* переформулировки sign-целей в терминах `quadraticGaussSum`: `signGoalG`,
  `signGoalG_oneModFour`, `signGoalG_threeModFour` + теоремы эквивалентности
  tau-версиям из probe (`signGoal*_iff_*`) — стало быть `signGoalG_threeModFour` —
  РОВНО та же цель, что `signGoal_threeModFour`.
-/

noncomputable section

open scoped Real Topology
open Complex Finset

namespace GaussSums

/-! ## Шаг B: |G|² = p, G² = χ(−1)·p, G ≠ 0 — переписыванием через мост τ = G -/

/-- **(Шаг B) |G|² = p для квадратичной гауссовой суммы**: G·conj(G) = p в ℂ.
Доказательство — подстановка моста `tau_eq_quadraticGaussSum` (τ = G) в
`gauss_abs_sq` (|τ|² = p); rw переписывает G ↦ τ, в т.ч. внутри `star`. -/
theorem quadratic_abs_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    quadraticGaussSum p * star (quadraticGaussSum p) = (p : ℂ) := by
  rw [← tau_eq_quadraticGaussSum p hp2]
  exact gauss_abs_sq p hp2

/-- **G ≠ 0** (следствие |G|² = p ≠ 0; p простое ⟹ (p : ℂ) ≠ 0). -/
theorem quadratic_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    quadraticGaussSum p ≠ 0 := by
  intro h
  have hsq := quadratic_abs_sq p hp2
  rw [h] at hsq
  simp at hsq
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  exact hp0 hsq.symm

/-- **(Шаг B, следствие) G² = χ_p(−1)·p** — переформулировка `gauss_sq` для G
(χ_p(−1) = (−1)^{(p−1)/2} — значение Лежандра). -/
theorem quadratic_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    quadraticGaussSum p ^ 2 = (AnalyticL.chi_p p (-1 : ZMod p)) * (p : ℂ) := by
  rw [← tau_eq_quadraticGaussSum p hp2]
  exact gauss_sq p hp2

/-- При p ≡ 3 (mod 4): **G² = −p** (переформулировка `gauss_sq_of_mod_four`;
нужно в E-B/W-C1). -/
theorem quadratic_sq_of_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    quadraticGaussSum p ^ 2 = -(p : ℂ) := by
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  rw [← tau_eq_quadraticGaussSum p hp2]
  exact gauss_sq_of_mod_four p hp

/-- При p ≡ 3 (mod 4) сумма G чисто мнимая: **conj(G) = −G**.
Доказательство: G² = −p и G·conj(G) = p ⟹ G·(G + conj G) = −p + p = 0; G ≠ 0
⟹ G + conj G = 0. Для знака: G = ±i·√p, остаётся выбрать ветку «+» (шаг C). -/
theorem quadratic_star_neg_of_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    star (quadraticGaussSum p) = -quadraticGaussSum p := by
  classical
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  set G := quadraticGaussSum p with hG
  have hsq : G ^ 2 = -(p : ℂ) := by
    rw [hG]
    exact quadratic_sq_of_mod_four p hp
  have habs : G * star G = (p : ℂ) := by
    rw [hG]
    exact quadratic_abs_sq p hp2
  have hne : G ≠ 0 := by
    rw [hG]
    exact quadratic_ne_zero p hp2
  have hprod : G * (G + star G) = 0 := by
    calc
      G * (G + star G) = G * G + G * star G := by rw [mul_add]
      _ = G ^ 2 + G * star G := by ring
      _ = -(p : ℂ) + (p : ℂ) := by rw [hsq, habs]
      _ = 0 := by ring
  have hlin : G + star G = 0 := (mul_eq_zero.mp hprod).resolve_left hne
  have hlin' : star G + G = 0 := by simpa [add_comm] using hlin
  rw [hG]
  exact eq_neg_of_add_eq_zero_left hlin'

/-! ## Знак G: переформулировки signGoal в терминах quadraticGaussSum
(эквивалентны tau-версиям из probe через мост; доказательство самих равенств
G = √p·ε_p — отдельный шаг C). -/

/-- Знак G (теорема Гаусса 1801) в единой формуле: G = i^{((p−1)/2)²}·√p
(ε_p = i^{((p−1)/2)²} равно 1 при p ≡ 1 (mod 4) и i при p ≡ 3 (mod 4);
√p в ℂ — это `(Real.sqrt (p : ℝ) : ℂ)`). -/
def signGoalG (p : ℕ) [Fact p.Prime] : Prop :=
  quadraticGaussSum p = Complex.I ^ (((p - 1) / 2) ^ 2) * (Real.sqrt (p : ℝ) : ℂ)

/-- Знак G при p ≡ 1 (mod 4): G = +√p. -/
def signGoalG_oneModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 1) : Prop :=
  quadraticGaussSum p = (Real.sqrt (p : ℝ) : ℂ)

/-- Знак G при p ≡ 3 (mod 4) — именно эта ветка нужна glueGoal (K = ℚ(√−p)):
**G = i·√p**. Вместе с `quadratic_sq_of_mod_four` и
`quadratic_star_neg_of_mod_four` это выделяет G среди двух корней z² = −p
(второй — −i·√p). -/
def signGoalG_threeModFour (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 3) : Prop :=
  quadraticGaussSum p = Complex.I * (Real.sqrt (p : ℝ) : ℂ)

/-- `signGoalG` (знак для G) эквивалентен `signGoal` (знак для τ) — через мост. -/
theorem signGoalG_iff_signGoal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    signGoalG p ↔ signGoal p := by
  apply Iff.of_eq
  unfold signGoalG signGoal
  rw [tau_eq_quadraticGaussSum p hp2]

/-- `signGoalG_oneModFour` (G = +√p при p % 4 = 1) эквивалентен `signGoal_oneModFour`. -/
theorem signGoalG_oneModFour_iff_signGoal_oneModFour (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) : signGoalG_oneModFour p hp ↔ signGoal_oneModFour p hp := by
  apply Iff.of_eq
  unfold signGoalG_oneModFour signGoal_oneModFour
  rw [tau_eq_quadraticGaussSum p (by
    intro hp2
    subst p
    norm_num at hp)]

/-- `signGoalG_threeModFour` (G = i·√p при p % 4 = 3) эквивалентен
`signGoal_threeModFour` — одна и та же цель, в записи через G. -/
theorem signGoalG_threeModFour_iff_signGoal_threeModFour (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 3) : signGoalG_threeModFour p hp ↔ signGoal_threeModFour p hp := by
  apply Iff.of_eq
  unfold signGoalG_threeModFour signGoal_threeModFour
  rw [tau_eq_quadraticGaussSum p (by
    intro hp2
    subst p
    norm_num at hp)]

end GaussSums
