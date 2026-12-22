import octal_quarter2
import octal_adv2
import octal_ultimate

/-!
# octal_gamma_bridge.lean — GAMMA-INT (LEANIFY §89): доказанные γ-леммы в δ-сборке

**Вход.** `octal_quarter.lean` (P1: `γ_{p/2} = (2−χ(2))·h(−p)`),
`octal_quarter2.lean` (P2: `γ_{8,2} = 0 / h(−p)`), `octal_adv2.lean`
(δ-тождества отражения/удвоения), `giri_octal.lean`/`octal_ultimate.lean`
(def-цели Th.1–Th.3 Girstmair arXiv:2510.07873v4 с абстрактными h₁, h₂).

**Замечание о «гипотезах γ₅/γ₄».** В `giri_octal`/`octal_ultimate` буквальных
γ-гипотез нет: γ-входы входят ровно как НУЛЕВЫЕ МОМЕНТЫ δ-профилей
(Σ_{k<m} δ_{b,k} = γ_{b,m}), а открытыми гипотезами являются def-цели
`th1_delta_goal_*` / `th2_delta_goal_*` / `th3_delta_goal` (интервальные суммы
Лежандра, барьер Берндта). Этот файл сшивает доказанные P1/P2 с этими целями.

**Выход** (всё безусловно; 0 sorry/axiom/admit):

1. §0: телескоп `Σ_{k<m} δ_{b,k} = γ_{b,m}` — мост δ-профиль ↔ γ-вход;
2. §1: γ-суммы δ-профилей с подстановкой P1/P2:
   `Σ_{k<5} δ_{10,k} = γ_{10,5} = (2−χ(2))·h₁`, `Σ_{k<4} δ_{8,k} = γ_{8,4} = (2−χ(2))·h₁`,
   `δ_{8,0}+δ_{8,1} = γ_{8,2} = 0 (3 mod 8) / h₁ (7 mod 8)` (ветви явно);
3. §2: редукция def-целей к минимальному Берндт-остатку:
   * Th.3 (b=8, 7 mod 8): `th3_delta_goal ↔ δ₁ = h₂/4` — ОДИН скаляр;
   * Th.1 (b=10, 3 mod 8): `↔ (δ₀ = 0 ∧ δ₁ = 3h₁/2 − h₂/4)`;
   * Th.2 (b=10, 3 mod 8): `↔ (δ₀ = h₁ ∧ δ₁ = −h₂/4)`;
   * Th.1 (b=10, 7 mod 8): `↔ (δ₁ = h₂/4 ∧ δ₃ = −h₂/4)`;
   * Th.2 (b=10, 7 mod 8): `↔ (δ₀ = h₁ − h₂/2 ∧ δ₃ = h₁/2 − h₂/4)`;
4. §3: следствия Th.3, ранее условные на δ-профиль:
   * `th3_consequence_second`: `n₀+n₁−n₆−n₇ = h(−p)` — БЕЗУСЛОВНО;
   * `th3_consequences_iff_delta_one`: вся пара следствий Th.3 ⟺ единственный скаляр;
   * `th3_consequences_classNumber_of_delta_one`: условная `OctalUltimate`-теорема
     Th.3 вызывается из одного скаляра δ₁ = h₂/4 (вместо полного профиля);
5. §4: витрины (`decide`), §5: kernel-сертификат.

Сборка (cwd = ath/lean):
  python3 m2_compile.py octal_gamma_bridge.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

namespace OctalGammaBridge

open GiriFreq

-- ============================================================
-- §0. ТЕЛЕСКОП: Σ_{k<m} δ_{b,k} = γ_{b,m}
-- ============================================================

/-- **Мост δ ↔ γ** (безусловно): `Σ_{k<m} δ_{b,k} = γ_{b,m}` (m ≤ b, p ∤ b).
Это ровно тот «нулевой момент», который несут P1/P2. -/
lemma sum_delta_eq_gamma (p b m : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (hm : m ≤ b) :
    ∑ k ∈ Finset.range m, delta p b k = gamma p b m := by
  have hstep : ∀ k ∈ Finset.range m, delta p b k = gamma p b (k + 1) - gamma p b k := by
    intro k hk
    exact delta_eq_gamma_diff p b k hb hpb (by have := Finset.mem_range.mp hk; omega)
  calc ∑ k ∈ Finset.range m, delta p b k
      = ∑ k ∈ Finset.range m, (gamma p b (k + 1) - gamma p b k) :=
        Finset.sum_congr rfl hstep
    _ = gamma p b m - gamma p b 0 := Finset.sum_range_sub (fun k => gamma p b k) m
    _ = gamma p b m := by rw [gamma_zero p b]; ring

-- Технические формы сумм по range 2 / 4 / 5.

private lemma sum_range_two (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range 2, f k = f 0 + f 1 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_four (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range 4, f k = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_five (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_range_succ]

-- ============================================================
-- §1. P1/P2 КАК ЗНАЧЕНИЯ γ (ре-экспорт в форме ℚ) И ГАММА-СУММЫ δ
-- ============================================================

/-- `γ_{10,5} = (2−χ(2))·h(−p)` (P1 + переиндексация 5p/10 = p/2). -/
theorem gamma_ten_five_eq_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 10 5 : ℚ) = (2 - (chi p 2 : ℚ)) * OctalClose.h1 p := by
  rw [OctalQuarter.gamma_ten_five_eq]
  exact OctalQuarter.gamma_half_h1 p hp7

/-- `γ_{8,4} = (2−χ(2))·h(−p)` (P1 + переиндексация 4p/8 = p/2). -/
theorem gamma_eight_four_eq_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 8 4 : ℚ) = (2 - (chi p 2 : ℚ)) * OctalClose.h1 p := by
  rw [OctalQuarter.gamma_eight_four_eq]
  exact OctalQuarter.gamma_half_h1 p hp7

/-- `γ_{8,2} = if p % 8 = 3 then 0 else h(−p)` (P2, ре-экспорт). -/
theorem gamma_eight_two_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (gamma p 8 2 : ℚ) = if p % 8 = 3 then 0 else OctalClose.h1 p :=
  OctalQuarter2.gamma_eight_two_classNumber p hp7

/-- **γ₅-сумма**: `Σ_{k<5} δ_{10,k} = γ_{10,5} = (2−χ(2))·h₁` — БЕЗУСЛОВНО. -/
theorem sum_delta10_five (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (∑ k ∈ Finset.range 5, (delta p 10 k : ℚ)) =
      (2 - (chi p 2 : ℚ)) * OctalClose.h1 p := by
  have hZ := sum_delta_eq_gamma p 10 5 (by norm_num) (OctalAdv2.not_dvd_ten p) (by norm_num)
  have hC := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hC
  rw [hC]
  exact gamma_ten_five_eq_h1 p hp7

/-- **γ₄-сумма**: `Σ_{k<4} δ_{8,k} = γ_{8,4} = (2−χ(2))·h₁` — БЕЗУСЛОВНО. -/
theorem sum_delta8_four (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (∑ k ∈ Finset.range 4, (delta p 8 k : ℚ)) =
      (2 - (chi p 2 : ℚ)) * OctalClose.h1 p := by
  have hZ := sum_delta_eq_gamma p 8 4 (by norm_num) (OctalAdv2.not_dvd_eight p) (by norm_num)
  have hC := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hC
  rw [hC]
  exact gamma_eight_four_eq_h1 p hp7

-- ------ ветви p mod 8 (χ(2) = ∓1) ------

/-- 3 mod 8: `Σ_{k<5} δ_{10,k} = 3·h₁`. -/
theorem sum_delta10_five_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (∑ k ∈ Finset.range 5, (delta p 10 k : ℚ)) = 3 * OctalClose.h1 p := by
  rw [sum_delta10_five p hp7]
  have hchi : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  rw [hchi]
  ring

/-- 7 mod 8: `Σ_{k<5} δ_{10,k} = h₁`. -/
theorem sum_delta10_five_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (∑ k ∈ Finset.range 5, (delta p 10 k : ℚ)) = OctalClose.h1 p := by
  rw [sum_delta10_five p hp7]
  have hchi : (chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  rw [hchi]
  ring

/-- 3 mod 8: `Σ_{k<4} δ_{8,k} = 3·h₁`. -/
theorem sum_delta8_four_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (∑ k ∈ Finset.range 4, (delta p 8 k : ℚ)) = 3 * OctalClose.h1 p := by
  rw [sum_delta8_four p hp7]
  have hchi : (chi p 2 : ℚ) = -1 := by
    rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  rw [hchi]
  ring

/-- 7 mod 8: `Σ_{k<4} δ_{8,k} = h₁`. -/
theorem sum_delta8_four_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (∑ k ∈ Finset.range 4, (delta p 8 k : ℚ)) = OctalClose.h1 p := by
  rw [sum_delta8_four p hp7]
  have hchi : (chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  rw [hchi]
  ring

-- ------ γ₂-сумма (P2) ------

/-- **γ₂-сумма (3 mod 8)**: `δ_{8,0} + δ_{8,1} = γ_{8,2} = 0` — БЕЗУСЛОВНО,
чистая комбинаторика (без чисел классов). -/
theorem sum_delta8_two_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = 0 := by
  have hpair : (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = (gamma p 8 2 : ℚ) := by
    have hZ := sum_delta_eq_gamma p 8 2 (by norm_num) (OctalAdv2.not_dvd_eight p) (by norm_num)
    have hC := congrArg (fun z : ℤ => (z : ℚ)) hZ
    push_cast at hC
    rw [sum_range_two] at hC
    exact hC
  rw [hpair, OctalQuarter2.gamma_eight_two_3mod8 p hp8]
  norm_num

/-- **γ₂-сумма (7 mod 8)**: `δ_{8,0} + δ_{8,1} = γ_{8,2} = h(−p)` — БЕЗУСЛОВНО
(P2 + P1). -/
theorem sum_delta8_two_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = OctalClose.h1 p := by
  have hpair : (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = (gamma p 8 2 : ℚ) := by
    have hZ := sum_delta_eq_gamma p 8 2 (by norm_num) (OctalAdv2.not_dvd_eight p) (by norm_num)
    have hC := congrArg (fun z : ℤ => (z : ℚ)) hZ
    push_cast at hC
    rw [sum_range_two] at hC
    exact hC
  rw [hpair, OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7]

-- ============================================================
-- §2. РЕДУКЦИЯ DEF-ЦЕЛЕЙ ДО МИНИМУМА СКАЛЯРОВ
-- ============================================================

/-- **Th.3 (b=8, 7 mod 8): профиль дефекта УЖЕ НЕ гипотеза, а ОДИН скаляр.**
`th3_delta_goal p h₁ h₂ ↔ δ₁ = h₂/4`: остальные три уравнения профиля
(δ₀ = h₁ − h₂/4, δ₂ = h₂/4, δ₃ = −h₂/4) выводятся из доказанных
`δ₂ = δ₁`, `δ₃ = −δ₁` (octal_adv2) и P2 (`δ₀ + δ₁ = h₁`). -/
theorem th3_delta_goal_iff (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp8 : p % 8 = 7)
    (hp7 : 7 ≤ p) (hord : orderOf (8 : ZMod p) = (p - 1) / 2) (h2 : ℚ) :
    GiriOctal.th3_delta_goal p (OctalClose.h1 p) h2 ↔ (delta p 8 1 : ℚ) = h2 / 4 := by
  constructor
  · intro hgoal
    obtain ⟨_, g1, _, _⟩ := hgoal hp8 hord
    exact g1
  · intro hd1
    unfold GiriOctal.th3_delta_goal
    intro h8' hord'
    have hrel21 : (delta p 8 2 : ℚ) = (delta p 8 1 : ℚ) := by
      have h := OctalAdv2.delta8_two_eq_one p h8'
      exact_mod_cast h
    have hrel31 : (delta p 8 3 : ℚ) = -(delta p 8 1 : ℚ) := by
      have h := OctalAdv2.delta8_three_eq_neg_one p
      exact_mod_cast h
    have hs2 : (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = OctalClose.h1 p :=
      sum_delta8_two_7mod8 p h8' hp7
    refine ⟨?_, hd1, ?_, ?_⟩
    · linarith
    · rw [hrel21, hd1]
    · rw [hrel31, hd1]

/-- **Th.1 (b=10, 3 mod 8) ↦ 2 скаляра** `(δ₀, δ₁)`: полный профиль
`↔ (δ₀ = 0 ∧ δ₁ = 3h₁/2 − h₂/4)`; δ₂, δ₃, δ₄ — формальные следствия
`δ₂ = −δ₁`, `δ₄ = 2δ₀ + δ₁` (octal_adv2) и γ₅-суммы `Σδ = 3h₁`. -/
theorem th1_delta_goal_3mod8_iff (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) (h2 : ℚ) :
    GiriOctal.th1_delta_goal_3mod8 p (OctalClose.h1 p) h2 ↔
      ((delta p 10 0 : ℚ) = 0 ∧
        (delta p 10 1 : ℚ) = 3 * OctalClose.h1 p / 2 - h2 / 4) := by
  constructor
  · intro hgoal
    obtain ⟨g0, g1, _, _, _⟩ := hgoal hp8 hord
    exact ⟨g0, g1⟩
  · rintro ⟨g0, g1⟩
    unfold GiriOctal.th1_delta_goal_3mod8
    intro h8' hord'
    have hrel21 : (delta p 10 2 : ℚ) = -(delta p 10 1 : ℚ) := by
      have h := OctalAdv2.delta10_two_eq_neg_one p h8'
      exact_mod_cast h
    have hrel40 : (delta p 10 4 : ℚ) = 2 * (delta p 10 0 : ℚ) + (delta p 10 1 : ℚ) := by
      have h := OctalAdv2.delta10_four_eq p h8'
      exact_mod_cast h
    have hsum : ∑ k ∈ Finset.range 5, (delta p 10 k : ℚ) = 3 * OctalClose.h1 p :=
      sum_delta10_five_3mod8 p hp8 hp7
    rw [sum_range_five] at hsum
    have g2 : (delta p 10 2 : ℚ) = -(3 * OctalClose.h1 p / 2 - h2 / 4) := by
      rw [hrel21, g1]
    have g4 : (delta p 10 4 : ℚ) = 3 * OctalClose.h1 p / 2 - h2 / 4 := by
      rw [hrel40, g0, g1]
      ring
    have g3 : (delta p 10 3 : ℚ) = 3 * OctalClose.h1 p / 2 + h2 / 4 := by
      linarith
    exact ⟨g0, g1, g2, g3, g4⟩

/-- **Th.2 (b=10, 3 mod 8) ↦ 2 скаляра**: полный профиль
`↔ (δ₀ = h₁ ∧ δ₁ = −h₂/4)`. -/
theorem th2_delta_goal_3mod8_iff (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = p - 1) (h2 : ℚ) :
    GiriOctal.th2_delta_goal_3mod8 p (OctalClose.h1 p) h2 ↔
      ((delta p 10 0 : ℚ) = OctalClose.h1 p ∧
        (delta p 10 1 : ℚ) = -(h2 / 4)) := by
  constructor
  · intro hgoal
    obtain ⟨g0, g1, _, _, _⟩ := hgoal hp8 hord
    exact ⟨g0, g1⟩
  · rintro ⟨g0, g1⟩
    unfold GiriOctal.th2_delta_goal_3mod8
    intro h8' hord'
    have hrel21 : (delta p 10 2 : ℚ) = -(delta p 10 1 : ℚ) := by
      have h := OctalAdv2.delta10_two_eq_neg_one p h8'
      exact_mod_cast h
    have hrel40 : (delta p 10 4 : ℚ) = 2 * (delta p 10 0 : ℚ) + (delta p 10 1 : ℚ) := by
      have h := OctalAdv2.delta10_four_eq p h8'
      exact_mod_cast h
    have hsum : ∑ k ∈ Finset.range 5, (delta p 10 k : ℚ) = 3 * OctalClose.h1 p :=
      sum_delta10_five_3mod8 p hp8 hp7
    rw [sum_range_five] at hsum
    have g2 : (delta p 10 2 : ℚ) = h2 / 4 := by
      rw [hrel21, g1]
      ring
    have g4 : (delta p 10 4 : ℚ) = 2 * OctalClose.h1 p - h2 / 4 := by
      rw [hrel40, g0, g1]
      ring
    have g3 : (delta p 10 3 : ℚ) = h2 / 4 := by
      linarith
    exact ⟨g0, g1, g2, g3, g4⟩

/-- **Th.1 (b=10, 7 mod 8) ↦ 2 скаляра** `(δ₁, δ₃)`: полный профиль
`↔ (δ₁ = h₂/4 ∧ δ₃ = −h₂/4)`; δ₀, δ₂, δ₄ — из `δ₁+δ₄ = 0`, `δ₁−δ₂ = 2δ₃`
и γ₅-суммы `Σδ = h₁`. -/
theorem th1_delta_goal_7mod8_iff (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) (h2 : ℚ) :
    GiriOctal.th1_delta_goal_7mod8 p (OctalClose.h1 p) h2 ↔
      ((delta p 10 1 : ℚ) = h2 / 4 ∧ (delta p 10 3 : ℚ) = -(h2 / 4)) := by
  constructor
  · intro hgoal
    obtain ⟨_, g1, _, g3, _⟩ := hgoal hp8 hord
    exact ⟨g1, g3⟩
  · rintro ⟨g1, g3⟩
    unfold GiriOctal.th1_delta_goal_7mod8
    intro h8' hord'
    have hrel14 : (delta p 10 1 : ℚ) + (delta p 10 4 : ℚ) = 0 := by
      have h := OctalAdv2.delta10_one_add_four p h8'
      exact_mod_cast h
    have hrel12 : (delta p 10 1 : ℚ) - (delta p 10 2 : ℚ) =
        2 * (delta p 10 3 : ℚ) := by
      have h := OctalAdv2.delta10_one_sub_two p h8'
      exact_mod_cast h
    have hsum : ∑ k ∈ Finset.range 5, (delta p 10 k : ℚ) = OctalClose.h1 p :=
      sum_delta10_five_7mod8 p hp8 hp7
    rw [sum_range_five] at hsum
    have g4 : (delta p 10 4 : ℚ) = -(h2 / 4) := by
      linarith
    have g2 : (delta p 10 2 : ℚ) = 3 * h2 / 4 := by
      linarith
    have g0 : (delta p 10 0 : ℚ) = OctalClose.h1 p - h2 / 2 := by
      linarith
    exact ⟨g0, g1, g2, g3, g4⟩

/-- **Th.2 (b=10, 7 mod 8) ↦ 2 скаляра** `(δ₀, δ₃)`: полный профиль
`↔ (δ₀ = h₁ − h₂/2 ∧ δ₃ = h₁/2 − h₂/4)`. -/
theorem th2_delta_goal_7mod8_iff (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = p - 1) (h2 : ℚ) :
    GiriOctal.th2_delta_goal_7mod8 p (OctalClose.h1 p) h2 ↔
      ((delta p 10 0 : ℚ) = OctalClose.h1 p - h2 / 2 ∧
        (delta p 10 3 : ℚ) = OctalClose.h1 p / 2 - h2 / 4) := by
  constructor
  · intro hgoal
    obtain ⟨g0, _, _, g3, _⟩ := hgoal hp8 hord
    exact ⟨g0, g3⟩
  · rintro ⟨g0, g3⟩
    unfold GiriOctal.th2_delta_goal_7mod8
    intro h8' hord'
    have hrel14 : (delta p 10 1 : ℚ) + (delta p 10 4 : ℚ) = 0 := by
      have h := OctalAdv2.delta10_one_add_four p h8'
      exact_mod_cast h
    have hrel12 : (delta p 10 1 : ℚ) - (delta p 10 2 : ℚ) =
        2 * (delta p 10 3 : ℚ) := by
      have h := OctalAdv2.delta10_one_sub_two p h8'
      exact_mod_cast h
    have hsum : ∑ k ∈ Finset.range 5, (delta p 10 k : ℚ) = OctalClose.h1 p :=
      sum_delta10_five_7mod8 p hp8 hp7
    rw [sum_range_five] at hsum
    have g2 : (delta p 10 2 : ℚ) = -(OctalClose.h1 p / 2) + 3 * h2 / 4 := by
      linarith
    have g1 : (delta p 10 1 : ℚ) = OctalClose.h1 p / 2 + h2 / 4 := by
      linarith
    have g4 : (delta p 10 4 : ℚ) = -(OctalClose.h1 p / 2 + h2 / 4) := by
      linarith
    exact ⟨g0, g1, g2, g3, g4⟩

-- ============================================================
-- §3. БЕЗУСЛОВНЫЕ СЛЕДСТВИЯ Th.3 (ранее условные на δ-профиль)
-- ============================================================

/-- **🎯 Вторая половина следствий Th.3 — БЕЗУСЛОВНО** (без δ-профиля!):
`n₀ + n₁ − n₆ − n₇ = h(−p)` для `p ≡ 7 (mod 8)`, `p ≥ 7`.
В статье — следствие Th.3; здесь вывод: `n₆ = n₁ − δ₁`, `n₇ = n₀ − δ₀`
(структурная `ncount_eight_compl_three`), т.е. сумма `= δ₀ + δ₁ = γ_{8,2} = h₁`
(P2+P1). -/
theorem th3_consequence_second (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
      - (ncount p 8 7 : ℚ)) = OctalClose.h1 p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp8
    norm_num at hp8
  have h6 := GiriOctal.ncount_eight_compl_three p hp2 (Fact.out : p % 4 = 3)
    (k := 1) (by norm_num)
  have h7 := GiriOctal.ncount_eight_compl_three p hp2 (Fact.out : p % 4 = 3)
    (k := 0) (by norm_num)
  have h6q : (ncount p 8 6 : ℚ) = (ncount p 8 1 : ℚ) - (delta p 8 1 : ℚ) := by
    exact_mod_cast h6
  have h7q : (ncount p 8 7 : ℚ) = (ncount p 8 0 : ℚ) - (delta p 8 0 : ℚ) := by
    exact_mod_cast h7
  have hs2 : (delta p 8 0 : ℚ) + (delta p 8 1 : ℚ) = OctalClose.h1 p :=
    sum_delta8_two_7mod8 p hp8 hp7
  linarith

/-- **🎯 ВСЯ пара следствий Th.3 ⟺ ОДИН скаляр**: `4(n₁−n₆) = h₂ ∧ (n₀+n₁−n₆−n₇) = h₁`
равносильно `δ₁ = h₂/4`. Вторая половина доказана безусловно
(`th3_consequence_second`), первая — ровно один интервальный скаляр Берндта. -/
theorem th3_consequences_iff_delta_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) (h2 : ℚ) :
    (4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = h2 ∧
      ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
        - (ncount p 8 7 : ℚ)) = OctalClose.h1 p)
      ↔ (delta p 8 1 : ℚ) = h2 / 4 := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp8
    norm_num at hp8
  have h6 := GiriOctal.ncount_eight_compl_three p hp2 (Fact.out : p % 4 = 3)
    (k := 1) (by norm_num)
  have h6q : (ncount p 8 6 : ℚ) = (ncount p 8 1 : ℚ) - (delta p 8 1 : ℚ) := by
    exact_mod_cast h6
  constructor
  · intro hconj
    have hfirst := hconj.1
    rw [h6q] at hfirst
    linarith
  · intro hd1
    refine ⟨?_, th3_consequence_second p hp8 hp7⟩
    rw [h6q, hd1]
    ring

/-- **Замена гипотезы `th3_delta_goal` одним скаляром**: условная теорема
`OctalUltimate.th3_consequences_classNumber` (h₂ = h(−2p)) вызывается из
единственного уравнения `δ₁ = h₂/4` вместо всего δ-профиля. -/
theorem th3_consequences_classNumber_of_delta_one (p : ℕ) [Fact p.Prime]
    [Fact (p % 4 = 3)] (hp8 : p % 8 = 7)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2)
    (hd1 : (delta p 8 1 : ℚ) = OctalUltimate.h2K2 p / 4) :
    4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = OctalUltimate.h2K2 p ∧
      ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
        - (ncount p 8 7 : ℚ)) = OctalClose.h1 p := by
  have hp7 : 7 ≤ p := by
    by_cases h : p < 8
    · rw [Nat.mod_eq_of_lt h] at hp8
      omega
    · omega
  have hgoal : GiriOctal.th3_delta_goal p (OctalClose.h1 p) (OctalUltimate.h2K2 p) :=
    (th3_delta_goal_iff p hp8 hp7 hord (OctalUltimate.h2K2 p)).mpr hd1
  exact OctalUltimate.th3_consequences_classNumber p hp8 hord hgoal

/-- Безусловный дубликат `OctalUltimate.sum7_th3_classNumber` (без δ-профиля):
Σ_{k<4}(7−2k)δ_{8,k} = 7·h(−p) — уже доказано в `octal_ultimate` §9. -/
theorem sum7_eight_unconditional (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ)) =
      7 * OctalClose.h1 p :=
  OctalUltimate.sum7_eight_classNumber p hp7 hord

-- ============================================================
-- §4. ВИТРИНЫ (ядро Lean; значения — `decide`)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

/-- p = 7 (7 mod 8): γ₅-сумма = h(−7) = 1. -/
theorem sum_delta10_five_seven :
    (∑ k ∈ Finset.range 5, (delta 7 10 k : ℚ)) = OctalClose.h1 7 :=
  sum_delta10_five_7mod8 7 (by norm_num) (by norm_num)

/-- p = 67 (3 mod 8): γ₅-сумма = 3·h(−67) = 3 (δ = (0,−3,3,6,−3) — `decide`). -/
theorem sum_delta10_five_sixtyseven_value :
    (∑ k ∈ Finset.range 5, (delta 67 10 k : ℚ)) = 3 := by
  rw [sum_delta10_five_3mod8 67 (by norm_num) (by norm_num),
    OctalUltimate.h1_sixtyseven]
  norm_num

/-- p = 23 (7 mod 8): Σ_{k<4} δ_{8,k} = γ_{8,4} = h(−23) = 3. -/
theorem sum_delta8_four_twentythree_value :
    (∑ k ∈ Finset.range 4, (delta 23 8 k : ℚ)) = 3 := by
  rw [sum_delta8_four_7mod8 23 (by norm_num) (by norm_num),
    OctalQuarter2.h1_twentythree]

/-- p = 11 (3 mod 8, чистая комбинаторика): δ_{8,0} + δ_{8,1} = γ_{8,2} = 0. -/
theorem sum_delta8_two_eleven :
    (delta 11 8 0 : ℚ) + (delta 11 8 1 : ℚ) = 0 :=
  sum_delta8_two_3mod8 11 (by norm_num)

/-- p = 23: скаляр δ₁ = 1 = h(−2·23)/4 (h₂ = h(−184) = 4). -/
theorem delta8_one_twentythree : (delta 23 8 1 : ℚ) = 1 := by
  have h : delta 23 8 1 = (1 : ℤ) := by decide
  exact_mod_cast h

/-- Профиль Th.3 для p = 23 пересобирается из ОДНОГО скаляра через
`th3_delta_goal_iff` (ср. прямое `OctalUltimate.th3_delta_goal_twentythree`). -/
theorem th3_goal_twentythree_via_scalar :
    GiriOctal.th3_delta_goal 23 (OctalClose.h1 23) 4 := by
  apply (th3_delta_goal_iff 23 (by norm_num) (by norm_num)
    OctalUltimate.orderOf_8_twentythree (4 : ℚ)).mpr
  rw [delta8_one_twentythree]
  norm_num

/-- **🏆 p = 23, следствие Th.3 — БЕЗУСЛОВНО**: n₀+n₁−n₆−n₇ = h(−23) = 3
(ср. `OctalUltimate.th3_consequences_twentythree` — там тот же факт требовал
δ-профиль; здесь — только P2/структура). -/
theorem th3_consequence_second_twentythree_value :
    (ncount 23 8 0 : ℚ) + (ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)
      - (ncount 23 8 7 : ℚ) = 3 := by
  rw [th3_consequence_second 23 (by norm_num) (by norm_num),
    OctalQuarter2.h1_twentythree]

end Showcases

-- ============================================================
-- §5. KERNEL-СЕРТИФИКАТ
-- ============================================================

#print axioms OctalGammaBridge.sum_delta_eq_gamma
#print axioms OctalGammaBridge.sum_delta10_five
#print axioms OctalGammaBridge.sum_delta8_two_7mod8
#print axioms OctalGammaBridge.th3_delta_goal_iff
#print axioms OctalGammaBridge.th1_delta_goal_3mod8_iff
#print axioms OctalGammaBridge.th3_consequence_second
#print axioms OctalGammaBridge.th3_consequences_iff_delta_one
#print axioms OctalGammaBridge.th3_consequences_classNumber_of_delta_one

end OctalGammaBridge
