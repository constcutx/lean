
import giri_octal
import param_full_close
import k5p_final
import giri_linked

/-!
# octal_close.lean — OCTAL-CLOSE: класс-числовые входы OCTAL-EXT
(namespace `OctalClose`; импорты: giri_octal + param_full_close + k5p_final +
giri_linked; mathlib @5aedf732; 0 sorry/axiom/admit)

## Что здесь сделано

`giri_octal.lean` (OCTAL-EXT, Girstmair arXiv:2510.07873v4, Th.1–Th.3) сформулировал
δ-профили десятично-восьмеричных цифр 1/p как def-цели с АБСТРАКТНЫМИ
параметрами h₁, h₂ : ℚ. Здесь эти параметры заменяются на НАШИ уже доказанные
числа классов:

* h₁(p) = h(−p)  = classNumber ℚ(√−p)  — `ParamFullClose.main_theorem`
  (безусловно, p ≡ 3 (mod 4), p ≥ 7);
* h₂(p) = h(−5p) = classNumber ℚ(√−5p) — `K5pFinal.main_theorem_K5p`
  (безусловно, p ≡ 3 (mod 4), включая p = 3, 7).

Мосты (§1–§2, БЕЗУСЛОВНО):

* `h1_eq_hMinus`, `h1_eq_dirichlet`:
      h₁ = hMinus p = −S(p)/p,   S(p) = Σ_{a<p} (a/p)·a;
* `h2_eq_hMinus5P`, `h2_eq_neg_Ssum`, `h2_eq_neg_zsum`, `h2_eq_neg_zsum_rat`:
      h₂ = −S5/(5p),   S5 = Σ_{a mod 5p} χ_{−5p}(a)·a
  (ℂ-, ℤ-сумма Лежандра- и ℚ-формы).

Замыкание отложенной def-цели §8 `giri_octal` (§3):

* `sum_bridge_goal_3mod8_proved` — def-цель `sum_bridge_goal_3mod8` ДОКАЗАНА
  (ранее не хватало лишь согласования кастов ℤ → ℚ): из δ-профиля Th.1 (ветвь
  3 mod 8) следует 2·Σ_k k·n_{10,k} = 9T − 9h₁, T = (p−1)/2 (форма Сатца 11).

Следствия δ-профилей с ЯВНЫМИ h₁/h₂ (§3, условные на сам δ-профиль):

* `sum9_th1_*_classNumber`, `sum9_th1_classNumber` — Σ_{k<5}(9−2k)δ_k = 9·h₁,
  где h₁ = classNumber ℚ(√−p);
* `sum9_th1_*_closed`, `sum9_th1_closed` — то же с h₁ = −S(p)/p;
* `sum11_th2_*_classNumber`, `sum11_th2_classNumber` и `..._closed` — Th.2:
  Σ_{k<5}(9−2k)δ_k = 11·h₁.

ВИТРИНЫ (§4, ПОЛНОСТЬЮ БЕЗУСЛОВНЫЕ — δ-профиль вычислен в ядре через `decide`
по `GiriFreq.delta`, а числа классов — через наши теоремы):

* p = 7  (Th.2, 7 mod 8): δ = (0,1,1,0,−1), h₁ = 1, h₂ = 2;
  `sum11_th2_seven`: Σ(9−2k)δ = 11 = 11·h₁;
* p = 11 (мосты без δ-ветви: ord_11(10) = 2): h₁ = 1, h₂ = h(−55) = 4;
* p = 19 (Th.2, 3 mod 8): δ = (1,−2,2,2,0), h₁ = 1, h₂ = 8;
  `sum11_th2_nineteen`: Σ = 11 = 11·h₁;
* p = 31 (Th.1, 7 mod 8): δ = (1,1,3,−1,−1), h₁ = 3, h₂ = 4;
  `sum9_th1_thirtyone`: Σ = 27 = 9·h₁;
* p = 3  (мост h₂): h₂ = h(−15) = 2.

## Честный остаток

Мосты и следствия безусловны ТОЛЬКО после подстановки h₁/h₂ = classNumber.
Сами δ-профили `th1_delta_goal_*`/`th2_delta_goal_*`/`th3_delta_goal` остаются
ОТКРЫТЫМИ структурными утверждениями о количествах Q/N-точек в интервалах
I_k = (kp/b, (k+1)p/b) — содержательная часть Th.1/Th.2 статьи (интервальные
суммы Лежандра Берндта [Berndt76, Th. 7.1/8.1]); здесь они фигурируют
гипотезами, а для p = 7, 19, 31 — вычислены в ядре. Th.3 требует
h₂ = h(−2p) = h(−8p) — конвейера h(−2p) у нас нет (не покрыт этим файлом).

Численная проверка (python, точные дроби, перед Lean): h(−p), h(−5p) перебором
приведённых форм; δ_k = |Q∩I_k| − |N∩I_k|; профили Th.1/Th.2 и
Σ(9−2k)δ ∈ {9h₁, 11h₁} — 0 расхождений для всех применимых простых p < 300
(исключение: p = 3, где ветвь Th.1 не выполняется — def-цель там ложна;
в нашем файле она и не утверждается).

Сборка (cwd = ath/lean; olean-цепочка giri_octal, param_full_close, k5p_final,
giri_linked):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . octal_close.lean
-/

set_option maxRecDepth 12000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

open GiriFreq

namespace OctalClose

-- ============================================================
-- §0. h₁/h₂ КАК НАШИ ЧИСЛА КЛАССОВ
-- ============================================================

/-- h₁(p) := h(−p) — в нашей формализации число классов ℚ(√−p). -/
def h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ :=
  ((NumberField.classNumber (ParamGround.KP p) : ℤ) : ℚ)

/-- h₂(p) := h(−5p) — в нашей формализации число классов ℚ(√−5p). -/
def h2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ :=
  ((NumberField.classNumber (K5pGround.K5P p) : ℕ) : ℚ)

/-- Дирихлева форма h₁: −S(p)/p, S(p) = Σ_{a<p} (a/p)·a. -/
def h1Dirichlet (p : ℕ) [Fact p.Prime] : ℚ :=
  -((XAltHminus.dirichletSum p : ℤ) : ℚ) / (p : ℚ)

-- ============================================================
-- §1. МОСТ h₁: h(−p) = classNumber ℚ(√−p) = −S(p)/p
-- ============================================================

/-- **МОСТ h₁ (ℤ)**: `classNumber ℚ(√−p) = hMinus p = −S(p)/p` —
развёртка нашей главной теоремы `ParamFullClose.main_theorem`. -/
theorem classNumber_KP_eq_hMinus (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (NumberField.classNumber (ParamGround.KP p) : ℤ) = ParamFinal.hMinus p :=
  ParamFullClose.main_theorem p hp7

/-- **МОСТ h₁ (ℚ)**: h₁(p) = hMinus p — БЕЗУСЛОВНО (p ≡ 3 mod 4, p ≥ 7). -/
theorem h1_eq_hMinus (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    h1 p = ((ParamFinal.hMinus p : ℤ) : ℚ) := by
  unfold h1
  rw [classNumber_KP_eq_hMinus p hp7]

/-- 🎯 **МОСТ h₁ в форме Дирихле**: h₁(p) = −S(p)/p, S(p) = Σ_{a<p} (a/p)·a
— БЕЗУСЛОВНО (p ≡ 3 mod 4, p ≥ 7). Использует целость суммы Дирихле
`XAltHminus.a1_divisibility` (p ∣ S(p)) и `main_theorem`. -/
theorem h1_eq_dirichlet (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    h1 p = h1Dirichlet p := by
  unfold h1 h1Dirichlet
  have h : (NumberField.classNumber (ParamGround.KP p) : ℤ) = ParamFinal.hMinus p :=
    ParamFullClose.main_theorem p hp7
  have hp5 : 5 ≤ p := by omega
  obtain ⟨q, hq⟩ := XAltHminus.a1_divisibility p hp5
  have hpq : (p : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hMinus_val : ParamFinal.hMinus p = -q := by
    unfold ParamFinal.hMinus
    rw [hq]
    have h1 : -((p : ℤ) * q) = -q * (p : ℤ) := by ring
    rw [h1, Int.mul_ediv_cancel (-q) hpq]
  rw [h, hMinus_val, hq]
  push_cast
  field_simp

-- ============================================================
-- §2. МОСТ h₂: h(−5p) = classNumber ℚ(√−5p) = −S5/(5p)
-- ============================================================

/-- **МОСТ h₂ (ℂ)**: `classNumber ℚ(√−5p) = hMinus5P` — развёртка нашей
главной теоремы K5p `K5pFinal.main_theorem_K5p`. -/
theorem classNumber_K5P_eq_hMinus5P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (NumberField.classNumber (K5pGround.K5P p) : ℂ) =
      K5pFinal.hMinus5P p (Fact.out : p % 4 = 3) :=
  K5pFinal.main_theorem_K5p p

/-- **МОСТ h₂ (ℚ-деф + ℂ)**: h₂(p) = hMinus5P p. -/
theorem h2_eq_hMinus5P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (h2 p : ℂ) = K5pFinal.hMinus5P p (Fact.out : p % 4 = 3) := by
  unfold h2
  push_cast
  exact K5pFinal.main_theorem_K5p p

/-- **МОСТ h₂ = −S5/(5p)** (ℂ-форма через Ssum на ZMod (5p)). -/
theorem h2_eq_neg_Ssum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp5 : p ≠ 5) :
    (h2 p : ℂ) =
      -(GlueM.Ssum (5 * p) (GlueM.chi5pM p hp5)) / ((5 * p : ℕ) : ℂ) := by
  unfold h2
  rw [Rat.cast_natCast]
  rw [K5pFinal.main_theorem_K5p (p := p)]
  unfold K5pFinal.hMinus5P GlueM.hMinus5P
  rfl

/-- **МОСТ h₂ = −S5/(5p)** в ℤ-сумме Лежандра (витринная форма;
мост `K5pFinal.Ssum_chi5p_eq_zsum`), ℂ-форма. -/
theorem h2_eq_neg_zsum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp5 : p ≠ 5) :
    (h2 p : ℂ) =
      -(((∑ i ∈ Finset.range (5 * p),
          K5pGround.chi5p p (i : ℤ) * (i : ℤ) : ℤ)) : ℂ)
        / ((5 * p : ℕ) : ℂ) := by
  rw [h2_eq_neg_Ssum p hp5, K5pFinal.Ssum_chi5p_eq_zsum p hp5]

/-- **МОСТ h₂ = −S5/(5p)** в ℚ (инъективность ℚ → ℂ). -/
theorem h2_eq_neg_zsum_rat (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp5 : p ≠ 5) :
    h2 p =
      -(((∑ i ∈ Finset.range (5 * p),
          K5pGround.chi5p p (i : ℤ) * (i : ℤ) : ℤ)) : ℚ)
        / ((5 * p : ℕ) : ℚ) := by
  have h : (h2 p : ℂ) =
      ((-(((∑ i ∈ Finset.range (5 * p),
          K5pGround.chi5p p (i : ℤ) * (i : ℤ) : ℤ)) : ℚ)
        / ((5 * p : ℕ) : ℚ) : ℚ) : ℂ) := by
    unfold h2
    push_cast
    have hC := h2_eq_neg_zsum p hp5
    push_cast at hC
    exact hC
  exact Rat.cast_injective h

-- ============================================================
-- §3. ЗАМЫКАНИЕ DEF-ЦЕЛИ §8 GIRI_OCTAL И СЛЕДСТВИЯ С h₁/h₂
-- ============================================================

/-- 🎯 **ЗАМЫКАНИЕ def-цели §8 `giri_octal`**: `sum_bridge_goal_3mod8` доказана.
Это ровно «последний кирпич» моста Satz 11: из δ-профиля Th.1 (ветвь 3 mod 8)
следует 2·Σ_k k·n_{10,k} = 9T − 9h₁, T = (p−1)/2. Ранее в `giri_octal` числились
закрытыми оба ингредиента по отдельности (`two_mul_sum_ncount_ten` в ℤ и
`sum9_th1_3mod8` в ℚ), здесь сшиты касты ℤ → ℚ. -/
theorem sum_bridge_goal_3mod8_proved (p : ℕ) [Fact p.Prime] (h1 h2 : ℚ) :
    GiriOctal.sum_bridge_goal_3mod8 p h1 h2 := by
  intro hp4 h8 hord hgoal
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp4
    norm_num at hp4
  have hZ := GiriOctal.two_mul_sum_ncount_ten p hp2 hp4
  have h9 := GiriOctal.sum9_th1_3mod8 p hgoal h8 hord
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hc
  rw [h9] at hc
  exact hc

-- ------ Th.1: Σ(9−2k)δ = 9h₁, h₁ = classNumber ℚ(√−p) ------

/-- Следствие Th.1 (ветвь 3 mod 8) с h₁ = classNumber ℚ(√−p). -/
theorem sum9_th1_3mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2)
    (hgoal : GiriOctal.th1_delta_goal_3mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 9 * h1 p :=
  GiriOctal.sum9_th1_3mod8 p hgoal h8 hord

/-- Следствие Th.1 (ветвь 7 mod 8) с h₁ = classNumber ℚ(√−p). -/
theorem sum9_th1_7mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 7) (hord : orderOf (10 : ZMod p) = (p - 1) / 2)
    (hgoal : GiriOctal.th1_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 9 * h1 p :=
  GiriOctal.sum9_th1_7mod8 p hgoal h8 hord

/-- **СВОДНАЯ Th.1 (обе ветви p mod 8)**: Σ(9−2k)δ = 9·h₁,
h₁ = classNumber ℚ(√−p) (условно на δ-профиле соответствующей ветви). -/
theorem sum9_th1_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 3 ∨ p % 8 = 7) (hord : orderOf (10 : ZMod p) = (p - 1) / 2)
    (hg3 : GiriOctal.th1_delta_goal_3mod8 p (h1 p) (h2 p))
    (hg7 : GiriOctal.th1_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 9 * h1 p := by
  rcases h8 with h | h
  · exact sum9_th1_3mod8_classNumber p h hord hg3
  · exact sum9_th1_7mod8_classNumber p h hord hg7

/-- Следствие Th.1 (ветвь 3 mod 8), h₁ ЯВНО = −S(p)/p. -/
theorem sum9_th1_3mod8_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2)
    (hgoal : GiriOctal.th1_delta_goal_3mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 9 * h1Dirichlet p := by
  have h := GiriOctal.sum9_th1_3mod8 p hgoal h8 hord
  rw [h, h1_eq_dirichlet p hp7]

/-- Следствие Th.1 (ветвь 7 mod 8), h₁ ЯВНО = −S(p)/p. -/
theorem sum9_th1_7mod8_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2)
    (hgoal : GiriOctal.th1_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 9 * h1Dirichlet p := by
  have h := GiriOctal.sum9_th1_7mod8 p hgoal h8 hord
  rw [h, h1_eq_dirichlet p hp7]

/-- **СВОДНАЯ Th.1 (обе ветви), h₁ = −S(p)/p.** -/
theorem sum9_th1_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h8 : p % 8 = 3 ∨ p % 8 = 7) (hord : orderOf (10 : ZMod p) = (p - 1) / 2)
    (hg3 : GiriOctal.th1_delta_goal_3mod8 p (h1 p) (h2 p))
    (hg7 : GiriOctal.th1_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 9 * h1Dirichlet p := by
  rcases h8 with h | h
  · exact sum9_th1_3mod8_closed p hp7 h hord hg3
  · exact sum9_th1_7mod8_closed p hp7 h hord hg7

-- ------ Th.2: Σ(9−2k)δ = 11h₁, h₁ = classNumber ℚ(√−p) ------

/-- Следствие Th.2 (ветвь 3 mod 8) с h₁ = classNumber ℚ(√−p). -/
theorem sum11_th2_3mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1)
    (hgoal : GiriOctal.th2_delta_goal_3mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 11 * h1 p :=
  GiriOctal.sum11_th2_3mod8 p hgoal h8 hord

/-- Следствие Th.2 (ветвь 7 mod 8) с h₁ = classNumber ℚ(√−p). -/
theorem sum11_th2_7mod8_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 7) (hord : orderOf (10 : ZMod p) = p - 1)
    (hgoal : GiriOctal.th2_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 11 * h1 p :=
  GiriOctal.sum11_th2_7mod8 p hgoal h8 hord

/-- **СВОДНАЯ Th.2 (обе ветви p mod 8)**: Σ(9−2k)δ = 11·h₁. -/
theorem sum11_th2_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 3 ∨ p % 8 = 7) (hord : orderOf (10 : ZMod p) = p - 1)
    (hg3 : GiriOctal.th2_delta_goal_3mod8 p (h1 p) (h2 p))
    (hg7 : GiriOctal.th2_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 11 * h1 p := by
  rcases h8 with h | h
  · exact sum11_th2_3mod8_classNumber p h hord hg3
  · exact sum11_th2_7mod8_classNumber p h hord hg7

/-- Следствие Th.2 (ветвь 3 mod 8), h₁ ЯВНО = −S(p)/p. -/
theorem sum11_th2_3mod8_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = p - 1)
    (hgoal : GiriOctal.th2_delta_goal_3mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 11 * h1Dirichlet p := by
  have h := GiriOctal.sum11_th2_3mod8 p hgoal h8 hord
  rw [h, h1_eq_dirichlet p hp7]

/-- Следствие Th.2 (ветвь 7 mod 8), h₁ ЯВНО = −S(p)/p. -/
theorem sum11_th2_7mod8_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h8 : p % 8 = 7) (hord : orderOf (10 : ZMod p) = p - 1)
    (hgoal : GiriOctal.th2_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 11 * h1Dirichlet p := by
  have h := GiriOctal.sum11_th2_7mod8 p hgoal h8 hord
  rw [h, h1_eq_dirichlet p hp7]

/-- **СВОДНАЯ Th.2 (обе ветви), h₁ = −S(p)/p.** -/
theorem sum11_th2_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h8 : p % 8 = 3 ∨ p % 8 = 7) (hord : orderOf (10 : ZMod p) = p - 1)
    (hg3 : GiriOctal.th2_delta_goal_3mod8 p (h1 p) (h2 p))
    (hg7 : GiriOctal.th2_delta_goal_7mod8 p (h1 p) (h2 p)) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 11 * h1Dirichlet p := by
  rcases h8 with h | h
  · exact sum11_th2_3mod8_closed p hp7 h hord hg3
  · exact sum11_th2_7mod8_closed p hp7 h hord hg7

-- ============================================================
-- §4. ВИТРИНЫ (ПОЛНОСТЬЮ БЕЗУСЛОВНЫЕ)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩

-- ------ p = 7 (Th.2, ветвь 7 mod 8) ------

/-- ord_7(10) = 6 = p − 1 (10 — первообразный корень mod 7). -/
theorem orderOf_10_seven : orderOf (10 : ZMod 7) = 7 - 1 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- **δ-профиль Th.2 (p = 7) — ВЫЧИСЛЕН**: при h₁ = 1, h₂ = 2
δ₀..δ₄ = (0, 1, 1, 0, −1) (`decide` по `GiriFreq.delta`). -/
theorem th2_delta_goal_seven : GiriOctal.th2_delta_goal_7mod8 7 (1 : ℚ) (2 : ℚ) := by
  intro h8 hord
  have d0 : delta 7 10 0 = (0 : ℤ) := by decide
  have d1 : delta 7 10 1 = (1 : ℤ) := by decide
  have d2 : delta 7 10 2 = (1 : ℤ) := by decide
  have d3 : delta 7 10 3 = (0 : ℤ) := by decide
  have d4 : delta 7 10 4 = (-1 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [d0, d1, d2, d3, d4]; norm_num)

/-- h₁(7) = h(−7) = classNumber ℚ(√−7) = 1. -/
theorem h1_seven : h1 7 = 1 := by
  unfold h1
  rw [ParamFullClose.p7_classNumber_eq_one]
  norm_num

/-- h₂(7) = h(−35) = classNumber ℚ(√−35) = 2. -/
theorem h2_seven : h2 7 = 2 := by
  unfold h2
  exact_mod_cast K5pFinal.classNumber_K5P_seven

/-- 🏆 **ВИТРИНА p = 7 (БЕЗУСЛОВНО)**: Σ(9−2k)δ_{10,k} = 11 = 11·h₁,
h₁ = classNumber ℚ(√−7). -/
theorem sum11_th2_seven :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 7 10 k : ℚ)) = 11 * h1 7 := by
  have h := GiriOctal.sum11_th2_7mod8 7 th2_delta_goal_seven (by norm_num) orderOf_10_seven
  rw [h, h1_seven]

-- ------ p = 11 (мосты без δ-ветви: ord_11(10) = 2) ------

/-- h₁(11) = h(−11) = 1 (cp. `GiriLinked.p11_classNumber_eq_one`). -/
theorem h1_eleven : h1 11 = 1 := by
  unfold h1
  rw [GiriLinked.p11_classNumber_eq_one]
  norm_num

/-- h₂(11) = h(−55) = classNumber ℚ(√−55) = 4 = −S5/55 (S5 = −220). -/
theorem h2_eleven : h2 11 = 4 := by
  unfold h2
  have hC : (NumberField.classNumber (K5pGround.K5P 11) : ℂ) = 4 := by
    rw [K5pFinal.main_theorem_K5p (p := 11)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 11 (by norm_num)]
    have hS : (∑ i ∈ Finset.range (5 * 11),
        K5pGround.chi5p 11 (i : ℤ) * (i : ℤ) : ℤ) = -220 := by decide
    rw [hS]
    norm_num
  exact_mod_cast hC

-- ------ p = 19 (Th.2, ветвь 3 mod 8) ------

/-- ord_19(10) = 18 = p − 1. -/
theorem orderOf_10_nineteen : orderOf (10 : ZMod 19) = 19 - 1 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- **δ-профиль Th.2 (p = 19) — ВЫЧИСЛЕН**: h₁ = 1, h₂ = 8,
δ₀..δ₄ = (1, −2, 2, 2, 0). -/
theorem th2_delta_goal_nineteen : GiriOctal.th2_delta_goal_3mod8 19 (1 : ℚ) (8 : ℚ) := by
  intro h8 hord
  have d0 : delta 19 10 0 = (1 : ℤ) := by decide
  have d1 : delta 19 10 1 = (-2 : ℤ) := by decide
  have d2 : delta 19 10 2 = (2 : ℤ) := by decide
  have d3 : delta 19 10 3 = (2 : ℤ) := by decide
  have d4 : delta 19 10 4 = (0 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [d0, d1, d2, d3, d4]; norm_num)

/-- h₁(19) = h(−19) = 1. -/
theorem h1_nineteen : h1 19 = 1 := by
  unfold h1
  have h : (NumberField.classNumber (ParamGround.KP 19) : ℤ) = ParamFinal.hMinus 19 :=
    ParamFullClose.main_theorem 19 (by norm_num)
  rw [h]
  unfold ParamFinal.hMinus
  rw [show XAltHminus.dirichletSum 19 = -19 by decide]
  norm_num

/-- h₂(19) = h(−95) = 8. -/
theorem h2_nineteen : h2 19 = 8 := by
  unfold h2
  exact_mod_cast K5pFinal.classNumber_K5P_nineteen

/-- 🏆 **ВИТРИНА p = 19 (БЕЗУСЛОВНО)**: Σ(9−2k)δ = 11 = 11·h₁. -/
theorem sum11_th2_nineteen :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 19 10 k : ℚ)) = 11 * h1 19 := by
  have h := GiriOctal.sum11_th2_3mod8 19 th2_delta_goal_nineteen (by norm_num)
    orderOf_10_nineteen
  rw [h, h1_nineteen]

-- ------ p = 31 (Th.1, ветвь 7 mod 8) ------

/-- h₁(31) = h(−31) = 3 (cp. GiriLinked.p31_classNumber_eq_three). -/
theorem h1_thirtyone : h1 31 = 3 := by
  unfold h1
  rw [GiriLinked.p31_classNumber_eq_three]
  norm_num

/-- h₂(31) = h(−155) = 4 = −S5/155 (S5 = −620). -/
theorem h2_thirtyone : h2 31 = 4 := by
  unfold h2
  have hC : (NumberField.classNumber (K5pGround.K5P 31) : ℂ) = 4 := by
    rw [K5pFinal.main_theorem_K5p (p := 31)]
    unfold K5pFinal.hMinus5P GlueM.hMinus5P
    rw [K5pFinal.Ssum_chi5p_eq_zsum 31 (by norm_num)]
    have hS : (∑ i ∈ Finset.range (5 * 31),
        K5pGround.chi5p 31 (i : ℤ) * (i : ℤ) : ℤ) = -620 := by decide
    rw [hS]
    norm_num
  exact_mod_cast hC

/-- **δ-профиль Th.1 (p = 31) — ВЫЧИСЛЕН**: h₁ = 3, h₂ = 4,
δ₀..δ₄ = (1, 1, 3, −1, −1). -/
theorem th1_delta_goal_thirtyone : GiriOctal.th1_delta_goal_7mod8 31 (3 : ℚ) (4 : ℚ) := by
  intro h8 hord
  have d0 : delta 31 10 0 = (1 : ℤ) := by decide
  have d1 : delta 31 10 1 = (1 : ℤ) := by decide
  have d2 : delta 31 10 2 = (3 : ℤ) := by decide
  have d3 : delta 31 10 3 = (-1 : ℤ) := by decide
  have d4 : delta 31 10 4 = (-1 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [d0, d1, d2, d3, d4]; norm_num)

/-- 🏆 **ВИТРИНА p = 31 (БЕЗУСЛОВНО)**: Σ(9−2k)δ = 27 = 9·h₁
(Th.1, ветвь 7 mod 8). -/
theorem sum9_th1_thirtyone :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 31 10 k : ℚ)) = 9 * h1 31 := by
  have hord : orderOf (10 : ZMod 31) = (31 - 1) / 2 := by
    simpa using GiriLinked.giri_orderOf_10_31
  have h := GiriOctal.sum9_th1_7mod8 31 th1_delta_goal_thirtyone (by norm_num) hord
  rw [h, h1_thirtyone]

-- ------ p = 3 (мост h₂) ------

/-- h₂(3) = h(−15) = 2. -/
theorem h2_three : h2 3 = 2 := by
  unfold h2
  exact_mod_cast K5pFinal.classNumber_K5P_three

end Showcases

end OctalClose
