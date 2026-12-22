import Mathlib

-- ============================================================
-- legendre_transform.lean — ПРЕОБРАЗОВАНИЕ ЛЕЖАНДРА
-- (выпукло-сопряжённая функция / преобразование Лежандра–Фенхеля)
-- для функций ℝ → ℝ
--
-- МАТЕМАТИКА. Для f : ℝ → ℝ её преобразование Лежандра определяется как
--
--     (L f)(y) = sup_x ( y·x − f x ).
--
-- Это выпукло-сопряжённая функция (Legendre–Fenchel transform) в простейшем
-- одномерном случае: L f = f*. Эквивалентная запись через множество:
--
--     (L f)(y) = sSup { t | ∃ x, t = y·x − f x } = sSup (range (fun x ↦ y·x − f x)).
--
-- В mathlib выпукло-сопряжённая функция ОТСУТСТВУЕТ (нет ни ConvexConjugate,
-- ни LegendreTransform); этот файл — самодостаточная формализация базовой
-- теории: элементарные свойства sSup-конструкции (оценки, монотонность,
-- сдвиг на константу, положительное масштабирование аргумента и значения,
-- выпуклость по y, субаддитивность), неравенство Фенхеля–Юнга, явные
-- свидетели (x²/2, |x|, a·x+b, eˣ), а также областная версия и
-- неравенство Юнга: сопряжённой к x^p/p на [0,∞) служит y^q/q для
-- сопряжённых показателей Гёльдера p, q (1/p + 1/q = 1).
--
-- КОНВЕНЦИЯ О sSup. В условно полной решётке ℝ значение sSup определено
-- для любого множества; для неограниченного сверху множества оно равно
-- junk-значению sSup ∅ = 0. Там, где это существенно, в формулировках
-- стоит гипотеза BddAbove (в стиле §1), там, где нет — мы избегаем
-- сравнений через предельный переход (см. ltransform_abs_unbounded,
-- где «sup = +∞» выражается строгой формой ∀ M ∃ x, M ≤ y·x − |x|).
--
-- СОДЕРЖАНИЕ (нумерация §1–§4):
--   §1  Определение ltransform и общая теория (le_ltransform, ltransform_le,
--       fenchel_young, ltransform_mono_of_le, ltransform_sub_const,
--       ltransform_smul, ltransform_comp_mul, convex_ltransform,
--       ltransform_add_le)
--   §2  Явные свидетели: ltransform_sq_half, ltransform_abs,
--       ltransform_abs_unbounded, ltransform_affine, ltransform_exp,
--       ltransform_exp_zero + числовые витрины
--   §3  Областная версия ltransformOn и неравенство Юнга
--       (ltransformOn_young, витрина ltransformOn_quartic)
--   §4  Дискретный вариант dltransform (Fin n)
--
-- Все утверждения доказаны полностью (файл machine-checked, rc=0).
-- ============================================================

namespace LegendreTransform

noncomputable section

-- ============================================================
-- §1. Определение и общая теория
-- ============================================================

/-- Преобразование Лежандра (выпукло-сопряжённая функция) для f : ℝ → ℝ:
`ltransform f y = sSup (range (fun x => y * x - f x))`, то есть
`sSup { t | ∃ x, t = y * x - f x }`. -/
noncomputable def ltransform (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup (Set.range (fun x => y * x - f x))

/-- Оценка снизу: каждый элемент множества `{y·x − f x}` не превосходит
преобразование Лежандра (при условии ограниченности сверху). -/
theorem le_ltransform {f : ℝ → ℝ} {y : ℝ}
    (h : BddAbove (Set.range (fun x => y * x - f x))) (x : ℝ) :
    y * x - f x ≤ ltransform f y :=
  le_csSup h (Set.mem_range_self x)

/-- Оценка сверху: если все значения `y·x − f x` не превосходят `a`,
то и `ltransform f y ≤ a`. -/
theorem ltransform_le {f : ℝ → ℝ} {y a : ℝ} (h : ∀ x, y * x - f x ≤ a) :
    ltransform f y ≤ a :=
  csSup_le (Set.range_nonempty _) (by rintro t ⟨x, rfl⟩; exact h x)

/-- Неравенство Фенхеля–Юнга: `y·x ≤ f x + (L f)(y)` при ограниченности
множества сверху. -/
theorem fenchel_young {f : ℝ → ℝ} {y : ℝ}
    (h : BddAbove (Set.range (fun x => y * x - f x))) (x : ℝ) :
    y * x ≤ f x + ltransform f y := by
  have h1 := le_ltransform h x
  linarith

/-- Монотонность: из `f ≤ g` следует `(L g)(y) ≤ (L f)(y)` (преобразование
Лежандра обращает порядок). -/
theorem ltransform_mono_of_le {f g : ℝ → ℝ} (hfg : ∀ x, f x ≤ g x) {y : ℝ}
    (hf : BddAbove (Set.range (fun x => y * x - f x))) :
    ltransform g y ≤ ltransform f y := by
  refine ltransform_le (fun x => ?_)
  have h1 : y * x - f x ≤ ltransform f y := le_ltransform hf x
  have h2 : y * x - g x ≤ y * x - f x := by linarith [hfg x]
  linarith

/-- Сдвиг функции на константу: `L (f − c)(y) = (L f)(y) + c`. -/
theorem ltransform_sub_const (f : ℝ → ℝ) (y c : ℝ)
    (h : BddAbove (Set.range (fun x => y * x - f x))) :
    ltransform (fun x => f x - c) y = ltransform f y + c := by
  have h' : BddAbove (Set.range (fun x => y * x - (f x - c))) := by
    obtain ⟨B, hB⟩ := h
    exact ⟨B + c, by
      rintro t ⟨x, rfl⟩
      have := hB (Set.mem_range_self x)
      linarith⟩
  refine le_antisymm ?_ ?_
  · refine ltransform_le (fun x => ?_)
    have h1 : y * x - f x ≤ ltransform f y := le_ltransform h x
    have h2 : y * x - (f x - c) = y * x - f x + c := by ring
    linarith
  · have h3 : ltransform f y ≤ ltransform (fun x => f x - c) y - c := by
      refine ltransform_le (fun x => ?_)
      have h1 : y * x - (f x - c) ≤ ltransform (fun x => f x - c) y := le_ltransform h' x
      linarith
    linarith

/-- Вспомогательный факт: для a > 0 супремум множества, умноженного на a,
равен a, умноженному на супремум (включая случай неограниченного множества,
когда обе части равны junk-значению sSup ∅ = 0). -/
private theorem csSup_image_mul_left {a : ℝ} (ha : 0 < a) (s : Set ℝ) :
    sSup ((fun t => a * t) '' s) = a * sSup s := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  by_cases hs : BddAbove s
  · have hs' : BddAbove ((fun t => a * t) '' s) := by
      obtain ⟨B, hB⟩ := hs
      exact ⟨a * B, by
        rintro z ⟨t, ht, rfl⟩
        exact mul_le_mul_of_nonneg_left (hB ht) ha.le⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hsne.image _) ?_
      rintro z ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hs ht) ha.le
    · have hbound : sSup s ≤ sSup ((fun t => a * t) '' s) / a := by
        refine csSup_le hsne ?_
        intro t ht
        rw [le_div_iff₀ ha]
        have h1 : a * t ≤ sSup ((fun t => a * t) '' s) :=
          le_csSup hs' ⟨t, ht, rfl⟩
        linarith
      have h2 := mul_le_mul_of_nonneg_left hbound ha.le
      rwa [mul_div_cancel₀ _ ha.ne'] at h2
  · have hs' : ¬ BddAbove ((fun t => a * t) '' s) := by
      intro hcon
      apply hs
      obtain ⟨B, hB⟩ := hcon
      refine ⟨B / a, ?_⟩
      intro t ht
      have h1 : a * t ≤ B := hB ⟨t, ht, rfl⟩
      rw [le_div_iff₀ ha]
      linarith
    rw [csSup_of_not_bddAbove hs, csSup_of_not_bddAbove hs']
    simp

/-- Положительное масштабирование значения:
`L (a·f)(y) = a · (L f)(y/a)` при a > 0. -/
theorem ltransform_smul {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (y : ℝ) :
    ltransform (fun x => a * f x) y = a * ltransform f (y / a) := by
  have hfun : (fun x : ℝ => y * x - a * f x)
      = (fun t : ℝ => a * t) ∘ (fun x : ℝ => (y / a) * x - f x) := by
    funext x
    simp only [Function.comp_apply]
    field_simp
  unfold ltransform
  rw [hfun, Set.range_comp]
  exact csSup_image_mul_left ha _

/-- Положительное масштабирование аргумента:
`L (x ↦ f (b·x))(y) = (L f)(y/b)` при b > 0. -/
theorem ltransform_comp_mul {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) (y : ℝ) :
    ltransform (fun x => f (b * x)) y = ltransform f (y / b) := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hfun : (fun x : ℝ => y * x - f (b * x))
      = (fun t : ℝ => (y / b) * t - f t) ∘ (fun x : ℝ => b * x) := by
    funext x
    simp only [Function.comp_apply]
    congr 1
    field_simp
  have hsurj : Function.Surjective (fun x : ℝ => b * x) :=
    fun t => ⟨t / b, mul_div_cancel₀ t hb'⟩
  unfold ltransform
  rw [hfun, Set.range_comp, hsurj.range_eq, Set.image_univ]

/-- Выпуклость преобразования Лежандра по переменной y:
`L f (a·y₁ + b·y₂) ≤ a·(L f)(y₁) + b·(L f)(y₂)` для a, b ≥ 0, a + b = 1. -/
theorem convex_ltransform {f : ℝ → ℝ} {y₁ y₂ : ℝ}
    (h₁ : BddAbove (Set.range (fun x => y₁ * x - f x)))
    (h₂ : BddAbove (Set.range (fun x => y₂ * x - f x)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ltransform f (a * y₁ + b * y₂) ≤ a * ltransform f y₁ + b * ltransform f y₂ := by
  refine ltransform_le (fun x => ?_)
  have h1 : y₁ * x - f x ≤ ltransform f y₁ := le_ltransform h₁ x
  have h2 : y₂ * x - f x ≤ ltransform f y₂ := le_ltransform h₂ x
  have h3 : (a * y₁ + b * y₂) * x - f x
      = a * (y₁ * x - f x) + b * (y₂ * x - f x) := by
    linear_combination (f x) * hab
  rw [h3]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Субаддитивность: `L (f + g)(y + z) ≤ (L f)(y) + (L g)(z)`. -/
theorem ltransform_add_le {f g : ℝ → ℝ} {y z : ℝ}
    (hf : BddAbove (Set.range (fun x => y * x - f x)))
    (hg : BddAbove (Set.range (fun x => z * x - g x))) :
    ltransform (fun x => f x + g x) (y + z) ≤ ltransform f y + ltransform g z := by
  refine ltransform_le (fun x => ?_)
  have h1 : y * x - f x ≤ ltransform f y := le_ltransform hf x
  have h2 : z * x - g x ≤ ltransform g z := le_ltransform hg x
  linarith

-- ============================================================
-- §2. Явные свидетели
-- ============================================================

/-- Сопряжённая к x²/2 — снова y²/2: sup_x (y·x − x²/2) = y²/2
(максимум достигается в x = y). -/
theorem ltransform_sq_half (y : ℝ) :
    ltransform (fun x => x ^ 2 / 2) y = y ^ 2 / 2 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨y * 0 - 0 ^ 2 / 2, Set.mem_range_self 0⟩
  · rintro a ⟨x, rfl⟩
    nlinarith [sq_nonneg (x - y)]
  · intro w hw
    refine ⟨y * y - y ^ 2 / 2, Set.mem_range_self y, ?_⟩
    nlinarith

/-- Сопряжённая к |x| при |y| ≤ 1 равна 0: sup_x (y·x − |x|) = 0
(максимум достигается в x = 0). -/
theorem ltransform_abs {y : ℝ} (hy : |y| ≤ 1) :
    ltransform (fun x => |x|) y = 0 := by
  have hle : ∀ x : ℝ, y * x - |x| ≤ 0 := by
    intro x
    have h1 : y * x ≤ |x| := by
      calc y * x ≤ |y * x| := le_abs_self _
        _ = |y| * |x| := abs_mul y x
        _ ≤ 1 * |x| := by gcongr
        _ = |x| := one_mul _
    linarith
  refine le_antisymm (ltransform_le hle) ?_
  have hbdd : BddAbove (Set.range (fun x : ℝ => y * x - |x|)) :=
    ⟨0, by rintro t ⟨x, rfl⟩; exact hle x⟩
  have hmem : (0 : ℝ) ∈ Set.range (fun x : ℝ => y * x - |x|) :=
    ⟨0, by simp⟩
  exact le_csSup hbdd hmem

/-- Строгая форма утверждения «sup_x (y·x − |x|) = +∞ при |y| > 1»:
для любого M найдётся x со значением не меньше M. -/
theorem ltransform_abs_unbounded {y : ℝ} (hy : 1 < |y|) :
    ∀ M, ∃ x, M ≤ y * x - |x| := by
  intro M
  by_cases hy0 : 0 ≤ y
  · have hyab : |y| = y := abs_of_nonneg hy0
    have hy1 : 0 < y - 1 := by
      rw [hyab] at hy
      linarith
    have ht : M ≤ (y - 1) * max (M / (y - 1)) 0 := by
      calc M = (y - 1) * (M / (y - 1)) := (mul_div_cancel₀ M hy1.ne').symm
        _ ≤ (y - 1) * max (M / (y - 1)) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hy1.le
    refine ⟨max (M / (y - 1)) 0, ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    linarith
  · have hyab : |y| = -y := abs_of_neg (not_le.mp hy0)
    have hy1 : 0 < -y - 1 := by
      rw [hyab] at hy
      linarith
    have ht : M ≤ (-y - 1) * max (M / (-y - 1)) 0 := by
      calc M = (-y - 1) * (M / (-y - 1)) := (mul_div_cancel₀ M hy1.ne').symm
        _ ≤ (-y - 1) * max (M / (-y - 1)) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hy1.le
    refine ⟨-max (M / (-y - 1)) 0, ?_⟩
    have ht0 : 0 ≤ max (M / (-y - 1)) 0 := le_max_right _ _
    rw [abs_of_nonpos (neg_nonpos.mpr ht0)]
    linarith

/-- Сопряжённая к аффинной функции a·x + b: sup_x (a·x − (a·x + b)) = −b
(выражение под sup постоянно). -/
theorem ltransform_affine (a b : ℝ) :
    ltransform (fun x => a * x + b) a = -b := by
  have h : Set.range (fun x : ℝ => a * x - (a * x + b)) = {(-b : ℝ)} := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_singleton_iff.mpr (by ring)
    · rintro rfl
      exact ⟨0, by ring⟩
  rw [ltransform, h, csSup_singleton]

/-- Сопряжённая к экспоненте (y > 0): sup_x (y·x − eˣ) = y·log y − y
(максимум достигается в x = log y; в доказательстве — неравенство
`exp u ≥ 1 + u` при u = x − log y). -/
theorem ltransform_exp {y : ℝ} (hy : 0 < y) :
    ltransform Real.exp y = y * Real.log y - y := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨y * 0 - Real.exp 0, Set.mem_range_self 0⟩
  · rintro a ⟨x, rfl⟩
    have h := Real.add_one_le_exp (x - Real.log y)
    rw [Real.exp_sub, Real.exp_log hy] at h
    have h' : y * (x - Real.log y + 1) ≤ Real.exp x := by
      have h2 := mul_le_mul_of_nonneg_left h hy.le
      rwa [mul_div_cancel₀ (Real.exp x) (ne_of_gt hy)] at h2
    nlinarith
  · intro w hw
    refine ⟨y * Real.log y - Real.exp (Real.log y), Set.mem_range_self (Real.log y), ?_⟩
    rw [Real.exp_log hy]
    exact hw

/-- Сопряжённая к экспоненте в точке 0: sup_x (0·x − eˣ) = 0
(значения −eˣ отрицательны и сколь угодно близки к 0 сверху:
при w < 0 берём x = log(−w) − 1, тогда eˣ = (−w)/e < −w). -/
theorem ltransform_exp_zero : ltransform Real.exp 0 = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨0 * 0 - Real.exp 0, Set.mem_range_self 0⟩
  · rintro a ⟨x, rfl⟩
    have h := Real.exp_pos x
    linarith
  · intro w hw
    have hw' : 0 < -w := neg_pos.mpr hw
    have he : (1 : ℝ) < Real.exp 1 := by
      rw [Real.one_lt_exp_iff]
      norm_num
    refine ⟨0 * (Real.log (-w) - 1) - Real.exp (Real.log (-w) - 1),
      Set.mem_range_self (Real.log (-w) - 1), ?_⟩
    have hx : Real.exp (Real.log (-w) - 1) = -w / Real.exp 1 := by
      rw [Real.exp_sub, Real.exp_log hw']
    rw [hx, zero_mul, zero_sub]
    have hlt := div_lt_self hw' he
    linarith

/-- Числовая витрина: (L (x²/2))(3) = 9/2. -/
theorem ltransform_sq_half_at_three : ltransform (fun x => x ^ 2 / 2) 3 = 9 / 2 := by
  rw [ltransform_sq_half]
  norm_num

/-- Числовая витрина: (L exp)(1) = 1·log 1 − 1 = −1. -/
theorem ltransform_exp_one : ltransform Real.exp 1 = -1 := by
  rw [ltransform_exp one_pos, Real.log_one]
  norm_num

/-- Числовая витрина: (L (x ↦ |x|))(0) = 0. -/
theorem ltransform_abs_zero : ltransform (fun x => |x|) 0 = 0 := by
  rw [ltransform_abs (by simp : |(0 : ℝ)| ≤ 1)]

-- ============================================================
-- §3. Областная версия и неравенство Юнга
-- ============================================================

/-- Областная версия преобразования Лежандра: супремум берётся по x ∈ s,
`ltransformOn s f y = sSup { y·x − f x | x ∈ s }`. -/
noncomputable def ltransformOn (s : Set ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup (s.image (fun x => y * x - f x))

/-- Неравенство Юнга (сопряжение на [0,∞)): для сопряжённых показателей
Гёльдера p, q (1/p + 1/q = 1) сопряжённой к x^p/p на [0, ∞) служит y^q/q:
`sup_{x ≥ 0} (y·x − x^p/p) = y^q/q` при y ≥ 0. Верхняя оценка — неравенство
Юнга `a·b ≤ a^p/p + b^q/q`; максимум достигается в x = y^(q/p). -/
theorem ltransformOn_young {p q : ℝ} (hpq : p.HolderConjugate q) {y : ℝ} (hy : 0 ≤ y) :
    ltransformOn (Set.Ici 0) (fun x => x ^ p / p) y = y ^ q / q := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · -- случай y = 0: sup_{x ≥ 0} (−x^p/p) = 0
    have hq0 : q ≠ 0 := hpq.symm.ne_zero
    have h0 : (0 : ℝ) ^ q / q = 0 := by
      rw [Real.zero_rpow hq0, zero_div]
    rw [h0]
    unfold ltransformOn
    have hbdd : BddAbove ((Set.Ici 0).image (fun x : ℝ => 0 * x - x ^ p / p)) := by
      refine ⟨0, ?_⟩
      rintro t ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hx
      have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0 p
      have hp : 0 < p := hpq.pos
      have hp2 : 0 ≤ x ^ p / p := div_nonneg hxp hp.le
      linarith
    have hmem : (0 : ℝ) ∈ (Set.Ici 0).image (fun x : ℝ => 0 * x - x ^ p / p) := by
      refine ⟨0, Set.mem_Ici.mpr le_rfl, ?_⟩
      simp [Real.zero_rpow hpq.ne_zero]
    refine le_antisymm (csSup_le ⟨0, hmem⟩ ?_) (le_csSup hbdd hmem)
    rintro t ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := hx
    have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0 p
    have hp : 0 < p := hpq.pos
    have hp2 : 0 ≤ x ^ p / p := div_nonneg hxp hp.le
    linarith
  · -- случай y > 0
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
    · exact ⟨y * 0 - 0 ^ p / p, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
    · rintro a ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hx
      have hyoung : x * y ≤ x ^ p / p + y ^ q / q :=
        Real.young_inequality_of_nonneg hx0 hy hpq
      linarith
    · intro w hw
      have h1 : 1 + q / p = q := by
        have hp : p ≠ 0 := hpq.ne_zero
        field_simp
        nlinarith [hpq.mul_eq_add]
      have h2 : q / p * p = q := by
        field_simp [hpq.ne_zero]
      have hymul : y * y ^ (q / p) = y ^ q := by
        calc y * y ^ (q / p) = y ^ (1 : ℝ) * y ^ (q / p) := by rw [Real.rpow_one]
          _ = y ^ ((1 : ℝ) + q / p) := (Real.rpow_add hypos 1 (q / p)).symm
          _ = y ^ q := by rw [h1]
      have hxpow : (y ^ (q / p)) ^ p = y ^ q := by
        rw [← Real.rpow_mul hy (q / p) p, h2]
      have h3 : 1 - 1 / p = 1 / q := by
        rw [one_div, one_div, hpq.one_sub_inv]
      have ht : y ^ q - y ^ q / p = y ^ q / q := by
        calc y ^ q - y ^ q / p = y ^ q * (1 - 1 / p) := by ring
          _ = y ^ q * (1 / q) := by rw [h3]
          _ = y ^ q / q := by ring
      refine ⟨y * y ^ (q / p) - (y ^ (q / p)) ^ p / p,
        ⟨y ^ (q / p), Set.mem_Ici.mpr (Real.rpow_nonneg hy (q / p)), rfl⟩, ?_⟩
      rw [hymul, hxpow, ht]
      exact hw

/-- Витрина Юнга для p = 4 (q = 4/3): сопряжённой к x⁴/4 на [0, ∞)
служит (3/4)·y^(4/3). -/
theorem ltransformOn_quartic {y : ℝ} (hy : 0 ≤ y) :
    ltransformOn (Set.Ici 0) (fun x => x ^ 4 / 4) y = 3 / 4 * y ^ (4 / 3 : ℝ) := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3 : ℝ) := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have h := ltransformOn_young (p := (4 : ℝ)) (q := (4 / 3 : ℝ)) hpq hy
  have hfun : (fun x : ℝ => x ^ (4 : ℝ) / (4 : ℝ)) = fun x : ℝ => x ^ 4 / 4 := by
    funext x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hfun] at h
  have htail : ∀ t : ℝ, t / (4 / 3 : ℝ) = 3 / 4 * t := by
    intro t
    rw [div_eq_mul_inv]
    norm_num
    ring
  rw [htail] at h
  exact h

-- ============================================================
-- §4. Дискретный вариант (супремум по конечному множеству)
-- ============================================================

/-- Дискретное преобразование Лежандра для f : Fin n → ℝ:
`dltransform f y = max_{i < n} (y·i − f i)`. -/
noncomputable def dltransform {n : ℕ} [NeZero n] (f : Fin n → ℝ) (y : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i => y * (i : ℝ) - f i)

/-- Неравенство Фенхеля–Юнга в дискретном случае. -/
theorem le_dltransform {n : ℕ} [NeZero n] (f : Fin n → ℝ) (y : ℝ) (i : Fin n) :
    y * (i : ℝ) - f i ≤ dltransform f y := by
  unfold dltransform
  exact Finset.le_sup' (fun i : Fin n => y * (i : ℝ) - f i) (Finset.mem_univ i)

/-- Дискретное преобразование Лежандра монотонно по y (все i ≥ 0). -/
theorem dltransform_mono {n : ℕ} [NeZero n] (f : Fin n → ℝ) {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) : dltransform f y₁ ≤ dltransform f y₂ := by
  unfold dltransform
  refine Finset.sup'_le Finset.univ_nonempty (fun i : Fin n => y₁ * (i : ℝ) - f i)
    (fun i _ => ?_)
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
  have h : y₂ * (i : ℝ) - f i ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n => y₂ * (i : ℝ) - f i) :=
    Finset.le_sup' (fun i : Fin n => y₂ * (i : ℝ) - f i) (Finset.mem_univ i)
  have h2 : y₁ * (i : ℝ) ≤ y₂ * (i : ℝ) := mul_le_mul_of_nonneg_right hy hi
  linarith

/-- Витрина: для f = 0 дискретное преобразование равно y·(n−1) при y ≥ 0
(максимум по i достигается в i = n−1). -/
theorem dltransform_zero (n : ℕ) [NeZero n] {y : ℝ} (hy : 0 ≤ y) :
    dltransform (fun _ : Fin n => (0 : ℝ)) y = y * ((n - 1 : ℕ) : ℝ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold dltransform
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty
      (fun i : Fin n => y * (i : ℝ) - (0 : ℝ)) (fun i _ => ?_)
    have h1 : i.val ≤ n - 1 := by
      have := i.isLt
      omega
    have hi : (i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : y * (i : ℝ) ≤ y * ((n - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hi hy
    simpa using h2
  · have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have h := Finset.le_sup' (fun i : Fin n => y * (i : ℝ) - (0 : ℝ)) hlast
    simpa only [sub_zero] using h

end

end LegendreTransform
