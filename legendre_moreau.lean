import Mathlib
import legendre_transform
import legendre_quadratic

-- ============================================================
-- legendre_moreau.lean — ТЕОРЕМА ФЕНХЕЛЯ–МОРО, МИНИМАЛЬНАЯ СВЁРТКА
-- И КВАДРАТИЧНЫЕ ФУНКЦИИ
--
-- МАТЕМАТИКА. Преобразование Лежандра (выпукло-сопряжённая функция)
-- f : ℝ → ℝ задано в legendre_transform.lean:
--
--     (L f)(y) = sup_x (y·x − f x).
--
-- Здесь развиваются четыре сюжета.
--   §1 Би-сопряжённая L (L f) — слабая теорема Фенхеля–Моро: точечный ключ
--      y·x − (L f)(y) ≤ f x (перегруппировка le_ltransform), отсюда L (L f) ≤ f
--      (при конечности супремумов), тождество L (L (x²/2)) = x²/2,
--      самодвойственный случай и контрпример, показывающий необходимость
--      гипотез о конечности.
--   §2 Минимальная (инфимальная) свёртка (f □ g)(x) = inf_z (f z + g (x−z)):
--      коммутативность, оценка значением в точке и субаддитивность
--      сопряжения L (f □ g) ≤ L f + L g. Ключевое тождество:
--      y·x − (f z + g (x−z)) = (z·y − f z) + ((x−z)·y − g (x−z)).
--   §3 Квадратичные: минимум свёртки двух квадратичных — снова квадратичная,
--      (sq a □ sq b)(x) = sq (a·b/(a+b)) (x), плюс согласованность с
--      сопряжением: L (sq a □ sq b) = L (sq a) + L (sq b).
--   §4 Равенство Фенхеля–Юнга: характеризация случаев равенства
--      y·x = f x + (L f)(y) (x максимизирует t ↦ y·t − f t).
--
-- КОНВЕНЦИЯ О sSup/sInf (как в legendre_transform.lean): в ℝ супремум
-- неограниченного сверху множества (и инфимум неограниченного снизу) равен
-- junk-значению 0, поэтому там, где это существенно, в формулировках стоят
-- гипотезы BddAbove/BddBelow. Лемма biconj_le_fails показывает, что без
-- гипотезы BddAbove утверждение L (L f) ≤ f неверно.
-- ============================================================

namespace LegendreMoreau

open LegendreTransform
open LegendreQuadratic

noncomputable section

-- ============================================================
-- §1. Би-сопряжённая функция (слабая теорема Фенхеля–Моро)
-- ============================================================

/-- Точечный ключ би-сопряжённости: `y·x − (L f)(y) ≤ f x` — прямая
перегруппировка `le_ltransform` (`y·x − f x ≤ (L f)(y)`). -/
theorem sub_ltransform_le {f : ℝ → ℝ} {y : ℝ}
    (h : BddAbove (Set.range fun x => y * x - f x)) (x : ℝ) :
    y * x - ltransform f y ≤ f x := by
  have h1 : y * x - f x ≤ ltransform f y := le_ltransform h x
  linarith

/-- Характеризация значения сопряжённой: `(L f)(y) ≤ a` равносильно тому, что
все значения `y·x − f x` не превосходят `a` (обратная импликация — это
`ltransform_le`; для прямой нужна ограниченность сверху). -/
theorem ltransform_le_iff {f : ℝ → ℝ} {y a : ℝ}
    (h : BddAbove (Set.range fun x => y * x - f x)) :
    ltransform f y ≤ a ↔ ∀ x, y * x - f x ≤ a :=
  ⟨fun hle x => le_trans (le_ltransform h x) hle, ltransform_le⟩

/-- Слабая теорема Фенхеля–Моро: `L (L f) ≤ f` при условии, что все супремумы
`sup_x (y·x − f x)` конечны. Без гипотезы `BddAbove` утверждение неверно из-за
junk-значения `sSup` неограниченного множества — см. `biconj_le_fails`. -/
theorem biconj_le (f : ℝ → ℝ)
    (h : ∀ y, BddAbove (Set.range fun x => y * x - f x)) (x : ℝ) :
    ltransform (ltransform f) x ≤ f x := by
  refine ltransform_le (fun y => ?_)
  have hcomm : x * y = y * x := by ring
  have h1 : y * x - f x ≤ ltransform f y := le_ltransform (h y) x
  linarith

/-- Множество значений `t ↦ y·t − t²/2` ограничено сверху (полный квадрат:
`y·t − t²/2 = y²/2 − (t−y)²/2`). -/
theorem bddAbove_sub_sq_half (y : ℝ) :
    BddAbove (Set.range fun t : ℝ => y * t - t ^ 2 / 2) := by
  refine ⟨y ^ 2 / 2, ?_⟩
  rintro s ⟨t, rfl⟩
  nlinarith [sq_nonneg (t - y)]

/-- Множество значений `t ↦ y·t − a·t²/2` ограничено сверху при `a > 0`. -/
theorem bddAbove_sq_sub (a : ℝ) (ha : 0 < a) (y : ℝ) :
    BddAbove (Set.range fun t : ℝ => y * t - a / 2 * t ^ 2) := by
  refine ⟨y ^ 2 / (2 * a), ?_⟩
  rintro s ⟨t, rfl⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a)]
  nlinarith [sq_nonneg (y - a * t)]

/-- Витрина: би-сопряжённая к x²/2 в точке 3 не превосходит 9/2. -/
theorem biconj_le_sq_half_at_three :
    ltransform (ltransform (fun x : ℝ => x ^ 2 / 2)) 3 ≤ 9 / 2 := by
  have h : ltransform (ltransform (fun x : ℝ => x ^ 2 / 2)) 3 ≤ (3 : ℝ) ^ 2 / 2 :=
    biconj_le (fun x : ℝ => x ^ 2 / 2) bddAbove_sub_sq_half 3
  norm_num at h
  exact h

/-- ⭐ Би-сопряжённая к x²/2 совпадает с x²/2 (двойное применение
`ltransform_sq_half`). -/
theorem biconj_sq_half :
    ltransform (ltransform (fun x : ℝ => x ^ 2 / 2)) = fun x => x ^ 2 / 2 := by
  have h : ltransform (fun x : ℝ => x ^ 2 / 2) = fun y => y ^ 2 / 2 :=
    funext fun y => ltransform_sq_half y
  rw [h]
  exact funext fun x => ltransform_sq_half x

/-- Самодвойственный случай: если `L f = f`, то `L (L f) = f`. -/
theorem biconj_eq_of_selfdual {f : ℝ → ℝ} (h : ltransform f = f) :
    ltransform (ltransform f) = f := by
  rw [h, h]

-- ------------------------------------------------------------
-- §1e. Контрпример: без гипотезы BddAbove теорема biconj_le ложна
-- ------------------------------------------------------------

/-- Для любого `M` найдётся `t` с `M ≤ y·t + t²` (квадратичный член
доминирует; при `M ≥ 0` годится `t = max (|y| + M + 1) 0`). -/
theorem exists_le_sq_add (y M : ℝ) : ∃ t : ℝ, M ≤ y * t + t ^ 2 := by
  by_cases hM : 0 ≤ M
  · refine ⟨max (|y| + M + 1) 0, ?_⟩
    have hT0 : (0 : ℝ) ≤ max (|y| + M + 1) 0 := le_max_right _ _
    have hT2 : |y| + M + 1 ≤ max (|y| + M + 1) 0 := le_max_left _ _
    have hT1 : (1 : ℝ) ≤ max (|y| + M + 1) 0 := by linarith [abs_nonneg y]
    have hT3 : (0 : ℝ) ≤ M + 1 := by linarith
    have hT4 : M + 1 ≤ max (|y| + M + 1) 0 - |y| := by linarith
    have hstep : M + 1 ≤ max (|y| + M + 1) 0 * (max (|y| + M + 1) 0 - |y|) := by
      have h1 : M + 1 ≤ max (|y| + M + 1) 0 * (M + 1) := by
        calc M + 1 = (M + 1) * 1 := by ring
          _ ≤ (M + 1) * max (|y| + M + 1) 0 := mul_le_mul_of_nonneg_left hT1 hT3
          _ = max (|y| + M + 1) 0 * (M + 1) := by ring
      have h2 : max (|y| + M + 1) 0 * (M + 1)
          ≤ max (|y| + M + 1) 0 * (max (|y| + M + 1) 0 - |y|) :=
        mul_le_mul_of_nonneg_left hT4 hT0
      linarith
    have hneg : -|y| * max (|y| + M + 1) 0 ≤ y * max (|y| + M + 1) 0 :=
      mul_le_mul_of_nonneg_right (neg_abs_le y) hT0
    have hmul : max (|y| + M + 1) 0 * (max (|y| + M + 1) 0 - |y|)
        ≤ y * max (|y| + M + 1) 0 + max (|y| + M + 1) 0 ^ 2 := by
      nlinarith [hneg]
    linarith
  · have hM' : M < 0 := not_le.mp hM
    exact ⟨0, by nlinarith⟩

/-- Множество `{y·t + t²}` не ограничено сверху. -/
theorem not_bddAbove_sq_add (y : ℝ) :
    ¬ BddAbove (Set.range fun t : ℝ => y * t + t ^ 2) := by
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := exists_le_sq_add y (B + 1)
  have h := hB (Set.mem_range_self t)
  linarith

/-- Сопряжённая к нулевой функции тождественно равна нулю (при y ≠ 0 множество
значений `y·z` не ограничено сверху, и `sSup` даёт junk-значение 0). -/
theorem ltransform_zero (y : ℝ) : ltransform (fun _ : ℝ => (0 : ℝ)) y = 0 := by
  by_cases hy : y = 0
  · have hset : Set.range (fun z : ℝ => y * z - (fun _ : ℝ => (0 : ℝ)) z) = {0} := by
      ext t
      constructor
      · rintro ⟨z, rfl⟩
        simp [hy]
      · rintro rfl
        exact ⟨0, by simp [hy]⟩
    rw [ltransform, hset, csSup_singleton]
  · have hnot : ¬ BddAbove (Set.range (fun z : ℝ => y * z - (fun _ : ℝ => (0 : ℝ)) z)) := by
      rintro ⟨B, hB⟩
      rcases lt_or_gt_of_ne hy with hneg | hpos
      · have hmem := hB (Set.mem_range_self (B / y - 1))
        simp only at hmem
        have hval : y * (B / y - 1) = B - y := by
          rw [mul_sub, mul_div_cancel₀ B hy, mul_one]
        rw [hval] at hmem
        linarith
      · have hmem := hB (Set.mem_range_self (B / y + 1))
        simp only at hmem
        have hval : y * (B / y + 1) = B + y := by
          rw [mul_add, mul_div_cancel₀ B hy, mul_one]
        rw [hval] at hmem
        linarith
    rw [ltransform, csSup_of_not_bddAbove hnot]
    simp

/-- Сопряжённая к `−x²` тождественно равна нулю (супремумы `sup_z (y·z + z²)`
неограничены, junk-значение 0). -/
theorem ltransform_neg_sq (y : ℝ) :
    ltransform (fun x : ℝ => -(x ^ 2)) y = 0 := by
  have hfun : (fun x : ℝ => y * x - -(x ^ 2)) = fun x : ℝ => y * x + x ^ 2 := by
    funext x
    ring
  have hnot : ¬ BddAbove (Set.range (fun x : ℝ => y * x - -(x ^ 2))) := by
    rw [hfun]
    exact not_bddAbove_sq_add y
  rw [ltransform, csSup_of_not_bddAbove hnot]
  simp

/-- ⚠️ Контрпример: без гипотезы `BddAbove` теорема `biconj_le` ложна.
Для `f(x) = −x²` имеем `(L (L f))(5) = 0 > −25 = f(5)`. -/
theorem biconj_le_fails :
    (fun x : ℝ => -(x ^ 2)) 5 < ltransform (ltransform (fun x : ℝ => -(x ^ 2))) 5 := by
  have hone : ltransform (fun x : ℝ => -(x ^ 2)) = fun _ : ℝ => (0 : ℝ) :=
    funext fun y => ltransform_neg_sq y
  rw [hone, ltransform_zero 5]
  have h : (fun x : ℝ => -(x ^ 2)) 5 = -25 := by norm_num
  rw [h]
  norm_num

-- ============================================================
-- §2. Минимальная (инфимальная) свёртка
-- ============================================================

/-- Минимальная свёртка: `(f □ g)(x) = inf_z (f z + g (x − z))`. -/
noncomputable def minConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range fun z => f z + g (x - z))

/-- Оценка: значение свёртки не превосходит значения подынтегрального выражения
в любой точке (нужна ограниченность снизу). -/
theorem minConv_le {f g : ℝ → ℝ} {x : ℝ}
    (h : BddBelow (Set.range fun z => f z + g (x - z))) (z : ℝ) :
    minConv f g x ≤ f z + g (x - z) :=
  csInf_le h (Set.mem_range_self z)

/-- Достаточное условие нижней оценки свёртки: если `c` не превосходит всех
значений `f z + g (x − z)`, то `c ≤ (f □ g)(x)`. -/
theorem le_minConv {f g : ℝ → ℝ} {x c : ℝ} (h : ∀ z, c ≤ f z + g (x - z)) :
    c ≤ minConv f g x :=
  le_csInf (Set.range_nonempty _) (by rintro t ⟨z, rfl⟩; exact h z)

/-- Характеризация значения свёртки: `a ≤ (f □ g)(x) ↔ ∀ z, a ≤ f z + g (x−z)`. -/
theorem le_minConv_iff {f g : ℝ → ℝ} {x a : ℝ}
    (h : BddBelow (Set.range fun z => f z + g (x - z))) :
    a ≤ minConv f g x ↔ ∀ z, a ≤ f z + g (x - z) :=
  ⟨fun hle z => le_trans hle (minConv_le h z), fun hall => le_minConv hall⟩

/-- Минимальная свёртка коммутативна (замена переменной `z ↦ x − z`). -/
theorem minConv_comm (f g : ℝ → ℝ) (x : ℝ) : minConv f g x = minConv g f x := by
  have hset : Set.range (fun z : ℝ => f z + g (x - z))
      = Set.range (fun w : ℝ => g w + f (x - w)) := by
    ext t
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨x - z, ?_⟩
      change g (x - z) + f (x - (x - z)) = f z + g (x - z)
      rw [show x - (x - z) = z by ring]
      ring
    · rintro ⟨w, rfl⟩
      refine ⟨x - w, ?_⟩
      change f (x - w) + g (x - (x - w)) = g w + f (x - w)
      rw [show x - (x - w) = w by ring]
      ring
  unfold minConv
  rw [hset]

/-- ⭐ Субаддитивность сопряжения относительно минимальной свёртки:
`L (f □ g) ≤ L f + L g`. Ключ — тождество
`y·x − (f z + g (x−z)) = (z·y − f z) + ((x−z)·y − g (x−z))`. -/
theorem ltransform_minConv_le {f g : ℝ → ℝ} {y : ℝ}
    (hf : BddAbove (Set.range fun z => y * z - f z))
    (hg : BddAbove (Set.range fun z => y * z - g z)) :
    ltransform (minConv f g) y ≤ ltransform f y + ltransform g y := by
  refine ltransform_le (fun x => ?_)
  have hlow : x * y - ltransform f y - ltransform g y ≤ minConv f g x := by
    refine le_minConv (fun z => ?_)
    have h1 : y * z - f z ≤ ltransform f y := le_ltransform hf z
    have h2 : y * (x - z) - g (x - z) ≤ ltransform g y := le_ltransform hg (x - z)
    have hsum : y * z + y * (x - z) = x * y := by ring
    linarith
  have hcomm : y * x = x * y := by ring
  linarith

-- ============================================================
-- §3. Квадратичные функции
-- ============================================================

/-- Квадратичная функция с «половинным» коэффициентом: `sq a x = a/2 · x²`. -/
def sq (a : ℝ) : ℝ → ℝ := fun x => a / 2 * x ^ 2

/-- Полный квадрат для свёртки двух квадратичных: при `a, b > 0`
`a/2·z² + b/2·(x−z)² = (a·b/(a+b))/2·x² + (a+b)/2·(z − b·x/(a+b))²`
(вершина — в точке `z = b·x/(a+b)`). -/
theorem minConv_sq_complete_square (a b x z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    sq a z + sq b (x - z)
      = sq (a * b / (a + b)) x + (a + b) / 2 * (z - b * x / (a + b)) ^ 2 := by
  have ha' : a ≠ 0 := ne_of_gt ha
  have hb' : b ≠ 0 := ne_of_gt hb
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  simp only [sq]
  field_simp
  ring

/-- ⭐ Минимум свёртки двух квадратичных — снова квадратичная:
`(sq a □ sq b)(x) = sq (a·b/(a+b)) x` при `a, b > 0`; минимум достигается
в `z = b·x/(a+b)`. Нижняя оценка — алгебраическая (полный квадрат),
достижение — подстановкой. -/
theorem minConv_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    minConv (sq a) (sq b) x = sq (a * b / (a + b)) x := by
  have hbdd : BddBelow (Set.range fun z => sq a z + sq b (x - z)) := by
    refine ⟨0, ?_⟩
    rintro t ⟨z, rfl⟩
    have h1 : 0 ≤ sq a z := by
      have h : 0 ≤ a / 2 := by linarith
      simpa only [sq] using mul_nonneg h (sq_nonneg z)
    have h2 : 0 ≤ sq b (x - z) := by
      have h : 0 ≤ b / 2 := by linarith
      simpa only [sq] using mul_nonneg h (sq_nonneg (x - z))
    linarith
  refine le_antisymm ?_ ?_
  · have h := minConv_le hbdd (b * x / (a + b))
    rw [minConv_sq_complete_square a b x (b * x / (a + b)) ha hb] at h
    have hz : (b * x / (a + b) - b * x / (a + b)) ^ 2 = 0 := by ring
    rw [hz, mul_zero, add_zero] at h
    exact h
  · refine le_minConv (fun z => ?_)
    have hcs := minConv_sq_complete_square a b x z ha hb
    have hsq : 0 ≤ (a + b) / 2 * (z - b * x / (a + b)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- Сопряжённая к `sq a` при `a > 0`: `L (sq a) = y ↦ y²/(2a)` — случай `b = 0`
в `ltransform_sq_affine` из legendre_quadratic.lean. -/
theorem ltransform_sq (a : ℝ) (ha : 0 < a) :
    ltransform (sq a) = fun y => y ^ 2 / (2 * a) := by
  have hfun : sq a = fun x : ℝ => a * x ^ 2 / 2 + 0 * x := by
    funext x
    simp only [sq]
    ring
  rw [hfun, ltransform_sq_affine a 0 ha]
  funext y
  ring

/-- ⭐ Согласованность сопряжения со свёрткой квадратичных:
`L (sq a □ sq b) = y ↦ y²/(2·(a·b/(a+b)))` при `a, b > 0`. -/
theorem ltransform_minConv_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ltransform (minConv (sq a) (sq b)) = fun y => y ^ 2 / (2 * (a * b / (a + b))) := by
  have hpos : 0 < a * b / (a + b) := div_pos (mul_pos ha hb) (add_pos ha hb)
  have hfun : minConv (sq a) (sq b) = sq (a * b / (a + b)) :=
    funext fun x => minConv_sq a b ha hb x
  rw [hfun]
  exact ltransform_sq (a * b / (a + b)) hpos

/-- Тождество «сложения обратных величин»:
`y²/(2a) + y²/(2b) = y²/(2·(a·b/(a+b)))` при `a, b > 0`. -/
theorem sq_div_add_sq_div (a b y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    y ^ 2 / (2 * a) + y ^ 2 / (2 * b) = y ^ 2 / (2 * (a * b / (a + b))) := by
  have ha' : a ≠ 0 := ne_of_gt ha
  have hb' : b ≠ 0 := ne_of_gt hb
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp
  ring

/-- ⭐ Равенство в субаддитивности для квадратичных (в отличие от общего случая,
здесь неравенство `ltransform_minConv_le` обращается в равенство):
`L (sq a □ sq b) y = L (sq a) y + L (sq b) y` при `a, b > 0`. -/
theorem ltransform_minConv_sq_eq_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    ltransform (minConv (sq a) (sq b)) y = ltransform (sq a) y + ltransform (sq b) y := by
  rw [ltransform_minConv_sq a b ha hb, ltransform_sq a ha, ltransform_sq b hb]
  exact (sq_div_add_sq_div a b y ha hb).symm

/-- Витрина: `(sq 1 □ sq 1)(2) = 1` (минимум в `z = 1`). -/
theorem minConv_sq_one_at_two : minConv (sq 1) (sq 1) 2 = 1 := by
  rw [minConv_sq 1 1 (by norm_num) (by norm_num) 2]
  norm_num [sq]

/-- Витрина: `L (sq 1 □ sq 1)(3) = L(sq 1)(3) + L(sq 1)(3) = 9`. -/
theorem ltransform_minConv_sq_at_three :
    ltransform (minConv (sq 1) (sq 1)) 3 = 9 := by
  rw [ltransform_minConv_sq_eq_add 1 1 (by norm_num) (by norm_num) 3,
    ltransform_sq 1 (by norm_num)]
  norm_num

-- ============================================================
-- §4. Равенство Фенхеля–Юнга (характеризация)
-- ============================================================

/-- Равенство Фенхеля–Юнга: `y·x = f x + (L f)(y)` тогда и только тогда, когда
`x` максимизирует функцию `t ↦ y·t − f t` (при конечности супремума). -/
theorem fenchel_young_eq_iff {f : ℝ → ℝ} {y x : ℝ}
    (h : BddAbove (Set.range fun t => y * t - f t)) :
    y * x = f x + ltransform f y ↔ ∀ t, y * t - f t ≤ y * x - f x := by
  constructor
  · intro heq t
    have h1 : y * t - f t ≤ ltransform f y := le_ltransform h t
    linarith
  · intro hmax
    have h1 : ltransform f y ≤ y * x - f x := ltransform_le hmax
    have h2 : y * x ≤ f x + ltransform f y := fenchel_young h x
    linarith

/-- Витрина: для `sq a` равенство Фенхеля–Юнга достигается в точке `x = y/a`
(точке максимума `t ↦ y·t − a·t²/2`). -/
theorem fenchel_young_eq_sq (a y : ℝ) (ha : 0 < a) :
    y * (y / a) = sq a (y / a) + ltransform (sq a) y := by
  have ha' : a ≠ 0 := ne_of_gt ha
  rw [ltransform_sq a ha]
  simp only [sq]
  field_simp
  ring

end

end LegendreMoreau
