import Mathlib
import legendre_transform

-- ============================================================
-- legendre_fenchel.lean — ФЕНХЕЛЬ–МОРО И ИНФИМАЛЬНАЯ СВЁРТКА
-- (продолжение legendre_transform.lean)
--
-- МАТЕМАТИКА. Преобразование Лежандра (выпукло-сопряжённая функция)
-- f : ℝ → ℝ задано в legendre_transform.lean:
--
--     (L f)(y) = sup_x (y·x − f x).
--
-- Здесь доказаны два классических сюжета выпуклого анализа.
--
--   §1 Фенхель–Моро (слабая форма): L (L f) ≤ f, если все супремумы
--      sup_x (y·x − f x) конечны. Доказательство: для каждого y имеем
--      y·x − f x ≤ (L f)(y) (le_ltransform), т.е. y·x − (L f)(y) ≤ f x;
--      остаётся взять sup по y (ltransform_le). Следствия: би-сопряжённая
--      к x²/2 снова равна x²/2 (L (L (x²/2)) = x²/2) и числовые витрины.
--
--   §2 Инфимальная (минковская) свёртка:
--
--          (f □ g)(x) = inf_z ( f z + g (x − z) ).
--
--      Общие свойства: оценка значением в точке, монотонность по паре
--      функций, константный случай. Витрина: (x²/2 □ x²/2)(0) = 0.
--      Главная теорема — субаддитивность сопряжённой:
--      L (f □ g) ≤ L f + L g (двойное применение le_ltransform к тождеству
--      y·x − (f z + g (x−z)) = (y·z − f z) + (y·(x−z) − g (x−z))).
--
-- КОНВЕНЦИЯ О sSup/sInf (ср. legendre_transform.lean): в ℝ супремум
-- неограниченного сверху множества (и инфимум неограниченного снизу) равен
-- junk-значению 0, поэтому ключевые утверждения снабжены гипотезами
-- BddAbove/BddBelow.
--
-- Все утверждения доказаны полностью; файл machine-checked (rc=0).
-- ============================================================

namespace LegendreFenchel

open LegendreTransform

noncomputable section

-- ============================================================
-- §1. Фенхель–Моро: сопряжённая к сопряжённой
-- ============================================================

/-- Множество значений `t ↦ y·t − t²/2` ограничено сверху. Полный квадрат:
`y·t − t²/2 = y²/2 − (t−y)²/2 ≤ y²/2`. -/
theorem bddAbove_sub_sq_half (y : ℝ) :
    BddAbove (Set.range fun t : ℝ => y * t - t ^ 2 / 2) := by
  refine ⟨y ^ 2 / 2, ?_⟩
  rintro w ⟨t, rfl⟩
  nlinarith [sq_nonneg (t - y)]

/-- ⭐ Слабая теорема Фенхеля–Моро: `(L (L f))(x) ≤ f x`, если все
супремумы `sup_x (y·x − f x)` конечны (гипотеза `BddAbove` для каждого y).
Ключ: `y·x − f x ≤ (L f)(y)` (le_ltransform), откуда `x·y − (L f)(y) ≤ f x`;
затем `ltransform_le` берёт супремум по y. -/
theorem fenchel_moreau_le (f : ℝ → ℝ)
    (hy : ∀ y, BddAbove (Set.range fun z => y * z - f z)) (x : ℝ) :
    ltransform (ltransform f) x ≤ f x := by
  refine ltransform_le (fun y => ?_)
  have h1 : y * x - f x ≤ ltransform f y := le_ltransform (hy y) x
  have h2 : x * y = y * x := by ring
  rw [h2]
  linarith

/-- ⭐ Би-сопряжённая к x²/2 равна x²/2 (двойное применение
`ltransform_sq_half`). -/
theorem biconj_sq_half :
    ltransform (ltransform (fun x : ℝ => x ^ 2 / 2)) = fun x => x ^ 2 / 2 := by
  have hfun : ltransform (fun x : ℝ => x ^ 2 / 2) = fun y => y ^ 2 / 2 :=
    funext fun y => ltransform_sq_half y
  rw [hfun]
  exact funext fun x => ltransform_sq_half x

/-- Числовая витрина: `(L (L (x²/2)))(3) = 9/2`. -/
theorem fenchel_moreau_sq_half_val :
    ltransform (ltransform (fun x : ℝ => x ^ 2 / 2)) 3 = 9 / 2 := by
  rw [biconj_sq_half]
  norm_num

/-- Витрина — инстанс общей теоремы `fenchel_moreau_le` для f = x²/2
в точке 3; BddAbove-свидетель зафиксирован явно (`bddAbove_sub_sq_half`). -/
theorem fenchel_moreau_sq_half_le :
    ltransform (ltransform (fun x : ℝ => x ^ 2 / 2)) 3 ≤ 9 / 2 := by
  have h : ltransform (ltransform (fun x : ℝ => x ^ 2 / 2)) 3
      ≤ (fun x : ℝ => x ^ 2 / 2) 3 :=
    fenchel_moreau_le (fun x : ℝ => x ^ 2 / 2) bddAbove_sub_sq_half 3
  norm_num at h
  exact h

-- ============================================================
-- §2. Инфимальная свёртка
-- ============================================================

/-- Инфимальная (минковская) свёртка:
`(f □ g)(x) = inf_z (f z + g (x − z))`. -/
noncomputable def infConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range fun z => f z + g (x - z))

/-- Оценка: значение свёртки не превосходит значения `f z + g (x − z)`
в любой точке z (нужна ограниченность снизу). -/
theorem infConv_le {f g : ℝ → ℝ} {x : ℝ}
    (h : BddBelow (Set.range fun z => f z + g (x - z))) (z : ℝ) :
    infConv f g x ≤ f z + g (x - z) :=
  csInf_le h (Set.mem_range_self z)

/-- Достаточное условие нижней оценки: если `c ≤ f z + g (x − z)` при всех z,
то `c ≤ (f □ g)(x)`. -/
theorem le_infConv {f g : ℝ → ℝ} {x c : ℝ} (h : ∀ z, c ≤ f z + g (x - z)) :
    c ≤ infConv f g x :=
  le_csInf (Set.range_nonempty _) (by rintro t ⟨z, rfl⟩; exact h z)

/-- Монотонность свёртки по паре функций: из `f₁ ≤ f₂` и `g₁ ≤ g₂` следует
`(f₁ □ g₁) ≤ (f₂ □ g₂)`. -/
theorem infConv_mono {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf : ∀ x, f₁ x ≤ f₂ x)
    (hg : ∀ x, g₁ x ≤ g₂ x) {x : ℝ}
    (h : BddBelow (Set.range fun z => f₁ z + g₁ (x - z))) :
    infConv f₁ g₁ x ≤ infConv f₂ g₂ x := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro t ⟨z, rfl⟩
  have h1 : infConv f₁ g₁ x ≤ f₁ z + g₁ (x - z) := infConv_le h z
  have h2 : f₁ z + g₁ (x - z) ≤ f₂ z + g₂ (x - z) :=
    add_le_add (hf z) (hg (x - z))
  linarith

/-- Константный случай: свёртка постоянных функций `c` и `d` равна `c + d`
(множество значений одноэлементно). -/
theorem infConv_const (c d x : ℝ) :
    infConv (fun _ : ℝ => c) (fun _ : ℝ => d) x = c + d := by
  have hset : Set.range (fun z : ℝ => (fun _ : ℝ => c) z + (fun _ : ℝ => d) (x - z))
      = {c + d} := by
    ext t
    constructor
    · rintro ⟨z, rfl⟩
      exact Set.mem_singleton_iff.mpr rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  unfold infConv
  rw [hset, csInf_singleton]

/-- Нулевая витрина: свёртка двух нулевых функций тождественно равна нулю. -/
theorem infConv_zero (x : ℝ) :
    infConv (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => 0) x = 0 := by
  simpa using infConv_const 0 0 x

/-- Витрина: `(x²/2 □ x²/2)(0) = 0`. Верхняя оценка — подстановкой z = 0
(оба слагаемых равны нулю); нижняя — все значения `z²/2 + (0−z)²/2 = z²`
неотрицательны (le_csInf). -/
theorem infConv_sq_half_at_zero :
    infConv (fun x : ℝ => x ^ 2 / 2) (fun x : ℝ => x ^ 2 / 2) 0 = 0 := by
  have hbdd : BddBelow (Set.range fun z : ℝ => z ^ 2 / 2 + (0 - z) ^ 2 / 2) := by
    refine ⟨0, ?_⟩
    rintro t ⟨z, rfl⟩
    nlinarith [sq_nonneg z]
  refine le_antisymm ?_ ?_
  · have h := infConv_le (f := fun x : ℝ => x ^ 2 / 2)
        (g := fun x : ℝ => x ^ 2 / 2) (x := 0) hbdd (0 : ℝ)
    norm_num at h
    exact h
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro t ⟨z, rfl⟩
    nlinarith [sq_nonneg z]

/-- Ключевое тождество перегруппировки слагаемых:
`y·x − (f z + g (x−z)) = (y·z − f z) + (y·(x−z) − g (x−z))`. -/
theorem sub_add_sub_eq (f g : ℝ → ℝ) (y x z : ℝ) :
    y * x - (f z + g (x - z)) = (y * z - f z) + (y * (x - z) - g (x - z)) := by
  ring

/-- ⭐ ГЛАВНАЯ ТЕОРЕМА: субаддитивность сопряжения относительно инфимальной
свёртки: `L (f □ g) ≤ L f + L g`, если супремумы для f и g конечны.
Ключ: `y·x − (L f)(y) − (L g)(y) ≤ f z + g (x−z)` при всех z
(двойное применение `le_ltransform`), затем `le_csInf` и `ltransform_le`. -/
theorem ltransform_infConv_le {f g : ℝ → ℝ} {y : ℝ}
    (hyf : BddAbove (Set.range fun z => y * z - f z))
    (hyg : BddAbove (Set.range fun z => y * z - g z)) :
    ltransform (infConv f g) y ≤ ltransform f y + ltransform g y := by
  refine ltransform_le (fun x => ?_)
  have hkey : ∀ z, y * x - (ltransform f y + ltransform g y) ≤ f z + g (x - z) := by
    intro z
    have h1 : y * z - f z ≤ ltransform f y := le_ltransform hyf z
    have h2 : y * (x - z) - g (x - z) ≤ ltransform g y := le_ltransform hyg (x - z)
    have hsum : y * z + y * (x - z) = y * x := by ring
    linarith
  have hlow : y * x - (ltransform f y + ltransform g y) ≤ infConv f g x :=
    le_csInf (Set.range_nonempty _) (by rintro t ⟨z, rfl⟩; exact hkey z)
  linarith

/-- Функция `x ↦ x²/2` — самосопряжённый образец (L (x²/2) = y²/2). -/
def sqHalf : ℝ → ℝ := fun x => x ^ 2 / 2

/-- Множество значений `z ↦ y·z − sqHalf z` ограничено сверху
(частный случай `bddAbove_sub_sq_half`). -/
theorem bddAbove_sub_sqHalf (y : ℝ) :
    BddAbove (Set.range fun z : ℝ => y * z - sqHalf z) :=
  bddAbove_sub_sq_half y

/-- Витрина — инстанс главной теоремы при f = g = x²/2, y = 2:
`L (x²/2 □ x²/2)(2) ≤ (L x²/2)(2) + (L x²/2)(2) = 4`. -/
theorem ltransform_infConv_sqHalf_at_two :
    ltransform (infConv sqHalf sqHalf) 2 ≤ 4 := by
  have h := ltransform_infConv_le (f := sqHalf) (g := sqHalf) (y := 2)
    (bddAbove_sub_sqHalf 2) (bddAbove_sub_sqHalf 2)
  have h2 : ltransform sqHalf 2 = 2 ^ 2 / 2 := by
    unfold sqHalf
    exact ltransform_sq_half 2
  linarith

end

end LegendreFenchel
