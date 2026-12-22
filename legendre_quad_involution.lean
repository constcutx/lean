import Mathlib
import legendre_transform
import legendre_quadratic
import legendre_extra

-- ============================================================
-- legendre_quad_involution.lean — ИНВОЛЮЦИЯ ЛЕЖАНДРА
-- НА КВАДРАТИЧНОМ СЕМЕЙСТВЕ
-- (продолжение Legendre-семейства волн 56–59)
--
-- МАТЕМАТИКА. Пусть (L f)(y) = sup_x (y·x − f x) — преобразование Лежандра
-- (выпукло-сопряжённая функция), см. legendre_transform.lean (волна 56).
-- В legendre_quadratic.lean доказано первое сопряжение квадратичного
-- семейства: для a > 0
--
--     f(x) = a·x²/2 + b·x   ⟹   (L f)(y) = (y − b)²/(2a).
--
-- Здесь доказано ВТОРОЕ сопряжение — семейство замыкается в цикл длины 2:
--
--     g(y) = (y − b)²/(2a)   ⟹   (L g)(z) = a·z²/2 + b·z,   то есть L(L f) = f.
--
-- Ключевое тождество (выделение полного квадрата по y):
--
--     z·y − (y − b)²/(2a) = (a·z²/2 + b·z) − (y − (b + a·z))²/(2a),
--
-- sup достигается в вершине параболы y = b + a·z. При a = 1, b = 0 получаем
-- L(L(x²/2)) = x²/2 — согласованность с волной 57
-- (LegendreExtra.ltransform_sq_half_involution).
--
-- ВТОРОЙ ПУТЬ (мост-согласованность, §4). Тот же ответ для L(a·x²/2 + b·x)
-- выведен независимо, через композиционные правила:
--   * ltransform_smul      — масштаб значения и аргумента;
--   * ltransform_comp_mul  — масштаб аргумента;
--   * ltransform_sub_const — сдвиг значения;
--   * ltransform_comp_add  — сдвиг аргумента (новое правило, добавленное
--     здесь: в legendre_transform.lean его не было; замена x = u − c);
--   * wave56-лемма ltransform_sq_half.
-- Совпадение с ltransform_sq_affine — перекрёстная проверка двух независимых
-- выводов одной и той же формулы. Замечание: у ltransform_sub_const
-- и ltransform_comp_add (в отличие от smul/comp_mul) обязательна гипотеза
-- BddAbove — при неограниченном множестве значений обе части совпали бы
-- с junk-значением sSup ∅ = 0 и формула сломалась бы.
--
-- СОДЕРЖАНИЕ (§1–§5):
--   §1  def gQuad и тождество полного квадрата gQuad_complete_square
--   §2  ⭐ ltransform_gQuad — вторая сопряжённая
--   §3  ⭐⭐ ltransform_involution_gQuad (+ точечная форма) — инволюция
--   §4  Мост через композиционные правила: ltransform_comp_add,
--       ltransform_sq, ltransform_sq_shift, ltransform_sq_half_add_linear,
--       lq_via_rules
--   §5  Числовые витрины и согласованность с волнами 56–57
--
-- Все утверждения доказаны полностью (0 sorry/axiom/admit), файл
-- machine-checked (rc=0).
-- ============================================================

namespace LegendreQuadInv

noncomputable section

open LegendreTransform LegendreQuadratic

-- ============================================================
-- §1. Квадратичное семейство и тождество полного квадрата
-- ============================================================

/-- `gQuad a b y = (y − b)² / (2a)` — парабола с вершиной в y = b. При a > 0
это в точности первая сопряжённая к `x ↦ a·x²/2 + b·x` (ср.
LegendreQuadratic.ltransform_sq_affine); здесь она выступает аргументом
второго сопряжения. -/
def gQuad (a b : ℝ) : ℝ → ℝ := fun y => (y - b) ^ 2 / (2 * a)

/-- Тождество полного квадрата для второго сопряжения: при a > 0
`z·y − (y − b)²/(2a) = (a·z²/2 + b·z) − (y − (b + a·z))²/(2a)`.
Вершина параболы по y — в точке y = b + a·z (там достигается sup). -/
theorem gQuad_complete_square (a b z y : ℝ) (ha : 0 < a) :
    z * y - (y - b) ^ 2 / (2 * a)
      = (a * z ^ 2 / 2 + b * z) - (y - (b + a * z)) ^ 2 / (2 * a) := by
  have ha' : a ≠ 0 := ne_of_gt ha
  field_simp
  ring

-- ============================================================
-- §2. Вторая сопряжённая: L(gQuad a b) = a·z²/2 + b·z
-- ============================================================

/-- ⭐ Вторая сопряжённая: `L (gQuad a b) z = a·z²/2 + b·z` при a > 0.
Доказательство — критерий точной верхней грани
csSup_eq_of_forall_le_of_forall_lt_exists_gt и полный квадрат
gQuad_complete_square; максимум достигается при y = b + a·z. -/
theorem ltransform_gQuad (a b z : ℝ) (ha : 0 < a) :
    ltransform (gQuad a b) z = a * z ^ 2 / 2 + b * z := by
  show sSup (Set.range (fun y : ℝ => z * y - (y - b) ^ 2 / (2 * a)))
      = a * z ^ 2 / 2 + b * z
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨z * 0 - (0 - b) ^ 2 / (2 * a), Set.mem_range_self 0⟩
  · rintro t ⟨y, rfl⟩
    change z * y - (y - b) ^ 2 / (2 * a) ≤ a * z ^ 2 / 2 + b * z
    rw [gQuad_complete_square a b z y ha]
    have hsq : 0 ≤ (y - (b + a * z)) ^ 2 / (2 * a) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  · intro w hw
    refine ⟨z * (b + a * z) - (b + a * z - b) ^ 2 / (2 * a),
      Set.mem_range_self _, ?_⟩
    change w < z * (b + a * z) - (b + a * z - b) ^ 2 / (2 * a)
    rw [gQuad_complete_square a b z (b + a * z) ha]
    have hzero : (b + a * z - (b + a * z)) ^ 2 / (2 * a) = 0 := by ring
    rw [hzero, sub_zero]
    exact hw

-- ============================================================
-- §3. Инволюция: L(L (a·x²/2 + b·x)) = a·x²/2 + b·x
-- ============================================================

/-- ⭐⭐ Инволютивность на квадратичном семействе: `L (L f) = f` для
`f(x) = a·x²/2 + b·x`, a > 0. Первое сопряжение — LegendreQuadratic.
ltransform_sq_affine (legendre_quadratic.lean), второе — ltransform_gQuad (§2).
По образцу волны 57 (LegendreExtra.ltransform_sq_half_involution). -/
theorem ltransform_involution_gQuad (a b : ℝ) (ha : 0 < a) :
    ltransform (ltransform (fun x => a * x ^ 2 / 2 + b * x))
      = fun x => a * x ^ 2 / 2 + b * x := by
  have h1 : ltransform (fun x => a * x ^ 2 / 2 + b * x) = gQuad a b :=
    ltransform_sq_affine a b ha
  rw [h1]
  funext z
  exact ltransform_gQuad a b z ha

/-- Точечная форма инволюции: `(L (L f)) z = f z`. -/
theorem ltransform_involution_gQuad_at (a b z : ℝ) (ha : 0 < a) :
    ltransform (ltransform (fun x => a * x ^ 2 / 2 + b * x)) z
      = a * z ^ 2 / 2 + b * z :=
  congrFun (ltransform_involution_gQuad a b ha) z

-- ============================================================
-- §4. Мост через композиционные правила (второй путь)
-- ============================================================

/-- Вспомогательное: сдвиг аргумента на константу переводит ограниченное
сверху множество значений `y·u − f u` в ограниченное сверху. -/
private theorem bddAbove_range_comp_add {f : ℝ → ℝ} {y c : ℝ}
    (h : BddAbove (Set.range (fun u => y * u - f u))) :
    BddAbove (Set.range (fun x => y * x - f (x + c))) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B - y * c, ?_⟩
  rintro t ⟨x, rfl⟩
  have h1 : y * (x + c) - f (x + c) ≤ B := hB (Set.mem_range_self (x + c))
  have h2 : y * x - f (x + c) = (y * (x + c) - f (x + c)) - y * c := by ring
  linarith

/-- Верхняя оценка для правила сдвига аргумента. -/
private theorem ltransform_comp_add_le {f : ℝ → ℝ} {y c : ℝ}
    (h : BddAbove (Set.range (fun u => y * u - f u))) :
    ltransform (fun x => f (x + c)) y ≤ ltransform f y - y * c := by
  refine ltransform_le (fun x => ?_)
  show y * x - f (x + c) ≤ ltransform f y - y * c
  have h1 : y * (x + c) - f (x + c) ≤ ltransform f y := le_ltransform h (x + c)
  have h2 : y * x - f (x + c) = (y * (x + c) - f (x + c)) - y * c := by ring
  linarith

/-- Композиционное правило сдвига аргумента:
`L (x ↦ f (x + c))(y) = (L f)(y) − y·c` (при ограниченности множества
значений — иначе обе стороны искажены junk-значением sSup ∅ = 0).
Доказательство — замена переменной u = x + c: все значения сдвигаются
на −y·c. Правило дополняет тройку ltransform_smul / ltransform_sub_const /
ltransform_comp_mul из legendre_transform.lean. -/
theorem ltransform_comp_add {f : ℝ → ℝ} {y c : ℝ}
    (h : BddAbove (Set.range (fun u => y * u - f u))) :
    ltransform (fun x => f (x + c)) y = ltransform f y - y * c := by
  have hshift := bddAbove_range_comp_add (f := f) (y := y) (c := c) h
  refine le_antisymm (ltransform_comp_add_le h) ?_
  have h2 : ∀ x : ℝ, y * x - f x ≤ ltransform (fun x => f (x + c)) y + y * c := by
    intro x
    have h1 : y * (x - c) - f (x - c + c) ≤ ltransform (fun x => f (x + c)) y :=
      le_ltransform hshift (x - c)
    have hid : y * (x - c) - f (x - c + c) = y * x - f x - y * c := by
      rw [sub_add_cancel]
      ring
    linarith
  have h3 : ltransform f y ≤ ltransform (fun x => f (x + c)) y + y * c :=
    ltransform_le h2
  linarith

/-- Сопряжённая к квадрату: `L (x ↦ x²) y = y²/4`. Выводится из wave56-леммы
ltransform_sq_half положительным масштабированием (x² = 2·(x²/2)). -/
theorem ltransform_sq (y : ℝ) : ltransform (fun x => x ^ 2) y = y ^ 2 / 4 := by
  have h : (fun x : ℝ => (2 : ℝ) * (x ^ 2 / 2)) = fun x => x ^ 2 := by
    funext x
    ring
  have h2 : ltransform (fun x : ℝ => (2 : ℝ) * (x ^ 2 / 2)) y
      = 2 * ltransform (fun x : ℝ => x ^ 2 / 2) (y / 2) :=
    ltransform_smul (by norm_num : (0 : ℝ) < 2) (fun x : ℝ => x ^ 2 / 2) y
  rw [h] at h2
  rw [h2, ltransform_sq_half]
  ring

/-- Сопряжённая к сдвинутому квадрату: `L (u ↦ (u + b)²) y = y²/4 − y·b` —
комбинация правила сдвига ltransform_comp_add и ltransform_sq. -/
theorem ltransform_sq_shift (b y : ℝ) :
    ltransform (fun u => (u + b) ^ 2) y = y ^ 2 / 4 - y * b := by
  have hbdd : BddAbove (Set.range (fun u : ℝ => y * u - u ^ 2)) := by
    refine ⟨y ^ 2 / 4, ?_⟩
    rintro t ⟨u, rfl⟩
    nlinarith [sq_nonneg (u - y / 2)]
  have h : ltransform (fun u : ℝ => (u + b) ^ 2) y
      = ltransform (fun v : ℝ => v ^ 2) y - y * b :=
    ltransform_comp_add (f := fun v : ℝ => v ^ 2) (y := y) (c := b) hbdd
  rw [h, ltransform_sq y]

/-- Сопряжённая к параболе с линейным членом:
`L (u ↦ u²/2 + b·u) y = (y − b)²/2`. Выведена БЕЗ ltransform_sq_affine —
только композиционными правилами: полный квадрат, ltransform_sub_const,
ltransform_smul, ltransform_comp_add и wave56-лемма ltransform_sq_half. -/
theorem ltransform_sq_half_add_linear (b y : ℝ) :
    ltransform (fun u => u ^ 2 / 2 + b * u) y = (y - b) ^ 2 / 2 := by
  have hsplit : (fun u : ℝ => u ^ 2 / 2 + b * u)
      = fun u : ℝ => (1 / 2 : ℝ) * (u + b) ^ 2 - b ^ 2 / 2 := by
    funext u
    ring
  have hFbdd : BddAbove (Set.range (fun u : ℝ => y * u - (1 / 2 : ℝ) * (u + b) ^ 2)) := by
    refine ⟨y ^ 2 / 2 - y * b, ?_⟩
    rintro t ⟨u, rfl⟩
    change y * u - (1 / 2 : ℝ) * (u + b) ^ 2 ≤ y ^ 2 / 2 - y * b
    have hid : y * u - (1 / 2 : ℝ) * (u + b) ^ 2
        = y ^ 2 / 2 - y * b - (1 / 2 : ℝ) * (u - (y - b)) ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (u - (y - b))]
  calc ltransform (fun u : ℝ => u ^ 2 / 2 + b * u) y
      = ltransform (fun u : ℝ => (1 / 2 : ℝ) * (u + b) ^ 2 - b ^ 2 / 2) y := by
        rw [hsplit]
    _ = ltransform (fun u : ℝ => (1 / 2 : ℝ) * (u + b) ^ 2) y + b ^ 2 / 2 :=
        ltransform_sub_const (fun u : ℝ => (1 / 2 : ℝ) * (u + b) ^ 2) y (b ^ 2 / 2) hFbdd
    _ = (1 / 2 : ℝ) * ltransform (fun u : ℝ => (u + b) ^ 2) (y / (1 / 2 : ℝ))
          + b ^ 2 / 2 := by
        rw [ltransform_smul (by norm_num : (0 : ℝ) < 1 / 2)]
    _ = (1 / 2 : ℝ) * ((y / (1 / 2 : ℝ)) ^ 2 / 4 - (y / (1 / 2 : ℝ)) * b)
          + b ^ 2 / 2 := by
        rw [ltransform_sq_shift b (y / (1 / 2 : ℝ))]
    _ = (y - b) ^ 2 / 2 := by
        field_simp
        ring

/-- МОСТ-СОГЛАСОВАННОСТЬ: тот же ответ `L (a·x²/2 + b·x) = z ↦ (z − b)²/(2a)`
получен ВТОРЫМ (независимым) путём — через композиционные правила, без
ltransform_sq_affine. Схема (a>0, S(u) = u²/2 + b·u):
  1) Q = a⁻¹·(S ∘ (a·))                            [ltransform_smul + comp_mul]
  2) S(u) = (1/2)(u + b)² − b²/2                   [ltransform_sub_const]
  3) L((· + b)²)(w) = L(·²)(w) − w·b               [ltransform_comp_add]
  4) L(·²)(w) = w²/4                               [ltransform_sq]
  5) L(S)(y) = (y − b)²/2                          [сборка]
Отсюда L(Q)(z) = a⁻¹·(z − b)²/2 = (z − b)²/(2a). -/
theorem lq_via_rules (a b : ℝ) (ha : 0 < a) :
    ltransform (fun x => a * x ^ 2 / 2 + b * x) = fun z => (z - b) ^ 2 / (2 * a) := by
  funext z
  have ha' : a ≠ 0 := ne_of_gt ha
  have hinv : 0 < a⁻¹ := inv_pos.mpr ha
  have hQ : (fun x : ℝ => a * x ^ 2 / 2 + b * x)
      = fun x : ℝ => a⁻¹ * ((a * x) ^ 2 / 2 + b * (a * x)) := by
    funext x
    field_simp
  have hz : z / a⁻¹ / a = z := by
    field_simp
  have hcomp : ltransform (fun x : ℝ => (a * x) ^ 2 / 2 + b * (a * x)) (z / a⁻¹)
      = ltransform (fun u : ℝ => u ^ 2 / 2 + b * u) (z / a⁻¹ / a) := by
    show ltransform (fun x : ℝ => (fun u : ℝ => u ^ 2 / 2 + b * u) (a * x)) (z / a⁻¹)
        = ltransform (fun u : ℝ => u ^ 2 / 2 + b * u) (z / a⁻¹ / a)
    exact ltransform_comp_mul (b := a) ha (fun u : ℝ => u ^ 2 / 2 + b * u) (z / a⁻¹)
  have hsmul : ltransform (fun x : ℝ => a⁻¹ * ((a * x) ^ 2 / 2 + b * (a * x))) z
      = a⁻¹ * ltransform (fun x : ℝ => (a * x) ^ 2 / 2 + b * (a * x)) (z / a⁻¹) :=
    ltransform_smul hinv (fun x : ℝ => (a * x) ^ 2 / 2 + b * (a * x)) z
  calc ltransform (fun x : ℝ => a * x ^ 2 / 2 + b * x) z
      = ltransform (fun x : ℝ => a⁻¹ * ((a * x) ^ 2 / 2 + b * (a * x))) z := by
        rw [hQ]
    _ = a⁻¹ * ltransform (fun x : ℝ => (a * x) ^ 2 / 2 + b * (a * x)) (z / a⁻¹) := hsmul
    _ = a⁻¹ * ltransform (fun u : ℝ => u ^ 2 / 2 + b * u) (z / a⁻¹ / a) := by
        rw [hcomp]
    _ = a⁻¹ * ltransform (fun u : ℝ => u ^ 2 / 2 + b * u) z := by
        rw [hz]
    _ = a⁻¹ * ((z - b) ^ 2 / 2) := by
        rw [ltransform_sq_half_add_linear b z]
    _ = (z - b) ^ 2 / (2 * a) := by
        field_simp

-- ============================================================
-- §5. Числовые витрины и согласованность с волнами 56–57
-- ============================================================

/-- Витрина (прямой путь): a = 2, b = −3, z = 1:
`(L q)(1) = (1+3)²/4 = 4`. -/
theorem lq_at_two_minus_three_one :
    ltransform (fun x => 2 * x ^ 2 / 2 + (-3) * x) 1 = 4 := by
  rw [ltransform_sq_affine_at 2 (-3) 1 (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Витрина (мост, §4): тот же ответ 4, но вторым путём через lq_via_rules. -/
theorem lq_via_rules_at_two_minus_three_one :
    ltransform (fun x => 2 * x ^ 2 / 2 + (-3) * x) 1 = 4 := by
  rw [lq_via_rules 2 (-3) (by norm_num : (0 : ℝ) < 2)]
  show (1 - -3) ^ 2 / (2 * 2) = 4
  norm_num

/-- Витрина: `L(L(q))(1/2) = q(1/2) = 2·(1/2)²/2 − 3·(1/2) = −5/4`. -/
theorem lqlq_at_two_minus_three_half :
    ltransform (ltransform (fun x => 2 * x ^ 2 / 2 + (-3) * x)) (1 / 2) = -5 / 4 := by
  rw [ltransform_involution_gQuad 2 (-3) (by norm_num : (0 : ℝ) < 2)]
  show 2 * (1 / 2) ^ 2 / 2 + (-3) * (1 / 2) = -5 / 4
  norm_num

/-- Витрина (та же точка −5/4, но через второе сопряжение напрямую):
`L(gQuad 2 (−3))(1/2) = 2·(1/2)²/2 + (−3)·(1/2) = −5/4`. -/
theorem ltransform_gQuad_at_two_minus_three_half :
    ltransform (gQuad 2 (-3)) (1 / 2) = -5 / 4 := by
  rw [ltransform_gQuad 2 (-3) (1 / 2) (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Витрина правила сдвига: `L(u ↦ (u+1)²)(2) = 2²/4 − 2·1 = −1`. -/
theorem ltransform_sq_shift_at :
    ltransform (fun u => (u + 1) ^ 2) 2 = -1 := by
  rw [ltransform_sq_shift 1 2]
  norm_num

/-- Витрина: в центре параболы y = b значение сопряжённой равно нулю:
`L(u ↦ u²/2 + b·u)(b) = 0`. -/
theorem ltransform_sq_half_add_linear_at_center (b : ℝ) :
    ltransform (fun u => u ^ 2 / 2 + b * u) b = 0 := by
  rw [ltransform_sq_half_add_linear b b]
  ring

/-- Точечная форма согласованности при a = 1, b = 0: `L(gQuad 1 0) z = z²/2`. -/
theorem gQuad_one_zero_at (z : ℝ) : ltransform (gQuad 1 0) z = z ^ 2 / 2 := by
  rw [ltransform_gQuad 1 0 z (by norm_num : (0 : ℝ) < 1)]
  ring

/-- Согласованность с волной 57 (`LegendreExtra.ltransform_sq_half_involution`):
при a = 1, b = 0 первое сопряжение `x ↦ x²/2` совпадает с `gQuad 1 0`
(wave56-лемма ltransform_sq_half), поэтому `L (gQuad 1 0) = z ↦ z²/2` —
это в точности L(L(x²/2)) = x²/2 из wave57. -/
theorem gQuad_one_zero_matches_wave57 :
    ltransform (gQuad 1 0) = fun z => z ^ 2 / 2 := by
  have hL : ltransform (fun x : ℝ => x ^ 2 / 2) = gQuad 1 0 := by
    funext y
    rw [ltransform_sq_half]
    show y ^ 2 / 2 = (y - 0) ^ 2 / (2 * (1 : ℝ))
    ring
  rw [← hL]
  exact LegendreExtra.ltransform_sq_half_involution

end

end LegendreQuadInv
