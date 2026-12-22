/-
# pell_class.lean — L = 2-соответствие Пелля (LEANIFY §105, синий пункт pell-узла)

Точная связь отрицательного уравнения Пелля x² − 2y² = −1 с L = 2-случаем
воронки b^L = r(P² + 1) — условия сходимости обратной 10-адической прогрессии
P·(b^L/r)ⁿ ровно к −1/P (см. ath/docs/ram_nagell_multibase.md §1, §2.2b,
ath/docs/LEANIFY_PLAN.md строка 105).

Главные результаты (безусловные; без sorry/axiom/native_decide):

* `l2_exact_correspondence`: если P² + 1 = 2y² (P — x-компонента решения
  отрицательного уравнения Пелля), то решения b² = r·(P² + 1) — В ТОЧНОСТИ
  пары (b, r) = (2ky, 2k²), k ∈ ℕ. Обе стороны: ⟸ — подстановка, ⟹ — из
  y² | b² следует y | b (квадрат делит квадрат ⟹ делит), затем 2 | (b/y).
* `l2_exists_iff_pell`: существование L = 2-пары с r = 2k² (b > 0, k > 0)
  равносильно тому, что P — решение отрицательного Пелля.
* `l2_forward`, `l2_k1`, `r2_iff_pell`, `isNegPell_iff_int` — следствия
  и переформулировки (переиспользуют `PellWitnesses.base_L2_of_pell`,
  `PellWitnesses.base_r2_imp_pell`).

Витрины (данные b, k, r посчитаны Python-скриптом, см.
ath/research/pell_class_report.md §2; структура `L2Witness`):

  (x, y)      | k  | b    | r   | r < P | примечание
  (1, 1)      | 1  | 2    | 2   | нет   | тривиальное решение (P = 1)
  (7, 5)      | 1  | 10   | 2   | да    | «база 10»: 10² = 2·(7²+1)
  (41, 29)    | 1  | 58   | 2   | да    | 58² = 2·(41²+1)
  (239, 169)  | 1  | 338  | 2   | да    | 338² = 2·(239²+1)
  (1393, 985) | 1  | 1970 | 2   | да    | 1970² = 2·(1393²+1) (вне §105)
  (41, 29)    | 4  | 232  | 32  | да    | r = 2k²
  (239, 169)  | 8  | 2704 | 128 | да    | согласуется с ljunggren_base_52
  (239, 169)  | 10 | 3380 | 200 | да    | последнее допустимое (r < 239)

Допустимые k (условие воронки r < P ⟺ 2k² < P): P = 7: k ≤ 1; P = 41: k ≤ 4;
P = 239: k ≤ 10; P = 1393: k ≤ 26 (теоремы `admissible_k_*`).

Классификация Кона (L ≥ 5 нет; Cohn 1996, Nagell 1920, Ljunggren 1943,
Bugeaud–Mignotte–Siksek 2006) — ЛИТЕРАТУРА, в Lean не формализуется (см. §5);
из неё здесь только переиспользованные витрины Ljunggren при P = 239 (L = 4, 5).

Сборка (cwd = ath/lean):
  python3 m2_compile.py pell_class.lean --olean
-/

import Mathlib
import pell_witnesses

namespace PellClass

-- ============================================================
-- §0. Определения: Пелль, L = 2-пара, воронка
-- ============================================================

/-- Отрицательное уравнение Пелля x² − 2y² = −1 в аддитивной форме x² + 1 = 2y². -/
def IsNegPell (x y : ℕ) : Prop := x ^ 2 + 1 = 2 * y ^ 2

/-- L = 2-пара воронки: b² = r·(P² + 1). -/
def IsL2Pair (P b r : ℕ) : Prop := b ^ 2 = r * (P ^ 2 + 1)

/-- Общая воронка b^L = r·(P² + 1) (условие сходимости обратной 10-адической
прогрессии P·(b^L/r)ⁿ ровно к −1/P). -/
def IsFunnel (P b r L : ℕ) : Prop := b ^ L = r * (P ^ 2 + 1)

/-- Случай L = 2 — это воронка с L = 2 (по определению). -/
theorem isL2Pair_iff_isFunnel (P b r : ℕ) : IsL2Pair P b r ↔ IsFunnel P b r 2 :=
  Iff.rfl

-- ============================================================
-- §1. Точное L = 2-соответствие
-- ============================================================

/-- Ключевая арифметическая лемма: в ℕ квадрат делит квадрат ⟹ делит.
(Показатели в разложении: a² | b² ⟹ 2·v_p(a) ≤ 2·v_p(b) ⟹ v_p(a) ≤ v_p(b).) -/
theorem dvd_of_sq_dvd_sq {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases h with ⟨c, hc⟩
    have h0 : b ^ 2 = 0 := by simpa using hc
    have hb : b = 0 := by
      rcases Nat.eq_zero_or_pos b with h | h
      · exact h
      · exact absurd h0 (ne_of_gt (by positivity))
    exact ⟨b, by rw [zero_mul]; exact hb⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact dvd_zero a
  rw [← Nat.factorization_le_iff_dvd ha hb]
  have hle : (a ^ 2).factorization ≤ (b ^ 2).factorization :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)).mpr h
  rw [Nat.factorization_pow, Nat.factorization_pow] at hle
  rw [Finsupp.le_def] at hle ⊢
  intro p
  have hp := hle p
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at hp
  exact le_of_mul_le_mul_left hp (by norm_num)

/-- 🎯 **Точное L = 2-соответствие** (главная теорема; LEANIFY §105).
Если P² + 1 = 2y² (P — x-компонента решения отрицательного уравнения Пелля),
то решения b² = r·(P² + 1) — в точности пары (b, r) = (2ky, 2k²), k ∈ ℕ.
Содержательные пары: k ≥ 1 (k = 0 даёт тривиальное (b, r) = (0, 0)). -/
theorem l2_exact_correspondence {P y : ℕ} (hP : IsNegPell P y) (b r : ℕ) :
    IsL2Pair P b r ↔ ∃ k : ℕ, b = 2 * k * y ∧ r = 2 * k ^ 2 := by
  have hP' : P ^ 2 + 1 = 2 * y ^ 2 := hP
  constructor
  · intro h
    have hy : y ≠ 0 := by
      intro hy0
      have h2 : 2 * y ^ 2 = 0 := by rw [hy0]; ring
      have h3 : P ^ 2 + 1 = 0 := by rw [hP']; exact h2
      have hpos : 0 < P ^ 2 + 1 := by positivity
      omega
    have h' : b ^ 2 = (2 * r) * y ^ 2 := by
      have hh : b ^ 2 = r * (P ^ 2 + 1) := h
      calc b ^ 2 = r * (P ^ 2 + 1) := hh
        _ = r * (2 * y ^ 2) := by rw [hP']
        _ = (2 * r) * y ^ 2 := by ring
    have hy2 : 0 < y ^ 2 := pow_pos (Nat.pos_of_ne_zero hy) 2
    obtain ⟨t, ht⟩ := dvd_of_sq_dvd_sq (a := y) (b := b)
      (show y ^ 2 ∣ b ^ 2 from ⟨2 * r, by rw [h']; ring⟩)
    have ht2 : t ^ 2 = 2 * r := by
      have h2 : y ^ 2 * t ^ 2 = y ^ 2 * (2 * r) := by
        calc y ^ 2 * t ^ 2 = (y * t) ^ 2 := by ring
          _ = b ^ 2 := by rw [ht]
          _ = (2 * r) * y ^ 2 := h'
          _ = y ^ 2 * (2 * r) := by ring
      exact Nat.mul_left_cancel hy2 h2
    obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 2)
      (show 2 ∣ t ^ 2 from ⟨r, ht2⟩)
    refine ⟨k, ?_, ?_⟩
    · rw [ht, hk]; ring
    · have h3 : (2 * k) ^ 2 = 2 * r := by rw [← hk]; exact ht2
      have h4 : 2 * (2 * k ^ 2) = 2 * r := by rw [← h3]; ring
      exact (Nat.mul_left_cancel (by norm_num : 0 < 2) h4).symm
  · rintro ⟨k, rfl, rfl⟩
    show (2 * k * y) ^ 2 = (2 * k ^ 2) * (P ^ 2 + 1)
    rw [hP']
    ring

/-- Прямое направление L = 2-механизма (переиспользует
`PellWitnesses.base_L2_of_pell`): Пелль-соотношение P² + 1 = 2y² даёт
L = 2-пары (b, r) = (2ky, 2k²) для всех k. -/
theorem l2_forward {P y : ℕ} (hP : IsNegPell P y) (k : ℕ) :
    IsL2Pair P (2 * k * y) (2 * k ^ 2) :=
  PellWitnesses.base_L2_of_pell P y k hP

/-- Минимальная L = 2-пара (k = 1): r = 2, b = 2y. -/
theorem l2_k1 {P y : ℕ} (hP : IsNegPell P y) : IsL2Pair P (2 * y) 2 := by
  simpa using l2_forward hP 1

/-- Случай r = 2 в обратную сторону (переиспользует
`PellWitnesses.base_r2_imp_pell`): b² = 2(P² + 1) ⟺ P² + 1 = 2y² и b = 2y. -/
theorem r2_iff_pell (P b : ℕ) :
    b ^ 2 = 2 * (P ^ 2 + 1) ↔ ∃ y : ℕ, b = 2 * y ∧ IsNegPell P y := by
  constructor
  · intro h
    obtain ⟨y, hy, hp⟩ := PellWitnesses.base_r2_imp_pell h
    exact ⟨y, hy, hp⟩
  · rintro ⟨y, rfl, hp⟩
    have hp' : P ^ 2 + 1 = 2 * y ^ 2 := hp
    rw [hp']
    ring

/-- 🎯 Существование L = 2-пары со «структурным» r = 2k² равносильно Пеллю:
L = 2-воронка вида b = 2ky, r = 2k² возможна ровно для P из последовательности
отрицательного Пелля (P = 1, 7, 41, 239, 1393, …). -/
theorem l2_exists_iff_pell (P : ℕ) :
    (∃ y : ℕ, IsNegPell P y) ↔
      ∃ b r k : ℕ, 0 < b ∧ 0 < k ∧ IsL2Pair P b r ∧ r = 2 * k ^ 2 := by
  constructor
  · rintro ⟨y, hy⟩
    have hypos : 0 < y := by
      refine Nat.pos_of_ne_zero fun hy0 => ?_
      have hy' : P ^ 2 + 1 = 2 * y ^ 2 := hy
      have h2 : 2 * y ^ 2 = 0 := by rw [hy0]; ring
      have h3 : P ^ 2 + 1 = 0 := by rw [hy']; exact h2
      have hpos : 0 < P ^ 2 + 1 := by positivity
      omega
    refine ⟨2 * y, 2, 1, by omega, one_pos, ?_, by norm_num⟩
    simpa using l2_forward hy 1
  · rintro ⟨b, r, k, hb, hk, hpair, hr⟩
    have hkp : 0 < k ^ 2 := pow_pos hk 2
    have hb2 : b ^ 2 = k ^ 2 * (2 * (P ^ 2 + 1)) := by
      have hh : b ^ 2 = r * (P ^ 2 + 1) := hpair
      calc b ^ 2 = r * (P ^ 2 + 1) := hh
        _ = (2 * k ^ 2) * (P ^ 2 + 1) := by rw [hr]
        _ = k ^ 2 * (2 * (P ^ 2 + 1)) := by ring
    obtain ⟨t, ht⟩ := dvd_of_sq_dvd_sq (a := k) (b := b)
      (show k ^ 2 ∣ b ^ 2 from ⟨2 * (P ^ 2 + 1), by rw [hb2]⟩)
    have ht2 : t ^ 2 = 2 * (P ^ 2 + 1) := by
      have h2 : k ^ 2 * t ^ 2 = k ^ 2 * (2 * (P ^ 2 + 1)) := by
        calc k ^ 2 * t ^ 2 = (k * t) ^ 2 := by ring
          _ = b ^ 2 := by rw [ht]
          _ = k ^ 2 * (2 * (P ^ 2 + 1)) := hb2
      exact Nat.mul_left_cancel hkp h2
    obtain ⟨y, hy⟩ := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 2)
      (show 2 ∣ t ^ 2 from ⟨P ^ 2 + 1, ht2⟩)
    refine ⟨y, ?_⟩
    have h3 : (2 * y) ^ 2 = 2 * (P ^ 2 + 1) := by rw [← hy]; exact ht2
    have h4 : 2 * (2 * y ^ 2) = 2 * (P ^ 2 + 1) := by rw [← h3]; ring
    exact (Nat.mul_left_cancel (by norm_num : 0 < 2) h4).symm

/-- Мостик к записи отчётов: x² − 2y² = −1 в ℤ ⟺ x² + 1 = 2y² в ℕ. -/
theorem isNegPell_iff_int (x y : ℕ) :
    IsNegPell x y ↔ (x : ℤ) ^ 2 - 2 * (y : ℤ) ^ 2 = -1 := by
  constructor
  · intro h
    have h0 : x ^ 2 + 1 = 2 * y ^ 2 := h
    have h' : (x : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ 2 := by exact_mod_cast h0
    linarith
  · intro h
    have h' : (x : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ 2 := by linarith
    have h'' : ((x ^ 2 + 1 : ℕ) : ℤ) = ((2 * y ^ 2 : ℕ) : ℤ) := by
      push_cast
      exact h'
    exact_mod_cast h''

-- ============================================================
-- §2. Витрины: (x, y) → (b, k, r), b = 2ky, r = 2k²
--     (данные посчитаны Python-скриптом; см. отчёт, §2)
-- ============================================================

/-- Свидетель L = 2-соответствия: Пелль-пара (x, y) и её L = 2-данные
(b, k, r) с b = 2ky, r = 2k². -/
structure L2Witness where
  x : ℕ
  y : ℕ
  b : ℕ
  k : ℕ
  r : ℕ
  pell : IsNegPell x y
  b_eq : b = 2 * k * y
  r_eq : r = 2 * k ^ 2

namespace L2Witness

/-- Основное свойство свидетеля: b² = r·(x² + 1) (L = 2-пара воронки). -/
theorem sq_eq (w : L2Witness) : IsL2Pair w.x w.b w.r := by
  have hp : w.x ^ 2 + 1 = 2 * w.y ^ 2 := w.pell
  have hb : w.b = 2 * w.k * w.y := w.b_eq
  have hr : w.r = 2 * w.k ^ 2 := w.r_eq
  show w.b ^ 2 = w.r * (w.x ^ 2 + 1)
  rw [hb, hr, hp]
  ring

/-- Канонический свидетель с k = 1: b = 2y, r = 2 (для любого Пелль-решения). -/
def k1 {x y : ℕ} (h : IsNegPell x y) : L2Witness where
  x := x
  y := y
  b := 2 * y
  k := 1
  r := 2
  pell := h
  b_eq := by ring
  r_eq := by ring

/-- Следствие: из любого Пелль-решения возникает L = 2-пара (2y, 2). -/
theorem k1_sq {x y : ℕ} (h : IsNegPell x y) : IsL2Pair x (2 * y) 2 :=
  (k1 h).sq_eq

end L2Witness

-- --- (1, 1): тривиальное Пелль-решение ---

/-- Витрина (1, 1): b = 2, k = 1, r = 2 (P = 1: L = 2-пара существует,
но условие воронки r < P не выполнено — чисто тривиальный случай). -/
def witness_1_1 : L2Witness where
  x := 1
  y := 1
  b := 2
  k := 1
  r := 2
  pell := PellWitnesses.pell_1_1
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_1_1_data :
    witness_1_1.x = 1 ∧ witness_1_1.y = 1 ∧ witness_1_1.b = 2 ∧
      witness_1_1.k = 1 ∧ witness_1_1.r = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_1_1_sq : (2 : ℕ) ^ 2 = 2 * (1 ^ 2 + 1) :=
  witness_1_1.sq_eq

-- --- (7, 5): «база 10» ---

/-- Витрина (7, 5): b = 10, k = 1, r = 2. «База 10»: 10² = 2·(7² + 1)
(ср. `PellWitnesses.base10_P7`, `PellWitnesses.base_L2_7_10`). -/
def witness_7_5 : L2Witness where
  x := 7
  y := 5
  b := 10
  k := 1
  r := 2
  pell := PellWitnesses.pell_7_5
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_7_5_data :
    witness_7_5.x = 7 ∧ witness_7_5.y = 5 ∧ witness_7_5.b = 10 ∧
      witness_7_5.k = 1 ∧ witness_7_5.r = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_7_5_sq : (10 : ℕ) ^ 2 = 2 * (7 ^ 2 + 1) :=
  witness_7_5.sq_eq

-- --- (41, 29) ---

/-- Витрина (41, 29): b = 58, k = 1, r = 2: 58² = 2·(41² + 1). -/
def witness_41_29 : L2Witness where
  x := 41
  y := 29
  b := 58
  k := 1
  r := 2
  pell := PellWitnesses.pell_41_29
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_41_29_data :
    witness_41_29.x = 41 ∧ witness_41_29.y = 29 ∧ witness_41_29.b = 58 ∧
      witness_41_29.k = 1 ∧ witness_41_29.r = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_41_29_sq : (58 : ℕ) ^ 2 = 2 * (41 ^ 2 + 1) :=
  witness_41_29.sq_eq

/-- Витрина (41, 29), k = 4: b = 232, r = 32 (r = 2k² < 41 — допустимо). -/
def witness_41_k4 : L2Witness where
  x := 41
  y := 29
  b := 232
  k := 4
  r := 32
  pell := PellWitnesses.pell_41_29
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_41_k4_data :
    witness_41_k4.b = 232 ∧ witness_41_k4.k = 4 ∧ witness_41_k4.r = 32 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_41_k4_sq : (232 : ℕ) ^ 2 = 32 * (41 ^ 2 + 1) :=
  witness_41_k4.sq_eq

-- --- (239, 169) ---

/-- Витрина (239, 169): b = 338, k = 1, r = 2: 338² = 2·(239² + 1)
(239 — Ljunggren-простое: 239² + 1 = 2·13⁴). -/
def witness_239_169 : L2Witness where
  x := 239
  y := 169
  b := 338
  k := 1
  r := 2
  pell := PellWitnesses.pell_239_169
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_239_169_data :
    witness_239_169.x = 239 ∧ witness_239_169.y = 169 ∧ witness_239_169.b = 338 ∧
      witness_239_169.k = 1 ∧ witness_239_169.r = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_239_169_sq : (338 : ℕ) ^ 2 = 2 * (239 ^ 2 + 1) :=
  witness_239_169.sq_eq

/-- Витрина (239, 169), k = 8: b = 2704, r = 128 (r = 2k² < 239).
2704² = 128·(239² + 1) — то же равенство, что `PellWitnesses.base_L2_239_2704`;
в Ljunggren-свёртке: 52² = 2704. -/
def witness_239_k8 : L2Witness where
  x := 239
  y := 169
  b := 2704
  k := 8
  r := 128
  pell := PellWitnesses.pell_239_169
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_239_k8_data :
    witness_239_k8.b = 2704 ∧ witness_239_k8.k = 8 ∧ witness_239_k8.r = 128 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_239_k8_sq : (2704 : ℕ) ^ 2 = 128 * (239 ^ 2 + 1) :=
  witness_239_k8.sq_eq

/-- Витрина (239, 169), k = 10: b = 3380, r = 200 — последняя допустимая
(r = 200 < 239; при k = 11 уже r = 242 > 239). -/
def witness_239_k10 : L2Witness where
  x := 239
  y := 169
  b := 3380
  k := 10
  r := 200
  pell := PellWitnesses.pell_239_169
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_239_k10_data :
    witness_239_k10.b = 3380 ∧ witness_239_k10.k = 10 ∧ witness_239_k10.r = 200 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_239_k10_sq : (3380 : ℕ) ^ 2 = 200 * (239 ^ 2 + 1) :=
  witness_239_k10.sq_eq

-- --- (1393, 985) — вне §105, для полноты ---

/-- Витрина (1393, 985): b = 1970, k = 1, r = 2: 1970² = 2·(1393² + 1). -/
def witness_1393_985 : L2Witness where
  x := 1393
  y := 985
  b := 1970
  k := 1
  r := 2
  pell := PellWitnesses.pell_1393_985
  b_eq := by norm_num
  r_eq := by norm_num

theorem witness_1393_985_data :
    witness_1393_985.x = 1393 ∧ witness_1393_985.y = 985 ∧
      witness_1393_985.b = 1970 ∧ witness_1393_985.k = 1 ∧
        witness_1393_985.r = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem witness_1393_985_sq : (1970 : ℕ) ^ 2 = 2 * (1393 ^ 2 + 1) :=
  witness_1393_985.sq_eq

-- ============================================================
-- §3. Допустимые k: условие воронки r < P ⟺ 2k² < P
-- ============================================================

/-- P = 7: r = 2k² < 7 ⟺ k ≤ 1 (единственная допустимая пара k = 1, r = 2). -/
theorem admissible_k_7 (k : ℕ) : 2 * k ^ 2 < 7 ↔ k ≤ 1 := by
  constructor
  · intro hk
    by_contra h
    have h2 : 2 ≤ k := Nat.succ_le_of_lt (not_le.mp h)
    have h1 : 2 ^ 2 ≤ k ^ 2 := pow_le_pow_left' h2 2
    have h2' : 2 * 2 ^ 2 ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 7 ≤ 2 * 2 ^ 2 := by norm_num
    exact absurd (le_trans h3 h2') (not_le.mpr hk)
  · intro hk
    have h1 : k ^ 2 ≤ 1 ^ 2 := pow_le_pow_left' hk 2
    have h2 : 2 * k ^ 2 ≤ 2 * 1 ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 2 * 1 ^ 2 < 7 := by norm_num
    exact lt_of_le_of_lt h2 h3

/-- P = 41: r = 2k² < 41 ⟺ k ≤ 4 (k = 1..4: r = 2, 8, 18, 32). -/
theorem admissible_k_41 (k : ℕ) : 2 * k ^ 2 < 41 ↔ k ≤ 4 := by
  constructor
  · intro hk
    by_contra h
    have h5 : 5 ≤ k := Nat.succ_le_of_lt (not_le.mp h)
    have h1 : 5 ^ 2 ≤ k ^ 2 := pow_le_pow_left' h5 2
    have h2 : 2 * 5 ^ 2 ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 41 ≤ 2 * 5 ^ 2 := by norm_num
    exact absurd (le_trans h3 h2) (not_le.mpr hk)
  · intro hk
    have h1 : k ^ 2 ≤ 4 ^ 2 := pow_le_pow_left' hk 2
    have h2 : 2 * k ^ 2 ≤ 2 * 4 ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 2 * 4 ^ 2 < 41 := by norm_num
    exact lt_of_le_of_lt h2 h3

/-- P = 239: r = 2k² < 239 ⟺ k ≤ 10 (k = 1..10: r = 2k² = 2..200). -/
theorem admissible_k_239 (k : ℕ) : 2 * k ^ 2 < 239 ↔ k ≤ 10 := by
  constructor
  · intro hk
    by_contra h
    have h11 : 11 ≤ k := Nat.succ_le_of_lt (not_le.mp h)
    have h1 : 11 ^ 2 ≤ k ^ 2 := pow_le_pow_left' h11 2
    have h2 : 2 * 11 ^ 2 ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 239 ≤ 2 * 11 ^ 2 := by norm_num
    exact absurd (le_trans h3 h2) (not_le.mpr hk)
  · intro hk
    have h1 : k ^ 2 ≤ 10 ^ 2 := pow_le_pow_left' hk 2
    have h2 : 2 * k ^ 2 ≤ 2 * 10 ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 2 * 10 ^ 2 < 239 := by norm_num
    exact lt_of_le_of_lt h2 h3

/-- P = 1393: r = 2k² < 1393 ⟺ k ≤ 26 (2·26² = 1352 < 1393 ≤ 2·27² = 1458). -/
theorem admissible_k_1393 (k : ℕ) : 2 * k ^ 2 < 1393 ↔ k ≤ 26 := by
  constructor
  · intro hk
    by_contra h
    have h27 : 27 ≤ k := Nat.succ_le_of_lt (not_le.mp h)
    have h1 : 27 ^ 2 ≤ k ^ 2 := pow_le_pow_left' h27 2
    have h2 : 2 * 27 ^ 2 ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 1393 ≤ 2 * 27 ^ 2 := by norm_num
    exact absurd (le_trans h3 h2) (not_le.mpr hk)
  · intro hk
    have h1 : k ^ 2 ≤ 26 ^ 2 := pow_le_pow_left' hk 2
    have h2 : 2 * k ^ 2 ≤ 2 * 26 ^ 2 := Nat.mul_le_mul_left 2 h1
    have h3 : 2 * 26 ^ 2 < 1393 := by norm_num
    exact lt_of_le_of_lt h2 h3

-- ============================================================
-- §4. Связь с общей воронкой: L = 1 (тривиально), L = 4, 5 (Ljunggren)
-- ============================================================

/-- Тривиальное семейство L = 1: (t(P²+1))¹ = t(P²+1) — переиспользует
`PellWitnesses.base_L1_family`. -/
theorem funnel_L1 (P t : ℕ) : IsFunnel P (t * (P ^ 2 + 1)) t 1 :=
  PellWitnesses.base_L1_family P t

/-- Ljunggren-база P = 239, L = 4: 26⁴ = 8·(239² + 1) — переиспользует
`PellWitnesses.ljunggren_base_26`. Это квадрат L = 2-пары (676, 8) = (2·2·169, 2·2²). -/
theorem ljunggren_L4_26 : IsFunnel 239 26 8 4 :=
  PellWitnesses.ljunggren_base_26

/-- Ljunggren-база P = 239, L = 4: 52⁴ = 128·(239² + 1) — квадрат
L = 2-пары (2704, 128) = (2·8·169, 2·8²). -/
theorem ljunggren_L4_52 : IsFunnel 239 52 128 4 :=
  PellWitnesses.ljunggren_base_52

/-- Ljunggren-база P = 239, L = 5: 26⁵ = 208·(239² + 1) = 26·26⁴. -/
theorem ljunggren_L5_26 : IsFunnel 239 26 208 5 :=
  PellWitnesses.ljunggren_base_26_pow5

/-- Ljunggren-витрина в пелль-форме: 239² + 1 = 2·13⁴ (переиспользует
`PellWitnesses.ljunggren_239_13`). -/
theorem ljunggren_pell : (239 : ℕ) ^ 2 + 1 = 2 * 13 ^ 4 :=
  PellWitnesses.ljunggren_239_13

-- ============================================================
-- §5. Классификация: L ≥ 5 нет — ЛИТЕРАТУРА (в Lean не формализуется)
-- ============================================================

/-!
## Литературная часть (не формализована)

* **Nagell (1920), Ljunggren (1943), Bugeaud–Mignotte–Siksek (2006)**:
  x² + 1 = 2yⁿ при n ≥ 3, y > 1 имеет ровно одно решение — (x, y, n) = (239, 13, 4).
  Следствие: L ≥ 5 нетривиальных решений у воронки b^L = r(P²+1) нет;
  L = 4 исчерпывается базой P = 239 (26⁴ и 52⁴ — см. §4).
* **Cohn (1996)**, «Perfect Pell powers», Glasgow Math. J. 38, 19–20 (+ Pethő 1992):
  среди чисел Пелля совершенные степени — только тривиальные и y-компонента
  169 = 13²; отсюда «база 10» даёт лишь (P, L) = (3, 1) и (7, 2)
  (см. `PellWitnesses.base10_small_check` — конечная часть; бесконечная
  часть опирается на Cohn и не формализована).
* В этом файле литературная классификация НЕ доказывается; формальные следы —
  только переиспользованные витрины Ljunggren (§4).

## Точность формулировки «L = 2 ⟺ Пелль»

Без ограничения «r = 2k²» импликация «b² = r(P²+1) ⟹ P — решение Пелля»
НЕВЕРНА: контрпримеры (проверено численно, P ≤ 3000): P = 5, r = 26, b = 26
(26² = 26·26); P = 18, r = 13, b = 65; P = 443 (простое!), r = 314, b = 7850
(7850² = 314·(443²+1)). Точная формулировка — с r = 2k²
(`l2_exists_iff_pell`) или с Пелль-параметризацией (`l2_exact_correspondence`).
-/

end PellClass
