/-
# paley.lean — Пэли-разностное множество и собственные значения (план LEANIFY §67)

## Математика

Пусть p — простое, p ≡ 3 (mod 4), и

    QR(p) = { a ∈ {1,…,p−1} : a^((p−1)/2) ≡ 1 (mod p) } ⊂ Z/p

— множество ненулевых квадратичных вычетов (критерий Эйлера).

* **Разностное множество (Paley 1933).** QR(p) — циклическое разностное множество
  параметров (p, (p−1)/2, (p−3)/4): каждый ненулевой d ∈ Z/p имеет ровно
  (p−3)/4 представлений d = x − y с x, y ∈ QR(p) (и ровно (p−1)/2 представлений
  для d = 0, т.е. пар x = y).  В этом файле витрины p = 7, 11, 19, 23 закрыты
  полным перебором (тактика `decide` по конечным спискам; лексические списки
  ведут себя структурно и потому сводятся ядром, в отличие от разрешимости
  равенства Finset).

* **Спектр (суммы Гаусса).** Для ζ = e^{2πi/p} и j = 0,…,p−1 положим
  λ_j = Σ_{a∈QR(p)} ζ^{ja} (собственные значения циркулянта/графа Пэли).
  Классическая формула:

      λ_j = (χ(j)·G − 1)/2,   G = Σ_{a=1}^{p−1} χ(a)·ζ^a,  G² = χ(−1)·p,

  где χ — характер Лежандра (квадратичная гауссова сумма: G = √p при p ≡ 1 (mod 4),
  G = i√p при p ≡ 3 (mod 4)).  Значит при p ≡ 3 (mod 4), j ≠ 0:
  (2λ_j + 1)² = −p, т.е. λ_j = (−1 ± i√p)/2; λ_0 = (p−1)/2.

  Здесь это тождество доказано ТОЧНО в ℂ для всех витрин p = 7, 11, 19, 23:
  для примитивного корня ζ (hζ : IsPrimitiveRoot ζ p) доказано
  (2·λ_1 + 1)² = −p.  Техника: λ_1 раскрывается в сумму по явному списку
  (перебор `decide`), затем проверяется полиномиальное тождество
  (2S+1)² + p = Q_p(ζ)·Φ_p(ζ) (Φ_p = 1+X+…+X^{p−1}), после чего
  Φ_p(ζ) = 0 (геометрическая сумма корней) обнуляет правую часть.  Тождества
  получены точным делением в ℤ[X] (Q_7 = 4X²−4X+8, Q_11 = 4X⁸−4X⁷+8X⁴−8X+12,
  Q_19 = 4X¹⁶+4X¹⁵−4X¹⁴−4X¹³+8X¹⁰+8X⁵+4X⁴−4X³−16X+20,
  Q_23 = 4X¹⁴−4X¹³+8X¹²−8X¹¹+4X¹⁰+4X⁹+4X⁴+4X³+4X²−20X+24) и
  перепроверены тактикой `ring` в самом Lean.

  Для p = 7 дополнительно закрыта полная классификация по j:
  λ_0 = 3; λ_j = λ_1 при j ∈ {1,2,4} (класс χ(j) = +1);
  λ_j = λ_3 = −1 − λ_1 при j ∈ {3,5,6} (класс χ(j) = −1).

* **Граница Рамануджана.** Для d-регулярного графа Пэли на p вершинах
  (p ≡ 1 mod 4, d = (p−1)/2) нетривиальные собственные значения равны
  (−1 ± √p)/2, а граница Рамануджана — 2√(d−1).  |λ| = (√p+1)/2, и
  ((√p+1)/2)² ≤ 2p − 6 = (2√((p−3)/2))² доказано в общем виде для всех
  вещественных p ≥ 5; отсюда витрины p = 7, 11, 19, 23 (и графовая p = 17:
  |λ| ≤ 2√7).  Для p ≡ 3 (mod 4) те же оценки дают |λ_j| = √(p+1)/2
  (так как |(−1 ± i√p)/2| = (√p+1)/2).

## Технические замечания

* Все цели закрыты ядерно: `decide` (обычная вычислимая разрешимость, без
  доверительных аксиом-вычислителя), `ring`, `norm_num`, `linarith`,
  `linear_combination`; недоказанных целей и «заглушек» нет.
* `ZMod n` в mathlib определён через `Fin n` (при n > 0), поэтому арифметика
  ZMod и его списки перечислимы ядром; равенство же `Finset` через `Quot`
  ядру не сводится, поэтому QR и счётчики разностей хранятся как `List`.
* Сборка (cwd = ath/lean):  python3 m2_compile.py paley.lean --olean
-/

import Mathlib

noncomputable section

open scoped BigOperators

namespace Paley

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- QR(p) ⊂ Z/p: ненулевые квадратичные вычеты (критерий Эйлера
`a ≠ 0 ∧ a^((p−1)/2) = 1`).  Список перечисляет элементы 0,1,…,p−1 в порядке
возрастания; для простого нечётного p это в точности QR(p). -/
def qrList (p : ℕ) : List (ZMod p) :=
  ((List.finRange p).map (fun i => (i.val : ZMod p))).filter
    (fun a => a ≠ 0 ∧ a ^ ((p - 1) / 2) = 1)

/-- Те же QR(p), но в виде натуральных представителей 1,…,p−1: удобно для
спектральных сумм λ_j = Σ_a ζ^{ja} (показатели — натуральные числа). -/
def qrNat (p : ℕ) : List ℕ :=
  (List.range p).filter (fun a => a ≠ 0 ∧ a ^ ((p - 1) / 2) % p = 1)

/-- Число представлений d = x − y с x, y ∈ QR(p) (арифметика в Z/p). -/
def diffCount (p : ℕ) (d : ZMod p) : ℕ :=
  ((qrList p).product (qrList p)).countP (fun x => decide (x.1 - x.2 = d))

/-- λ_j = Σ_{a ∈ QR(p)} ζ^{ja} — спектральная сумма (собственные значения
циркулянта Пэли; j-я сумма по вычетам). -/
def paleySum (p : ℕ) (ζ : ℂ) (j : ℕ) : ℂ :=
  ((qrNat p).map (fun a => ζ ^ (j * a))).sum

-- ============================================================
-- §2. ВИТРИНЫ QR(p): p = 7, 11, 19, 23
-- ============================================================

theorem qrNat_7 : qrNat 7 = [1, 2, 4] := by decide

theorem qrNat_11 : qrNat 11 = [1, 3, 4, 5, 9] := by decide

theorem qrNat_19 : qrNat 19 = [1, 4, 5, 6, 7, 9, 11, 16, 17] := by decide

theorem qrNat_23 : qrNat 23 = [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] := by decide

theorem qrList_7 : qrList 7 = ([1, 2, 4] : List (ZMod 7)) := by decide

theorem qrList_11 : qrList 11 = ([1, 3, 4, 5, 9] : List (ZMod 11)) := by decide

theorem qrList_19 : qrList 19 = ([1, 4, 5, 6, 7, 9, 11, 16, 17] : List (ZMod 19)) := by
  decide

theorem qrList_23 :
    qrList 23 = ([1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] : List (ZMod 23)) := by decide

/-- Согласование двух представлений: натуральные вычеты = значения элементов
`qrList` (проверка для витрин). -/
theorem qr_bridge_7 : qrNat 7 = (qrList 7).map (fun a => a.val) := by decide

theorem qr_bridge_23 : qrNat 23 = (qrList 23).map (fun a => a.val) := by decide

-- ============================================================
-- §3. РАЗНОСТНОЕ МНОЖЕСТВО (p, (p−1)/2, (p−3)/4)
-- ============================================================

/-- **Пэли, p = 7.**  QR(7) = {1,2,4} — разностное множество (7, 3, 1):
|QR| = 3, каждый ненулевой d имеет ровно 1 = (7−3)/4 представление d = x − y,
d = 0 — 3 представления. -/
theorem paley_rds_p7 :
    (qrList 7).length = 3 ∧ (∀ d : ZMod 7, d ≠ 0 → diffCount 7 d = 1) ∧
      diffCount 7 0 = 3 := by
  decide

/-- **Пэли, p = 11.**  QR(11) = {1,3,4,5,9} — разностное множество (11, 5, 2). -/
theorem paley_rds_p11 :
    (qrList 11).length = 5 ∧ (∀ d : ZMod 11, d ≠ 0 → diffCount 11 d = 2) ∧
      diffCount 11 0 = 5 := by
  decide

/-- **Пэли, p = 19.**  QR(19) — разностное множество (19, 9, 4). -/
theorem paley_rds_p19 :
    (qrList 19).length = 9 ∧ (∀ d : ZMod 19, d ≠ 0 → diffCount 19 d = 4) ∧
      diffCount 19 0 = 9 := by
  decide

/-- **Пэли, p = 23.**  QR(23) — разностное множество (23, 11, 5). -/
theorem paley_rds_p23 :
    (qrList 23).length = 11 ∧ (∀ d : ZMod 23, d ≠ 0 → diffCount 23 d = 5) ∧
      diffCount 23 0 = 11 := by
  decide

-- ============================================================
-- §4. СПЕКТР: λ_j = Σ_{a∈QR} ζ^{ja} И КВАДРАТИЧНАЯ СУММА ГАУССА
-- ============================================================

/-- Вспомогательное тождество показателей: если ζ^n = 1, то ζ^m = ζ^(m mod n). -/
lemma pow_eq_pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {ζ : M} {n : ℕ}
    (h : ζ ^ n = 1) (m : ℕ) : ζ ^ m = ζ ^ (m % n) := by
  conv_lhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

/-- Сумма списка одинаковых единиц = длина (нужна для λ_0). -/
lemma sum_map_const_one : ∀ l : List ℕ, (l.map (fun _ => (1 : ℂ))).sum = (l.length : ℂ)
  | [] => by simp
  | a :: t => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [sum_map_const_one t]
      ring

/-- λ_0 = |QR(p)| = (p−1)/2: при j = 0 каждое слагаемое равно 1. -/
theorem paleySum_zero (p : ℕ) (ζ : ℂ) : paleySum p ζ 0 = ((qrNat p).length : ℂ) := by
  simp only [paleySum]
  have hfun : (fun a => ζ ^ (0 * a)) = (fun _ => (1 : ℂ)) := by
    funext a
    simp
  rw [hfun, sum_map_const_one]

theorem paleySum_p7_zero (ζ : ℂ) : paleySum 7 ζ 0 = 3 := by
  have h : (qrNat 7).length = 3 := by decide
  rw [paleySum_zero, h]
  norm_num

/-- λ_1 при p = 7: ζ + ζ² + ζ⁴ (QR(7) = {1,2,4}). -/
theorem paleySum_p7_one (ζ : ℂ) : paleySum 7 ζ 1 = ζ + ζ ^ 2 + ζ ^ 4 := by
  have hqr : qrNat 7 = [1, 2, 4] := by decide
  rw [paleySum, hqr]
  simp
  ring

/-- Класс χ(j) = +1: j = 2 даёт ту же сумму (умножение на 2 переставляет QR(7)). -/
theorem paleySum_p7_two (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 7) :
    paleySum 7 ζ 2 = paleySum 7 ζ 1 := by
  have h8 : ζ ^ 8 = ζ := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 8
  have hS : paleySum 7 ζ 2 = ζ ^ 2 + ζ ^ 4 + ζ ^ 8 := by
    have hqr : qrNat 7 = [1, 2, 4] := by decide
    rw [paleySum, hqr]
    simp
    ring
  rw [hS, h8, paleySum_p7_one]
  ring

/-- Класс χ(j) = +1: j = 4. -/
theorem paleySum_p7_four (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 7) :
    paleySum 7 ζ 4 = paleySum 7 ζ 1 := by
  have h8 : ζ ^ 8 = ζ := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 8
  have h16 : ζ ^ 16 = ζ ^ 2 := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 16
  have hS : paleySum 7 ζ 4 = ζ ^ 4 + ζ ^ 8 + ζ ^ 16 := by
    have hqr : qrNat 7 = [1, 2, 4] := by decide
    rw [paleySum, hqr]
    simp
    ring
  rw [hS, h8, h16, paleySum_p7_one]
  ring

/-- Класс χ(j) = −1: j = 3 даёт сопряжённую сумму; λ_3 = −1 − λ_1
(так как Σ_{a≠0} ζ^a = −1). -/
theorem paleySum_p7_three (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 7) :
    paleySum 7 ζ 3 = -1 - paleySum 7 ζ 1 := by
  have hΦ : ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num : 1 < 7)
    simpa [Finset.sum_range_succ] using this
  have hΦ' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    simpa using hΦ
  have h12 : ζ ^ 12 = ζ ^ 5 := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 12
  have hS : paleySum 7 ζ 3 = ζ ^ 3 + ζ ^ 6 + ζ ^ 12 := by
    have hqr : qrNat 7 = [1, 2, 4] := by decide
    rw [paleySum, hqr]
    simp
    ring
  rw [hS, h12, paleySum_p7_one]
  linear_combination hΦ'

/-- Класс χ(j) = −1: j = 5. -/
theorem paleySum_p7_five (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 7) :
    paleySum 7 ζ 5 = paleySum 7 ζ 3 := by
  have h10 : ζ ^ 10 = ζ ^ 3 := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 10
  have h20 : ζ ^ 20 = ζ ^ 6 := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 20
  have h12 : ζ ^ 12 = ζ ^ 5 := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 12
  have hS5 : paleySum 7 ζ 5 = ζ ^ 5 + ζ ^ 10 + ζ ^ 20 := by
    have hqr : qrNat 7 = [1, 2, 4] := by decide
    rw [paleySum, hqr]
    simp
    ring
  have hS3 : paleySum 7 ζ 3 = ζ ^ 3 + ζ ^ 6 + ζ ^ 12 := by
    have hqr : qrNat 7 = [1, 2, 4] := by decide
    rw [paleySum, hqr]
    simp
    ring
  rw [hS5, h10, h20, hS3, h12]
  ring

/-- Класс χ(j) = −1: j = 6. -/
theorem paleySum_p7_six (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 7) :
    paleySum 7 ζ 6 = paleySum 7 ζ 3 := by
  have h12 : ζ ^ 12 = ζ ^ 5 := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 12
  have h24 : ζ ^ 24 = ζ ^ 3 := by
    simpa using pow_eq_pow_mod_of_pow_eq_one hζ.pow_eq_one 24
  have hS6 : paleySum 7 ζ 6 = ζ ^ 6 + ζ ^ 12 + ζ ^ 24 := by
    have hqr : qrNat 7 = [1, 2, 4] := by decide
    rw [paleySum, hqr]
    simp
    ring
  have hS3 : paleySum 7 ζ 3 = ζ ^ 3 + ζ ^ 6 + ζ ^ 12 := by
    have hqr : qrNat 7 = [1, 2, 4] := by decide
    rw [paleySum, hqr]
    simp
    ring
  rw [hS6, h12, h24, hS3, h12]
  ring

/-- **Квадратичная сумма Гаусса, p = 7.**  Для примитивного корня ζ:
(2λ_1 + 1)² = G² = −7, т.е. λ_1 = (−1 ± √−7)/2.  Тождество
(2(ζ+ζ²+ζ⁴)+1)² + 7 = (4ζ²−4ζ+8)·Φ_7(ζ) проверяется кольцом, Φ_7(ζ)=0. -/
theorem paley_gauss_p7 (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 7) :
    (2 * paleySum 7 ζ 1 + 1) ^ 2 = -7 := by
  have hΦ : ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num : 1 < 7)
    simpa [Finset.sum_range_succ] using this
  rw [paleySum_p7_one]
  have key : (2 * (ζ + ζ ^ 2 + ζ ^ 4) + 1) ^ 2 + 7 =
      (4 * ζ ^ 2 - 4 * ζ + 8) *
        (ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) := by
    ring
  rw [hΦ, mul_zero] at key
  exact eq_neg_of_add_eq_zero_left key

/-- λ_1 при p = 11: сумма по QR(11) = {1,3,4,5,9}. -/
theorem paleySum_p11_one (ζ : ℂ) :
    paleySum 11 ζ 1 = ζ + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 9 := by
  have hqr : qrNat 11 = [1, 3, 4, 5, 9] := by decide
  rw [paleySum, hqr]
  simp
  ring

/-- **Квадратичная сумма Гаусса, p = 11.**  (2λ_1 + 1)² = −11. -/
theorem paley_gauss_p11 (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11) :
    (2 * paleySum 11 ζ 1 + 1) ^ 2 = -11 := by
  have hΦ : ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
      ζ ^ 10 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num : 1 < 11)
    simpa [Finset.sum_range_succ] using this
  rw [paleySum_p11_one]
  have key : (2 * (ζ + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 9) + 1) ^ 2 + 11 =
      (4 * ζ ^ 8 - 4 * ζ ^ 7 + 8 * ζ ^ 4 - 8 * ζ + 12) *
        (ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
          ζ ^ 10) := by
    ring
  rw [hΦ, mul_zero] at key
  exact eq_neg_of_add_eq_zero_left key

/-- λ_1 при p = 19: сумма по QR(19) = {1,4,5,6,7,9,11,16,17}. -/
theorem paleySum_p19_one (ζ : ℂ) :
    paleySum 19 ζ 1 = ζ + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 9 + ζ ^ 11 + ζ ^ 16 + ζ ^ 17 := by
  have hqr : qrNat 19 = [1, 4, 5, 6, 7, 9, 11, 16, 17] := by decide
  rw [paleySum, hqr]
  simp
  ring

/-- **Квадратичная сумма Гаусса, p = 19.**  (2λ_1 + 1)² = −19. -/
theorem paley_gauss_p19 (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 19) :
    (2 * paleySum 19 ζ 1 + 1) ^ 2 = -19 := by
  have hΦ : ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
      ζ ^ 10 + ζ ^ 11 + ζ ^ 12 + ζ ^ 13 + ζ ^ 14 + ζ ^ 15 + ζ ^ 16 + ζ ^ 17 +
      ζ ^ 18 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num : 1 < 19)
    simpa [Finset.sum_range_succ] using this
  rw [paleySum_p19_one]
  have key : (2 * (ζ + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 9 + ζ ^ 11 + ζ ^ 16 + ζ ^ 17) + 1) ^ 2 +
      19 =
      (4 * ζ ^ 16 + 4 * ζ ^ 15 - 4 * ζ ^ 14 - 4 * ζ ^ 13 + 8 * ζ ^ 10 + 8 * ζ ^ 5 +
        4 * ζ ^ 4 - 4 * ζ ^ 3 - 16 * ζ + 20) *
        (ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
          ζ ^ 10 + ζ ^ 11 + ζ ^ 12 + ζ ^ 13 + ζ ^ 14 + ζ ^ 15 + ζ ^ 16 + ζ ^ 17 +
          ζ ^ 18) := by
    ring
  rw [hΦ, mul_zero] at key
  exact eq_neg_of_add_eq_zero_left key

/-- λ_1 при p = 23: сумма по QR(23). -/
theorem paleySum_p23_one (ζ : ℂ) :
    paleySum 23 ζ 1 = ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 6 + ζ ^ 8 + ζ ^ 9 + ζ ^ 12 + ζ ^ 13 +
      ζ ^ 16 + ζ ^ 18 := by
  have hqr : qrNat 23 = [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] := by decide
  rw [paleySum, hqr]
  simp
  ring

/-- **Квадратичная сумма Гаусса, p = 23.**  (2λ_1 + 1)² = −23. -/
theorem paley_gauss_p23 (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 23) :
    (2 * paleySum 23 ζ 1 + 1) ^ 2 = -23 := by
  have hΦ : ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
      ζ ^ 10 + ζ ^ 11 + ζ ^ 12 + ζ ^ 13 + ζ ^ 14 + ζ ^ 15 + ζ ^ 16 + ζ ^ 17 + ζ ^ 18 +
      ζ ^ 19 + ζ ^ 20 + ζ ^ 21 + ζ ^ 22 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num : 1 < 23)
    simpa [Finset.sum_range_succ] using this
  rw [paleySum_p23_one]
  have key : (2 * (ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 6 + ζ ^ 8 + ζ ^ 9 + ζ ^ 12 + ζ ^ 13 +
        ζ ^ 16 + ζ ^ 18) + 1) ^ 2 + 23 =
      (4 * ζ ^ 14 - 4 * ζ ^ 13 + 8 * ζ ^ 12 - 8 * ζ ^ 11 + 4 * ζ ^ 10 + 4 * ζ ^ 9 +
        4 * ζ ^ 4 + 4 * ζ ^ 3 + 4 * ζ ^ 2 - 20 * ζ + 24) *
        (ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 + ζ ^ 8 + ζ ^ 9 +
          ζ ^ 10 + ζ ^ 11 + ζ ^ 12 + ζ ^ 13 + ζ ^ 14 + ζ ^ 15 + ζ ^ 16 + ζ ^ 17 + ζ ^ 18 +
          ζ ^ 19 + ζ ^ 20 + ζ ^ 21 + ζ ^ 22) := by
    ring
  rw [hΦ, mul_zero] at key
  exact eq_neg_of_add_eq_zero_left key

-- ============================================================
-- §5. ГРАНИЦА РАМАНУДЖАНА
-- ============================================================

/-- **Граница Рамануджана (квадратичная форма).**  Для p ≥ 5:
|λ|² = ((√p+1)/2)² ≤ 2p − 6 = (2√((p−3)/2))² = (2√(d−1))², d = (p−1)/2.
Доказательство: 2√p ≤ p + 1 (из (√p−1)² ≥ 0). -/
theorem ramanujan_bound_sq (p : ℝ) (hp : 5 ≤ p) :
    ((Real.sqrt p + 1) / 2) ^ 2 ≤ 2 * p - 6 := by
  nlinarith [sq_nonneg (Real.sqrt p - 1), Real.sq_sqrt (by linarith : (0 : ℝ) ≤ p),
    Real.sqrt_nonneg p]

/-- **Граница Рамануджана (без квадратов).**  (√p+1)/2 ≤ 2√((p−3)/2) для p ≥ 5. -/
theorem ramanujan_bound (p : ℝ) (hp : 5 ≤ p) :
    (Real.sqrt p + 1) / 2 ≤ 2 * Real.sqrt ((p - 3) / 2) := by
  have h2 : (0 : ℝ) ≤ (p - 3) / 2 := by linarith
  have hb : (2 * Real.sqrt ((p - 3) / 2)) ^ 2 = 2 * p - 6 := by
    rw [mul_pow, Real.sq_sqrt h2]
    ring
  have hsq : ((Real.sqrt p + 1) / 2) ^ 2 ≤ (2 * Real.sqrt ((p - 3) / 2)) ^ 2 := by
    rw [hb]
    exact ramanujan_bound_sq p hp
  have hle := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hle
  exact hle

theorem ramanujan_p7 : ((Real.sqrt 7 + 1) / 2) ^ 2 ≤ 8 := by
  have h := ramanujan_bound_sq 7 (by norm_num)
  norm_num at h
  exact h

theorem ramanujan_p11 : ((Real.sqrt 11 + 1) / 2) ^ 2 ≤ 16 := by
  have h := ramanujan_bound_sq 11 (by norm_num)
  norm_num at h
  exact h

theorem ramanujan_p19 : ((Real.sqrt 19 + 1) / 2) ^ 2 ≤ 32 := by
  have h := ramanujan_bound_sq 19 (by norm_num)
  norm_num at h
  exact h

theorem ramanujan_p23 : ((Real.sqrt 23 + 1) / 2) ^ 2 ≤ 40 := by
  have h := ramanujan_bound_sq 23 (by norm_num)
  norm_num at h
  exact h

/-- Витрина не-квадратной формы для p = 7: (√7+1)/2 ≤ 2√2. -/
theorem ramanujan_p7_sqrt : (Real.sqrt 7 + 1) / 2 ≤ 2 * Real.sqrt 2 := by
  have h := ramanujan_bound 7 (by norm_num)
  norm_num at h
  exact h

/-- Витрина графов Пэли q = 17 (q ≡ 1 mod 4, d = 8): |λ| = (√17+1)/2,
граница Рамануджана 2√(d−1) = 2√7; проверяем (√17+1)/2 ≤ 2√7. -/
theorem ramanujan_p17 : ((Real.sqrt 17 + 1) / 2) ^ 2 ≤ (2 * Real.sqrt 7) ^ 2 := by
  have h := ramanujan_bound_sq 17 (by norm_num)
  norm_num at h
  have h2 : (2 * Real.sqrt 7) ^ 2 = 28 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  rw [h2]
  exact h

end Paley
