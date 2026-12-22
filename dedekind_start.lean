/-
  ath/lean/dedekind_start.lean — DEDEKIND-START (фундамент дедекиндовых сумм).

  Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732.  Namespace: DedekindStart.
  Среда: `lake env lean dedekind_start.lean` (точечные импорты, olean-кэш mathlib).

  МАТЕМАТИКА.
  Дедекиндова сумма:  s(m, n) = Σ_{k=1}^{n−1} ((k/n)) · ((m·k/n)),
  где ((x)) — пилообразная функция Радемахера:
        ((x)) = x − ⌊x⌋ − 1/2  при x ∉ ℤ,   ((x)) = 0  при x ∈ ℤ.

  РЕАЛИЗАЦИЯ (по mod-классам).  Пусть r = a % n ∈ {0, …, n−1} — обычный
  неотрицательный вычет (Int.emod).  Тогда
        ((a/n)) = 0                при r = 0,
        ((a/n)) = r/n − 1/2        при r ≠ 0,
  поскольку при r ≠ 0: a/n = ⌊a/n⌋ + r/n, значит a/n − ⌊a/n⌋ − 1/2 = r/n − 1/2.
  Это и есть определение `saw` (сверено численно с x − ⌊x⌋ − 1/2 для
  a ∈ [−20,20], n ∈ [1,11] — python/Fraction, полное совпадение).

  СТАТУС: 0 sorry.  Доказано здесь (rc=0):
    * `saw` и её свойства: периодичность (a ↦ a+n), сдвиг на кратное n,
      нечётность (−a), нули при n ∣ a, оценка |saw| ≤ 1/2,
      значение на 0 < a < n;
    * `dedekindSum` и свойства: s(0,n) = 0; s(m+n,n) = s(m,n);
      s(−m,n) = −s(m,n); s(m mod n, n) = s(m,n); s(n−m,n) = −s(m,n);
    * главная формула: s(1,n) = (n−1)(n−2)/(12n) для всех n : ℕ
      (`dedekindSum_basic`), включая n = 0 (тривиальный случай).
  ВЗАИМНОСТЬ (reciprocity) ДОКАЗАНА в этой волне: §§7-10 (комбинаторное ядро
  σ(m,n) = Σ_T(mj−ni), рекурсия Евклида и индукция); главный результат —
  `dedekindSum_reciprocity` (m, n : ℤ, взаимно просты и положительны).

  ЧИСЛЕННЫЕ СВЕРКИ (python3/Fraction, все совпали):
    saw(n,a) = x − ⌊x⌋ − 1/2 (x = a/n, 0 при x ∈ ℤ):  a ∈ [−20,20], n ∈ [1,11];
    s(1,n) = (n−1)(n−2)/(12n):  n = 2..10 (таблица в разделе 5);
    s(m+n,n) = s(m,n), s(−m,n) = −s(m,n), s(m mod n,n) = s(m,n),
    s(n−m,n) = −s(m,n), s(0,n) = 0, |saw(n,a)| ≤ 1/2:  m ∈ [−7,7], n ∈ [1,9];
    взаимность s(m,n)+s(n,m) = −1/4 + (m²+n²+1)/(12mn):  взаимно простые
    m,n ∈ [1,11] — 0 расхождений (проверка формулы из раздела 6).
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open Finset

namespace DedekindStart

/-! ## 1. Пилообразная функция Радемахера -/

/-- `saw n a = ((a/n))` — пилообразная функция Радемахера на `a/n`,
вычисленная через стандартный неотрицательный вычет `Int.emod`:
если `r = a % n ∈ {0, …, n−1}`, то значение равно `0` при `r = 0` и `r/n − 1/2` иначе.

Замечание: при `n = 0` определение вырождено (`a % 0 = a`, деление на 0 в ℚ = 0),
поэтому содержательные леммы о `saw` формулируются с гипотезой `0 < n`. -/
def saw (n : ℕ) (a : ℤ) : ℚ :=
  if a % (n : ℤ) = 0 then 0 else ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) - 1 / 2

/-- `saw` зануляется на кратных: `n ∣ a → ((a/n)) = 0`. -/
lemma saw_of_dvd (n : ℕ) (a : ℤ) (h : (n : ℤ) ∣ a) : saw n a = 0 := by
  simp [saw, Int.dvd_iff_emod_eq_zero.mp h]

/-- Периодичность: `((a + n)/n)) = ((a/n))`. -/
lemma saw_add_n (n : ℕ) (a : ℤ) : saw n (a + n) = saw n a := by
  unfold saw
  rw [Int.add_emod_right]

/-- Сдвиг на любое кратное `n`: `((a + n·j)/n)) = ((a/n))`. -/
lemma saw_add_mul (n : ℕ) (a j : ℤ) : saw n (a + (n : ℤ) * j) = saw n a := by
  unfold saw
  rw [Int.add_mul_emod_self_left]

/-- Нечётность пилообразной функции: `((−a/n)) = −((a/n))` (для `0 < n`). -/
lemma saw_neg (n : ℕ) (hn : 0 < n) (a : ℤ) : saw n (-a) = - saw n a := by
  unfold saw
  by_cases h : a % (n : ℤ) = 0
  · have hneg : (-a) % (n : ℤ) = 0 :=
      Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr (Int.dvd_iff_emod_eq_zero.mpr h))
    simp only [h, hneg, ↓reduceIte]
    norm_num
  · have hneg : (-a) % (n : ℤ) ≠ 0 := fun hc =>
      h (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mp (Int.dvd_iff_emod_eq_zero.mpr hc)))
    have hdvd : ¬ (n : ℤ) ∣ a := fun hd =>
      hneg (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr hd))
    simp only [h, hneg, ↓reduceIte]
    rw [Int.neg_emod, ite_eq_right hdvd, Int.natAbs_natCast]
    push_cast
    rw [sub_div, div_self]
    · ring
    · exact_mod_cast (ne_of_gt hn)

/-- Оценка: `|((a/n))| ≤ 1/2` (для `0 < n`). -/
lemma saw_abs_le (n : ℕ) (hn : 0 < n) (a : ℤ) : |saw n a| ≤ 1 / 2 := by
  by_cases h : a % (n : ℤ) = 0
  · simp [saw, h]
  · have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hr0 : (0 : ℤ) ≤ a % (n : ℤ) := Int.emod_nonneg a hnz
    have hrn : a % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hn)
    have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    simp only [saw, h, ↓reduceIte]
    rw [abs_le]
    constructor
    · have hge : (0 : ℚ) ≤ ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) :=
        div_nonneg (by exact_mod_cast hr0) hnq.le
      linarith
    · have hle : ((a % (n : ℤ) : ℤ) : ℚ) / (n : ℚ) ≤ 1 := by
        rw [div_le_one hnq]
        exact_mod_cast hrn.le
      linarith

/-- Значение `saw` на интервале `0 < a < n`: `((a/n)) = a/n − 1/2`. -/
lemma saw_eq_of_pos_lt (n : ℕ) {a : ℤ} (ha0 : 0 < a) (han : a < (n : ℤ)) :
    saw n a = (a : ℚ) / (n : ℚ) - 1 / 2 := by
  unfold saw
  rw [Int.emod_eq_of_lt ha0.le han]
  simp [ne_of_gt ha0]

/-- Лемма о вычете произведения: `((m % n)·k) % n = (m·k) % n`. -/
lemma emod_mul_mod_left (m k n : ℤ) : (m % n * k) % n = (m * k) % n := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, ← sub_mul]
  have h : m % n - m = -(n * (m / n)) := by
    have := Int.mul_ediv_add_emod m n
    linarith
  rw [h]
  exact dvd_mul_of_dvd_left (Int.dvd_neg.mpr (dvd_mul_right n (m / n))) k

/-- `saw` зависит только от класса вычета: `((m·k/n)) = (((m % n)·k)/n))`. -/
lemma saw_mul_mod (n : ℕ) (m k : ℤ) : saw n (m * k) = saw n ((m % (n : ℤ)) * k) := by
  unfold saw
  rw [← emod_mul_mod_left]

/-! ## 2. Дедекиндова сумма и её базовые свойства -/

/-- Дедекиндова сумма `s(m, n) = Σ_{k=1}^{n−1} ((k/n))·((m·k/n))` (для `n : ℤ`;
при `n ≤ 0` сумма пуста и равна 0). -/
def dedekindSum (m n : ℤ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (n.toNat - 1), saw n.toNat (k : ℤ) * saw n.toNat (m * (k : ℤ))

/-- `s(0, n) = 0`: все слагаемые содержат `((0·k/n)) = ((0)) = 0`. -/
lemma dedekindSum_zero (n : ℤ) : dedekindSum 0 n = 0 := by
  simp [dedekindSum, saw]

/-- Периодичность по первому аргументу: `s(m + n, n) = s(m, n)`.
(При `n ≤ 0` обе суммы пусты.) -/
lemma dedekindSum_period (m n : ℤ) : dedekindSum (m + n) n = dedekindSum m n := by
  by_cases hn : 0 < n
  · have htoNat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
    unfold dedekindSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h1 : (m + n) * (k : ℤ) = m * (k : ℤ) + (n.toNat : ℤ) * (k : ℤ) := by
      rw [htoNat]; ring
    rw [h1, saw_add_mul]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-- Нечётность по первому аргументу: `s(−m, n) = −s(m, n)`. -/
lemma dedekindSum_neg (m n : ℤ) : dedekindSum (-m) n = - dedekindSum m n := by
  by_cases hn : 0 < n
  · have hN : 0 < n.toNat := by
      have : (0 : ℤ) < (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn.le]; exact hn
      exact_mod_cast this
    unfold dedekindSum
    trans ∑ k ∈ Finset.Icc 1 (n.toNat - 1), -(saw n.toNat (k : ℤ) * saw n.toNat (m * (k : ℤ)))
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [show (-m) * (k : ℤ) = -(m * (k : ℤ)) by ring, saw_neg n.toNat hN (m * (k : ℤ))]
      ring
    · rw [Finset.sum_neg_distrib]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-- Редукция по модулю: `s(m mod n, n) = s(m, n)`. -/
lemma dedekindSum_mod (m n : ℤ) : dedekindSum (m % n) n = dedekindSum m n := by
  by_cases hn : 0 < n
  · have htoNat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
    have hm : m % n = m % (n.toNat : ℤ) := by
      conv_lhs => rw [← htoNat]
    unfold dedekindSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hm, saw_mul_mod n.toNat m (k : ℤ)]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-- Симметрия-отражение: `s(n − m, n) = −s(m, n)` (численно: верно для всех n,
в частности для нечётных n; для нечётного n это отражение k ↦ n − k
в сумме). Эквивалентно `s(−m, n) = −s(m, n)` с учётом периодичности. -/
lemma dedekindSum_reflect (m n : ℤ) : dedekindSum (n - m) n = - dedekindSum m n := by
  by_cases hn : 0 < n
  · have hN : 0 < n.toNat := by
      have : (0 : ℤ) < (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn.le]; exact hn
      exact_mod_cast this
    have htoNat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
    unfold dedekindSum
    trans ∑ k ∈ Finset.Icc 1 (n.toNat - 1), -(saw n.toNat (k : ℤ) * saw n.toNat (m * (k : ℤ)))
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have h1 : (n - m) * (k : ℤ) = -(m * (k : ℤ)) + (n.toNat : ℤ) * (k : ℤ) := by
        rw [htoNat]; ring
      rw [h1, saw_add_mul, saw_neg n.toNat hN (m * (k : ℤ))]
      ring
    · rw [Finset.sum_neg_distrib]
  · have h0 : n.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hn)
    unfold dedekindSum
    rw [h0]
    simp

/-! ## 3. Вспомогательные суммы (`k = 1..m`) -/

/-- `Σ_{k=1}^{m} k = m(m+1)/2` в ℚ. -/
lemma sum_range_succ_val (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℚ) + 1) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- `Σ_{k=1}^{m} k² = m(m+1)(2m+1)/6` в ℚ. -/
lemma sum_range_succ_sq (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℚ) + 1) ^ 2
      = (m : ℚ) * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Ключевая сумма: `Σ_{j=0}^{n−2} (j+1)/n − 1/2)² = (n−1)(n−2)/(12n)`. -/
lemma sum_range_centered_sq (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n - 1), (((j : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2
      = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hsucc : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by rw [hsub]; ring
  calc ∑ j ∈ Finset.range (n - 1), (((j : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2
      = ∑ j ∈ Finset.range (n - 1), ((1 / (n : ℚ)) ^ 2 * ((j : ℚ) + 1) ^ 2
          - (1 / (n : ℚ)) * ((j : ℚ) + 1) + 1 / 4) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = (1 / (n : ℚ)) ^ 2 * (∑ j ∈ Finset.range (n - 1), ((j : ℚ) + 1) ^ 2)
        - (1 / (n : ℚ)) * (∑ j ∈ Finset.range (n - 1), ((j : ℚ) + 1))
        + ((n - 1 : ℕ) : ℚ) * (1 / 4) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
        rw [sum_range_succ_sq, sum_range_succ_val, hsucc, hsub]
        field_simp
        ring

/-! ## 4. Главная формула: `s(1, n) = (n−1)(n−2)/(12n)` -/

/-- Знаменитая формула для `m = 1`:
`s(1, n) = (n−1)(n−2)/(12n)` для всех `n : ℕ` (при `n = 0` обе части — 0).

Вывод: при `1 ≤ k ≤ n−1` имеем `((k/n)) = k/n − 1/2`, поэтому
`s(1,n) = Σ_{k=1}^{n−1} (k/n − 1/2)²
        = (1/n²)Σk² − (1/n)Σk + (n−1)/4
        = (n−1)(2n−1)/(6n) − (n−1)/2 + (n−1)/4
        = (n−1)(n−2)/(12n)`. -/
theorem dedekindSum_basic (n : ℕ) :
    dedekindSum 1 (n : ℤ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / (12 * (n : ℚ)) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · rw [hn0]
    norm_num [dedekindSum, saw]
  · have hI : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      exact ⟨fun h => ⟨h.1, (Nat.le_sub_one_iff_lt hn).mp h.2⟩,
             fun h => ⟨h.1, (Nat.le_sub_one_iff_lt hn).mpr h.2⟩⟩
    have hcalc : dedekindSum 1 (n : ℤ)
        = ∑ k ∈ Finset.range (n - 1), (((k : ℚ) + 1) / (n : ℚ) - 1 / 2) ^ 2 := by
      unfold dedekindSum
      rw [Int.toNat_natCast, hI, Finset.sum_Ico_eq_sum_range]
      simp only [one_mul]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : 1 + k < n := by
        have := Finset.mem_range.mp hk
        omega
      have h1 : (0 : ℤ) < ((1 + k : ℕ) : ℤ) := by positivity
      have h2 : ((1 + k : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hk'
      rw [saw_eq_of_pos_lt n h1 h2]
      push_cast
      ring
    rw [hcalc, sum_range_centered_sq n hn]

/-! ## 5. Численная таблица (python3/Fraction, сверено)

  n :  s(1,n)      (n−1)(n−2)/(12n)
  2 :  0           0
  3 :  1/18        1/18
  4 :  1/8         1/8
  5 :  1/5         1/5
  6 :  5/18        5/18
  7 :  5/14        5/14
  8 :  7/16        7/16
  9 :  14/27       14/27
  10:  3/5         3/5

  Значения s(1,n) воспроизведены и в Lean (decide/simp/norm_num, см. ниже).
-/

example : dedekindSum 1 3 = 1 / 18 := by
  rw [dedekindSum, show Int.toNat 3 = 3 from rfl, show (3 : ℕ) - 1 = 2 from by decide]
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  simp
  norm_num [saw]
example : dedekindSum 1 2 = 0 := by
  rw [dedekindSum, show Int.toNat 2 = 2 from rfl, show (2 : ℕ) - 1 = 1 from by decide]
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  simp
  norm_num [saw]
example : dedekindSum 1 4 = 1 / 8 := by
  rw [dedekindSum, show Int.toNat 4 = 4 from rfl, show (4 : ℕ) - 1 = 3 from by decide]
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  simp
  norm_num [saw]
example : dedekindSum 1 5 = 1 / 5 := by
  rw [dedekindSum, show Int.toNat 5 = 5 from rfl, show (5 : ℕ) - 1 = 4 from by decide]
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  simp
  norm_num [saw]
example : dedekindSum 1 7 = 5 / 14 := by
  rw [dedekindSum, show Int.toNat 7 = 7 from rfl, show (7 : ℕ) - 1 = 6 from by decide]
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  simp
  norm_num [saw]
example : dedekindSum 1 10 = 3 / 5 := by
  rw [dedekindSum, show Int.toNat 10 = 10 from rfl, show (10 : ℕ) - 1 = 9 from by decide]
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  simp
  norm_num [saw]

/-! ## 6. Взаимность (reciprocity): план волны (реализовано в §§7-10)

  Для взаимно простых `m, n > 0` (классика: Dedekind, Rademacher):

      s(m, n) + s(n, m)  =  −1/4 + (m² + n² + 1) / (12·m·n).

  Точная формулировка для формализации (заготовка, БЕЗ sorry в этом файле):

      theorem dedekindSum_reciprocity (m n : ℤ) (hm : 0 < m) (hn : 0 < n)
          (hcop : IsCoprime m n) :
          dedekindSum m n + dedekindSum n m
            = -1/4 + ((m : ℚ)^2 + (n : ℚ)^2 + 1) / (12 * (m : ℚ) * (n : ℚ))

  Численная сверка (python/Fraction): взаимно простые m,n ∈ [1,11] — 0 расхождений;
  например s(2,3) + s(3,2) = −1/18 = −1/4 + 14/72 (и в Lean, norm_num):

  example : dedekindSum 2 3 + dedekindSum 3 2
      = -1 / 4 + ((2 : ℚ) ^ 2 + (3 : ℚ) ^ 2 + 1) / (12 * 2 * 3) := by
    rw [dedekindSum, dedekindSum,
      show Int.toNat 3 = 3 from rfl, show (3 : ℕ) - 1 = 2 from by decide,
      show Int.toNat 2 = 2 from rfl, show (2 : ℕ) - 1 = 1 from by decide]
    repeat rw [Finset.sum_Icc_succ_top (by decide)]
    simp
    norm_num [saw]

  План штурма (для variance-формул Girstmair):
  (i)   периодичность / редукция по модулю — есть (`dedekindSum_period`, `dedekindSum_mod`);
  (ii)  «reciprocity by counting»: s(m,n) + s(n,m) пересчитывается через решёточные
        точки в прямоугольнике m × n (классическое доказательство из трёх подсчётов);
  (iii) вспомогательные симметрии: Σ_{k=1}^{n−1} saw n k = 0, квадратичные суммы
        saw-произведений (леммы `saw_*` раздела 1 — база для них);
  (iv)  далее: variance-формулы Girstmair (s(h, n) через числа классов / подходящие дроби).
-/

-- Численная сверка экземпляра взаимности прямо в Lean (m = 2, n = 3):
example : dedekindSum 2 3 + dedekindSum 3 2
    = -1 / 4 + ((2 : ℚ) ^ 2 + (3 : ℚ) ^ 2 + 1) / (12 * 2 * 3) := by
  rw [dedekindSum, dedekindSum,
    show Int.toNat 3 = 3 from rfl, show (3 : ℕ) - 1 = 2 from by decide,
    show Int.toNat 2 = 2 from rfl, show (2 : ℕ) - 1 = 1 from by decide]
  repeat rw [Finset.sum_Icc_succ_top (by decide)]
  simp
  norm_num [saw]

lemma icc_one_eq_ico (a : ℕ) : Finset.Icc 1 (a - 1) = Finset.Ico 1 a := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

lemma sum_icc_one_eq_range (a : ℕ) (f : ℕ → ℚ) :
    (∑ s ∈ Finset.Icc 1 (a - 1), f s) = ∑ k ∈ Finset.range (a - 1), f (k + 1) := by
  rw [icc_one_eq_ico, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl (fun k _ => by rw [Nat.add_comm])

lemma sum_icc_one_to (q : ℕ) (f : ℕ → ℚ) :
    (∑ t ∈ Finset.Icc 1 q, f t) = ∑ k ∈ Finset.range q, f (k + 1) := by
  have h : Finset.Icc 1 q = Finset.Ico 1 (q + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl (fun k _ => by rw [Nat.add_comm])

lemma sum_icc_one_id (q : ℕ) : (∑ t ∈ Finset.Icc 1 q, (t : ℚ)) = (q : ℚ) * ((q : ℚ) + 1) / 2 := by
  rw [sum_icc_one_to]
  have h2 : (∑ k ∈ Finset.range q, (↑(k + 1) : ℚ)) = ∑ k ∈ Finset.range q, ((k : ℚ) + 1) :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_val]

lemma sum_icc_one_sq (q : ℕ) :
    (∑ t ∈ Finset.Icc 1 q, (t : ℚ) ^ 2) = (q : ℚ) * ((q : ℚ) + 1) * (2 * (q : ℚ) + 1) / 6 := by
  rw [sum_icc_one_to]
  have h2 : (∑ k ∈ Finset.range q, (↑(k + 1) : ℚ) ^ 2) = ∑ k ∈ Finset.range q, ((k : ℚ) + 1) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_sq]

lemma sum_icc_pred_id (a : ℕ) (ha : 1 ≤ a) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ)) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
  rw [sum_icc_one_eq_range]
  have h2 : (∑ k ∈ Finset.range (a - 1), (↑(k + 1) : ℚ))
      = ∑ k ∈ Finset.range (a - 1), ((k : ℚ) + 1) :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_val]
  have h : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  rw [h]; ring

lemma sum_icc_pred_sq (a : ℕ) (ha : 1 ≤ a) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ) ^ 2)
      = (a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6 := by
  rw [sum_icc_one_eq_range]
  have h2 : (∑ k ∈ Finset.range (a - 1), (↑(k + 1) : ℚ) ^ 2)
      = ∑ k ∈ Finset.range (a - 1), ((k : ℚ) + 1) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [h2, sum_range_succ_sq]
  have h : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  rw [h]; ring

lemma sum_icc_pred_id_nat (a : ℕ) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ)) = (((a - 1) * a : ℕ) : ℚ) / 2 := by
  rcases Nat.eq_zero_or_pos a with h | ha
  · subst h; simp
  · rw [sum_icc_pred_id a ha]
    have h : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
    rw [Nat.cast_mul, h]
    ring

lemma card_Icc_one (a : ℕ) : (Finset.Icc 1 (a - 1)).card = a - 1 := by
  have himg : Finset.Icc 1 (a - 1) = (Finset.range (a - 1)).image (fun k => k + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [himg, Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]

def qval (a b s : ℕ) : ℚ := (((b * s) / a : ℕ) : ℚ)

def stair (a b : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 (a - 1),
    (qval a b s * (b * s) - (a : ℚ) * qval a b s * (qval a b s + 1) / 2)

def gapS (a b : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
    (if a * t < b * s then ((b * s - a * t : ℕ) : ℚ) else 0)

def sylv (a b : ℕ) : ℚ :=
  ((a : ℚ) - 1) * ((b : ℚ) - 1) * (2 * (a : ℚ) * (b : ℚ) - (a : ℚ) - (b : ℚ) - 1) / 12

lemma stair_eq_gapS (a b : ℕ) (hcop : Nat.Coprime a b) (hb : 1 ≤ b) :
    stair a b = gapS a b := by
  unfold stair gapS qval
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hs2 : s ≤ a - 1 := (Finset.mem_Icc.mp hs).2
  have hsa : s < a := by omega
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hndvd : ¬ a ∣ b * s := by
    intro hd
    have h1 : a ∣ s := hcop.dvd_of_dvd_mul_left hd
    have h0 : s = 0 := Nat.eq_zero_of_dvd_of_lt h1 hsa
    omega
  have hset : (Finset.Icc 1 (b - 1)).filter (fun t => a * t < b * s)
      = Finset.Icc 1 ((b * s) / a) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ht1, _⟩, hlt⟩
      refine ⟨ht1, ?_⟩
      rw [Nat.le_div_iff_mul_le ha0]
      rw [Nat.mul_comm]
      exact hlt.le
    · rintro ⟨ht1, hq⟩
      refine ⟨⟨ht1, ?_⟩, ?_⟩
      · have h2 : (b * s) / a < b := by
          rw [Nat.div_lt_iff_lt_mul ha0]
          exact Nat.mul_lt_mul_of_pos_left hsa hb0
        omega
      · have hle : t * a ≤ b * s := (Nat.le_div_iff_mul_le ha0).mp hq
        have hle' : a * t ≤ b * s := by rw [Nat.mul_comm a t]; exact hle
        have hne : t * a ≠ b * s := by
          intro heq
          exact hndvd ⟨t, by rw [← heq, Nat.mul_comm]⟩
        have hne' : a * t ≠ b * s := by rw [Nat.mul_comm a t]; exact hne
        exact lt_of_le_of_ne hle' hne'
  rw [← Finset.sum_filter, hset]
  have hterm : ∀ t ∈ Finset.Icc 1 ((b * s) / a),
      (((b * s - a * t : ℕ)) : ℚ) = (b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ) := by
    intro t ht
    have htq : t ≤ (b * s) / a := (Finset.mem_Icc.mp ht).2
    have hle : t * a ≤ b * s := (Nat.le_div_iff_mul_le ha0).mp htq
    have hle' : a * t ≤ b * s := by rw [Nat.mul_comm a t]; exact hle
    rw [Nat.cast_sub hle']
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, sum_icc_one_id]
  have hcard : (Finset.Icc 1 ((b * s) / a)).card = (b * s) / a := by
    have himg : Finset.Icc 1 ((b * s) / a) = (Finset.range ((b * s) / a)).image (fun k => k + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himg, Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]
  rw [hcard]
  simp only [nsmul_eq_mul]
  ring

lemma gapS_comm (a b : ℕ) : gapS a b = gapS b a := by
  have hpt : ∀ s t : ℕ,
      (if a * t < b * s then ((b * s - a * t : ℕ) : ℚ) else 0)
        = ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ))
          + (if b * s < a * t then ((a * t - b * s : ℕ) : ℚ) else 0) := by
    intro s t
    rcases lt_trichotomy (a * t) (b * s) with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]
      rw [Nat.cast_sub h.le]
      push_cast
      ring
    · rw [if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h.ge)]
      have hcast : ((b : ℚ) * (s : ℚ)) = (a : ℚ) * (t : ℚ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, h]
      rw [hcast]
      ring
    · rw [if_neg (not_lt.mpr h.le), if_pos h]
      rw [Nat.cast_sub (le_of_lt h)]
      push_cast
      ring
  have hzero : (∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
      ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ))) = 0 := by
    have hinner : ∀ s : ℕ, (∑ t ∈ Finset.Icc 1 (b - 1), ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ)))
        = ((b - 1 : ℕ) : ℚ) * ((b : ℚ) * (s : ℚ)) - (a : ℚ) * (∑ t ∈ Finset.Icc 1 (b - 1), (t : ℚ)) := by
      intro s
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
      rw [nsmul_eq_mul, show ((Finset.Icc 1 (b - 1)).card : ℚ) = ((b - 1 : ℕ) : ℚ) from by
        rw [card_Icc_one]]
    rw [Finset.sum_congr rfl (fun s _ => hinner s)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [sum_icc_pred_id_nat a, sum_icc_pred_id_nat b]
    rw [nsmul_eq_mul, show ((Finset.Icc 1 (a - 1)).card : ℚ) = ((a - 1 : ℕ) : ℚ) from by
      rw [card_Icc_one]]
    push_cast
    ring
  calc gapS a b
      = ∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
          (((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ))
            + (if b * s < a * t then ((a * t - b * s : ℕ) : ℚ) else 0)) := by
        unfold gapS
        exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => hpt s t))
    _ = (∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
          ((b : ℚ) * (s : ℚ) - (a : ℚ) * (t : ℚ)))
        + (∑ s ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc 1 (b - 1),
          (if b * s < a * t then ((a * t - b * s : ℕ) : ℚ) else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ = gapS b a := by
        rw [hzero, zero_add]
        unfold gapS
        rw [Finset.sum_comm]

lemma sylv_comm (a b : ℕ) : sylv a b = sylv b a := by
  unfold sylv; ring

lemma sylv_step (a c : ℕ) :
    sylv a (c + a) - sylv a c
      = ((a : ℚ) - 1) * (a : ℚ) * ((c : ℚ) * (2 * (a : ℚ) - 1) + (a : ℚ) * ((a : ℚ) - 2)) / 6 := by
  unfold sylv; push_cast; ring

lemma sum_icc_pred_mul_self (a : ℕ) (ha : 1 ≤ a) :
    (∑ s ∈ Finset.Icc 1 (a - 1), (s : ℚ) * (s : ℚ))
      = (a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6 := by
  rw [← sum_icc_pred_sq a ha]
  exact Finset.sum_congr rfl (fun s _ => by ring)

lemma stair_step (a c : ℕ) (ha : 1 ≤ a) :
    stair a (c + a) = stair a c
      + ((a : ℚ) - 1) * (a : ℚ) * ((c : ℚ) * (2 * (a : ℚ) - 1) + (a : ℚ) * ((a : ℚ) - 2)) / 6 := by
  have ha0 : 0 < a := by omega
  have hdiv : ∀ s : ℕ, ((c + a) * s) / a = (c * s) / a + s := by
    intro s
    have h1 : (c + a) * s = c * s + s * a := by ring
    rw [h1, Nat.add_mul_div_right _ _ ha0]
  have hterm : ∀ s : ℕ,
      qval a (c + a) s * (((c + a : ℕ) : ℚ) * (s : ℚ))
          - (a : ℚ) * qval a (c + a) s * (qval a (c + a) s + 1) / 2
        = (qval a c s * ((c : ℚ) * (s : ℚ)) - (a : ℚ) * qval a c s * (qval a c s + 1) / 2)
          + ((c : ℚ) * (s : ℚ) * (s : ℚ) + (a : ℚ) / 2 * ((s : ℚ) * (s : ℚ) - (s : ℚ))) := by
    intro s
    have hq : qval a (c + a) s = qval a c s + (s : ℚ) := by
      unfold qval
      rw [hdiv s]
      push_cast
      ring
    rw [hq]
    push_cast
    ring
  have hquad : (∑ s ∈ Finset.Icc 1 (a - 1),
        ((c : ℚ) * (s : ℚ) * (s : ℚ) + (a : ℚ) / 2 * ((s : ℚ) * (s : ℚ) - (s : ℚ))))
      = ((c : ℚ) + (a : ℚ) / 2) * ((a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / 6)
        - (a : ℚ) / 2 * ((a : ℚ) * ((a : ℚ) - 1) / 2) := by
    have h1 : (∑ s ∈ Finset.Icc 1 (a - 1),
          ((c : ℚ) * (s : ℚ) * (s : ℚ) + (a : ℚ) / 2 * ((s : ℚ) * (s : ℚ) - (s : ℚ))))
        = ∑ s ∈ Finset.Icc 1 (a - 1),
          (((c : ℚ) + (a : ℚ) / 2) * ((s : ℚ) * (s : ℚ)) - (a : ℚ) / 2 * (s : ℚ)) :=
      Finset.sum_congr rfl (fun s _ => by ring)
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_icc_pred_mul_self a ha, sum_icc_pred_id a ha]
  unfold stair
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib, hquad]
  ring

lemma stair_chain (a m r : ℕ) (ha : 1 ≤ a) :
    stair a (m * a + r) = stair a r + (sylv a (m * a + r) - sylv a r) := by
  induction m with
  | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      ring
  | succ m ih =>
      have h1 : (m + 1) * a + r = (m * a + r) + a := by ring
      have hstep := sylv_step a (m * a + r)
      rw [h1, stair_step a (m * a + r) ha, ih]
      linarith [hstep]

theorem stair_eq_sylv (a b : ℕ) (hcop : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    stair a b = sylv a b := by
  have key : ∀ N, ∀ a b : ℕ, a + b = N → Nat.Coprime a b → 1 ≤ a → 1 ≤ b → stair a b = sylv a b := by
    intro N
    refine Nat.strong_induction_on N ?_
    intro N ih a b hab hcop ha hb
    rcases eq_or_lt_of_le ha with h1 | ha2
    · subst h1
      simp [stair, sylv]
    rcases eq_or_lt_of_le hb with h2 | hb2
    · subst h2
      have hz : stair a 1 = 0 := by
        unfold stair
        refine Finset.sum_eq_zero (fun s hs => ?_)
        have hs2 : s ≤ a - 1 := (Finset.mem_Icc.mp hs).2
        have hsa : s < a := by omega
        have hq : s / a = 0 := Nat.div_eq_of_lt hsa
        simp [qval, hq]
      rw [hz]
      simp only [sylv]
      ring
    by_cases hab' : a < b
    · have hrpos : 0 < b % a := by
        rcases Nat.eq_zero_or_pos (b % a) with h | h
        · exfalso
          have hd : a ∣ b := Nat.dvd_of_mod_eq_zero h
          have h1 : a ∣ 1 := by
            have := Nat.dvd_gcd (dvd_refl a) hd
            rwa [hcop.gcd_eq_one] at this
          have h2 : a = 1 := Nat.dvd_one.mp h1
          omega
        · exact h
      have hrlt : b % a < a := Nat.mod_lt _ (by omega)
      have hbrec : (b / a) * a + b % a = b := by
        have h := Nat.div_add_mod b a
        rw [Nat.mul_comm a (b / a)] at h
        exact h
      have hcop' : Nat.Coprime a (b % a) := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec a b]
        exact hcop.gcd_eq_one
      have hlt : a + (b % a) < N := by omega
      have ih' := ih (a + b % a) hlt a (b % a) rfl hcop' ha hrpos
      calc stair a b
          = stair a ((b / a) * a + b % a) := by rw [hbrec]
        _ = stair a (b % a) + (sylv a ((b / a) * a + b % a) - sylv a (b % a)) :=
              stair_chain a (b / a) (b % a) ha
        _ = sylv a (b % a) + (sylv a ((b / a) * a + b % a) - sylv a (b % a)) := by rw [ih']
        _ = sylv a b := by rw [hbrec]; ring
    · have hne : b ≠ a := by
        intro h
        have hg : a.gcd a = 1 := by
          have hc := hcop.gcd_eq_one
          rw [h] at hc
          exact hc
        have hg2 := Nat.gcd_self a
        omega
      have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab') hne
      have hrpos : 0 < a % b := by
        rcases Nat.eq_zero_or_pos (a % b) with h | h
        · exfalso
          have hd : b ∣ a := Nat.dvd_of_mod_eq_zero h
          have h1 : b ∣ 1 := by
            have := Nat.dvd_gcd (dvd_refl b) hd
            rwa [hcop.symm.gcd_eq_one] at this
          have h2 : b = 1 := Nat.dvd_one.mp h1
          omega
        · exact h
      have hrec : (a / b) * b + a % b = a := by
        have h := Nat.div_add_mod a b
        rw [Nat.mul_comm b (a / b)] at h
        exact h
      have hmod : a % b < b := Nat.mod_lt _ (by omega)
      have hcop' : Nat.Coprime b (a % b) := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec b a]
        exact hcop.symm.gcd_eq_one
      have hlt : b + (a % b) < N := by omega
      have ih' := ih (b + a % b) hlt b (a % b) rfl hcop' hb hrpos
      have hsymm : stair a b = stair b a := by
        rw [stair_eq_gapS a b hcop hb, gapS_comm a b, ← stair_eq_gapS b a hcop.symm ha]
      calc stair a b = stair b a := hsymm
        _ = stair b ((a / b) * b + a % b) := by rw [hrec]
        _ = stair b (a % b) + (sylv b ((a / b) * b + a % b) - sylv b (a % b)) :=
              stair_chain b (a / b) (a % b) hb
        _ = sylv b (a % b) + (sylv b ((a / b) * b + a % b) - sylv b (a % b)) := by rw [ih']
        _ = sylv a b := by rw [hrec, sylv_comm b a]; ring
  exact key (a + b) a b rfl hcop ha hb

theorem gapS_eq_sylv (a b : ℕ) (hcop : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gapS a b = sylv a b := by
  rw [← stair_eq_gapS a b hcop hb]
  exact stair_eq_sylv a b hcop ha hb

/-! ## 9. Сведение дедекиндовой суммы к gapS -/

lemma saw_n_cast (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    saw n (k : ℤ) = (k : ℚ) / (n : ℚ) - 1 / 2 := by
  rw [saw_eq_of_pos_lt n (by exact_mod_cast hk) (by exact_mod_cast hkn)]
  push_cast
  ring

lemma sum_saw_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ)) = 0 := by
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have h1 : (∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ))
      = ∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℚ) / (n : ℚ) - 1 / 2) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    exact saw_n_cast n k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)
  rw [h1]
  have h3 : (∑ k ∈ Finset.Icc 1 (n - 1), ((k : ℚ) / (n : ℚ) - 1 / 2))
      = ∑ k ∈ Finset.Icc 1 (n - 1), ((1 / (n : ℚ)) * (k : ℚ) - 1 / 2) :=
    Finset.sum_congr rfl (fun k _ => by ring)
  rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    card_Icc_one, sum_icc_pred_id_nat]
  push_cast
  field_simp
  ring

lemma div_eq_sum_ind (m n k : ℕ) (hcop : Nat.Coprime m n) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 (n - 1)) :
    (((m * k) / n : ℕ) : ℚ)
      = ∑ i ∈ Finset.Icc 1 (m - 1), (if n * i < m * k then (1 : ℚ) else 0) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
  have hkn : k < n := by omega
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hndvd : ¬ n ∣ m * k := by
    intro hd
    have h1 : n ∣ k := hcop.symm.dvd_of_dvd_mul_right (by rwa [Nat.mul_comm] at hd)
    have h0 : k = 0 := Nat.eq_zero_of_dvd_of_lt h1 hkn
    omega
  have hset : (Finset.Icc 1 (m - 1)).filter (fun i => n * i < m * k)
      = Finset.Icc 1 ((m * k) / n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, _⟩, hlt⟩
      refine ⟨hi1, ?_⟩
      rw [Nat.le_div_iff_mul_le hn0]
      rw [Nat.mul_comm]
      exact hlt.le
    · rintro ⟨hi1, hq⟩
      refine ⟨⟨hi1, ?_⟩, ?_⟩
      · have h2 : (m * k) / n < m := by
          rw [Nat.div_lt_iff_lt_mul hn0]
          exact Nat.mul_lt_mul_of_pos_left hkn hm0
        omega
      · have hle : i * n ≤ m * k := (Nat.le_div_iff_mul_le hn0).mp hq
        have hle' : n * i ≤ m * k := by rw [Nat.mul_comm n i]; exact hle
        have hne : n * i ≠ m * k := by
          intro heq
          exact hndvd ⟨i, by rw [heq]⟩
        exact lt_of_le_of_ne hle' hne
  have hbool : (∑ i ∈ Finset.Icc 1 (m - 1), (if n * i < m * k then (1 : ℚ) else 0))
      = ((Finset.Icc 1 ((m * k) / n)).card : ℚ) := by
    rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hbool]
  have hc : (Finset.Icc 1 ((m * k) / n)).card = (m * k) / n := by
    have h1 := card_Icc_one ((m * k) / n + 1)
    simpa using h1
  rw [hc]

lemma saw_mul_shift (m n k : ℕ) (hcop : Nat.Coprime m n) (hn : 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 (n - 1)) :
    saw n ((m : ℤ) * (k : ℤ))
      = (m : ℚ) * saw n (k : ℤ) - (((m * k) / n : ℕ) : ℚ) + ((m : ℚ) - 1) / 2 := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
  have hkn : k < n := by omega
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have hndvd : ¬ n ∣ m * k := by
    intro hd
    have h1 : n ∣ k := hcop.symm.dvd_of_dvd_mul_right (by rwa [Nat.mul_comm] at hd)
    have h0 : k = 0 := Nat.eq_zero_of_dvd_of_lt h1 hkn
    omega
  have hkmod : (k : ℤ) % (n : ℤ) ≠ 0 := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hkn]
    exact_mod_cast (by omega : k ≠ 0)
  have hmkmod : ((m * k : ℕ) : ℤ) % (n : ℤ) ≠ 0 := by
    rw [← Int.natCast_emod]
    intro h
    exact hndvd (Nat.dvd_of_mod_eq_zero (by exact_mod_cast h))
  have hsplit : (m : ℤ) * (k : ℤ) = ((m * k : ℕ) : ℤ) := by push_cast; ring
  unfold saw
  rw [hsplit, if_neg hmkmod, if_neg hkmod, ← Int.natCast_emod, ← Int.natCast_emod,
    Nat.mod_eq_of_lt hkn, Nat.mod_eq_sub_mul_div]
  push_cast
  have hle : n * ((m * k) / n) ≤ m * k := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (m * k) n
  rw [Nat.cast_sub hle]
  push_cast
  field_simp
  ring

-- вспомогательные: сложение индикаторов по всем парам
lemma ind_sum_eq (m n : ℕ) (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        ((if n * i < m * k then (1 : ℚ) else 0) + (if m * k < n * i then (1 : ℚ) else 0)))
      = (((m - 1) * (n - 1) : ℕ) : ℚ) := by
  have hp : ∀ k ∈ Finset.Icc 1 (n - 1), ∀ i ∈ Finset.Icc 1 (m - 1),
      ((if n * i < m * k then (1 : ℚ) else 0) + (if m * k < n * i then (1 : ℚ) else 0)) = 1 := by
    intro k hk i hi
    have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hi2 : i ≤ m - 1 := (Finset.mem_Icc.mp hi).2
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hne : n * i ≠ m * k := by
      intro h
      have hd : m ∣ n * i := ⟨k, h⟩
      have h1 : m ∣ i := hcop.dvd_of_dvd_mul_left hd
      have h0 : i = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      omega
    rcases lt_trichotomy (n * i) (m * k) with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; norm_num
    · exact absurd h hne
    · rw [if_neg (not_lt.mpr h.le), if_pos h]; norm_num
  rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i hi => hp k hk i hi))]
  have h2 : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ _i ∈ Finset.Icc 1 (m - 1), (1 : ℚ))
      = ((Finset.Icc 1 (n - 1)).card : ℚ) * ((Finset.Icc 1 (m - 1)).card : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2, card_Icc_one n, card_Icc_one m]
  push_cast
  ring

lemma ind_weight_eq (m n : ℕ) (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        ((if n * i < m * k then (i : ℚ) else 0) + (if m * k < n * i then (i : ℚ) else 0)))
      = ((n - 1 : ℕ) : ℚ) * (∑ i ∈ Finset.Icc 1 (m - 1), (i : ℚ)) := by
  have hp : ∀ k ∈ Finset.Icc 1 (n - 1), ∀ i ∈ Finset.Icc 1 (m - 1),
      ((if n * i < m * k then (i : ℚ) else 0) + (if m * k < n * i then (i : ℚ) else 0))
        = (i : ℚ) := by
    intro k hk i hi
    have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hi2 : i ≤ m - 1 := (Finset.mem_Icc.mp hi).2
    have hne : n * i ≠ m * k := by
      intro h
      have hd : m ∣ n * i := ⟨k, h⟩
      have h1 : m ∣ i := hcop.dvd_of_dvd_mul_left hd
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have h0 : i = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      omega
    rcases lt_trichotomy (n * i) (m * k) with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · exact absurd h hne
    · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
  rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i hi => hp k hk i hi))]
  rw [Finset.sum_const, nsmul_eq_mul, card_Icc_one n]

theorem saw_sum_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ) * (((m * k) / n : ℕ) : ℚ))
      + (∑ i ∈ Finset.Icc 1 (m - 1), saw m (i : ℤ) * (((n * i) / m : ℕ) : ℚ))
      = gapS n m / ((m : ℚ) * (n : ℚ)) := by
  have hmq : (m : ℚ) ≠ 0 := by
    have : (0 : ℕ) < m := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  set Y : ℚ := (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
      (if n * i < m * k then (k : ℚ) else 0)) with hY
  set Z : ℚ := (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
      (if n * i < m * k then (i : ℚ) else 0)) with hZdef
  set X : ℚ := (∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
      (if m * k < n * i then (i : ℚ) else 0)) with hX
  set S1 : ℚ := (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
      (if n * i < m * k then (1 : ℚ) else 0)) with hS1
  set S2 : ℚ := (∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
      (if m * k < n * i then (1 : ℚ) else 0)) with hS2
  have hA1 : (∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ) * (((m * k) / n : ℕ) : ℚ))
      = Y / (n : ℚ) - S1 / 2 := by
    have e1 : (∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ) * (((m * k) / n : ℕ) : ℚ))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            (if n * i < m * k then saw n (k : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [div_eq_sum_ind m n k hcop hm hn hk, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : n * i < m * k
      · rw [if_pos h, if_pos h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    rw [e1]
    have e2 : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if n * i < m * k then saw n (k : ℤ) else 0))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            ((1 / (n : ℚ)) * (if n * i < m * k then (k : ℚ) else 0)
              - (1 / 2) * (if n * i < m * k then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i _ => ?_))
      by_cases h : n * i < m * k
      · rw [if_pos h, if_pos h, if_pos h]
        rw [saw_n_cast n k (Finset.mem_Icc.mp hk).1
          (by have := (Finset.mem_Icc.mp hk).2; omega)]
        ring
      · rw [if_neg h, if_neg h, if_neg h]
        ring
    rw [e2]
    simp only [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [← hY, ← hS1]
    ring
  have hA2 : (∑ i ∈ Finset.Icc 1 (m - 1), saw m (i : ℤ) * (((n * i) / m : ℕ) : ℚ))
      = X / (m : ℚ) - S2 / 2 := by
    have e1 : (∑ i ∈ Finset.Icc 1 (m - 1), saw m (i : ℤ) * (((n * i) / m : ℕ) : ℚ))
        = ∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
            (if m * k < n * i then saw m (i : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [div_eq_sum_ind n m i hcop.symm hn hm hi, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases h : m * k < n * i
      · rw [if_pos h, if_pos h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    rw [e1]
    have e2 : (∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
          (if m * k < n * i then saw m (i : ℤ) else 0))
        = ∑ i ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
            ((1 / (m : ℚ)) * (if m * k < n * i then (i : ℚ) else 0)
              - (1 / 2) * (if m * k < n * i then (1 : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun k _ => ?_))
      by_cases h : m * k < n * i
      · rw [if_pos h, if_pos h, if_pos h]
        rw [saw_n_cast m i (Finset.mem_Icc.mp hi).1
          (by have := (Finset.mem_Icc.mp hi).2; omega)]
        ring
      · rw [if_neg h, if_neg h, if_neg h]
        ring
    rw [e2]
    simp only [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [← hX, ← hS2]
    ring
  have hgap : gapS n m = (m : ℚ) * Y - (n : ℚ) * Z := by
    unfold gapS
    have e1 : (∑ s ∈ Finset.Icc 1 (n - 1), ∑ t ∈ Finset.Icc 1 (m - 1),
          (if n * t < m * s then ((m * s - n * t : ℕ) : ℚ) else 0))
        = ∑ s ∈ Finset.Icc 1 (n - 1), ∑ t ∈ Finset.Icc 1 (m - 1),
            ((m : ℚ) * (if n * t < m * s then (s : ℚ) else 0)
              - (n : ℚ) * (if n * t < m * s then (t : ℚ) else 0)) := by
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
      by_cases h : n * t < m * s
      · rw [if_pos h, if_pos h, if_pos h]
        rw [Nat.cast_sub h.le]
        push_cast
        ring
      · rw [if_neg h, if_neg h, if_neg h]
        ring
    rw [e1]
    simp only [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [← hY, ← hZdef]
  have hS : S1 + S2 = (((m - 1) * (n - 1) : ℕ) : ℚ) := by
    have hs2 : S2 = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        (if m * k < n * i then (1 : ℚ) else 0) := by rw [hS2, Finset.sum_comm]
    rw [hS1, hs2]
    have hcomb : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if n * i < m * k then (1 : ℚ) else 0))
        + (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if m * k < n * i then (1 : ℚ) else 0))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if n * i < m * k then (1 : ℚ) else 0)
              + (if m * k < n * i then (1 : ℚ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.sum_add_distrib).symm)
    rw [hcomb]
    exact ind_sum_eq m n hcop
  have hXZ2 : X + Z = (((m - 1) * (n - 1) : ℕ) : ℚ) * (m : ℚ) / 2 := by
    have hx2 : X = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
        (if m * k < n * i then (i : ℚ) else 0) := by rw [hX, Finset.sum_comm]
    rw [hx2, hZdef]
    have hcomb : (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if m * k < n * i then (i : ℚ) else 0))
        + (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
          (if n * i < m * k then (i : ℚ) else 0))
        = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if n * i < m * k then (i : ℚ) else 0)
              + (if m * k < n * i then (i : ℚ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => add_comm _ _)
    rw [hcomb, ind_weight_eq m n hcop, sum_icc_pred_id m hm]
    have hc : (((n - 1 : ℕ)) : ℚ) * ((m : ℚ) * ((m : ℚ) - 1) / 2)
        = (((m - 1) * (n - 1) : ℕ) : ℚ) * (m : ℚ) / 2 := by
      rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
      push_cast
      ring
    rw [hc]
  rw [hA1, hA2, hgap]
  have hrhs : ((m : ℚ) * Y - (n : ℚ) * Z) / ((m : ℚ) * (n : ℚ))
      = Y / (n : ℚ) - Z / (m : ℚ) := by
    field_simp
  rw [hrhs]
  have hXZ : X / (m : ℚ) + Z / (m : ℚ) = (S1 + S2) / 2 := by
    rw [← add_div, hXZ2, hS]
    field_simp
  linarith [hXZ]


/-! ## 10. Взаимность дедекиндовых сумм (reciprocity law)

Собрание: `s(m,n) = m·s(1,n) − Σ_k ((k/n))⌊mk/n⌋` (§8), комбинаторное ядро
`Σ_T (mj−ni) = gapS(n,m) = σ(m,n)` (§7, §8) и рекурсия по Евклиду для `σ`
дают закон взаимности Дедекинда:

  s(m,n) + s(n,m) = −1/4 + (m²+n²+1)/(12mn)   (m, n взаимно просты, > 0). -/

/-- Половина сведения: `s(m,n) = m·s(1,n) − Σ_k ((k/n))⌊mk/n⌋`. -/
lemma dedekindSum_half (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    dedekindSum (m : ℤ) (n : ℤ)
      = (m : ℚ) * dedekindSum 1 (n : ℤ)
        - ∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ) * (((m * k) / n : ℕ) : ℚ) := by
  have hd : dedekindSum (m : ℤ) (n : ℤ)
      = ∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ) * saw n ((m : ℤ) * (k : ℤ)) := by
    unfold dedekindSum
    rw [Int.toNat_natCast]
  have hd1 : dedekindSum 1 (n : ℤ)
      = ∑ k ∈ Finset.Icc 1 (n - 1), saw n (k : ℤ) * saw n (k : ℤ) := by
    unfold dedekindSum
    rw [Int.toNat_natCast]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp
  rw [hd, hd1]
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      saw n (k : ℤ) * saw n ((m : ℤ) * (k : ℤ))
        = (m : ℚ) * (saw n (k : ℤ) * saw n (k : ℤ))
          - saw n (k : ℤ) * (((m * k) / n : ℕ) : ℚ)
          + ((m : ℚ) - 1) / 2 * saw n (k : ℤ) := by
    intro k hk
    rw [saw_mul_shift m n k hcop hn hk]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_saw_eq_zero n hn]
  try ring

/-- Ключевой шаг взаимности: `s(m,n) + s(n,m) = m·s(1,n) + n·s(1,m) − σ(m,n)/(mn)`. -/
theorem dedekindSum_add_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    dedekindSum (m : ℤ) (n : ℤ) + dedekindSum (n : ℤ) (m : ℤ)
      = (m : ℚ) * dedekindSum 1 (n : ℤ) + (n : ℚ) * dedekindSum 1 (m : ℤ)
        - gapS n m / ((m : ℚ) * (n : ℚ)) := by
  have h1 := dedekindSum_half m n hm hn hcop
  have h2 := dedekindSum_half n m hn hm hcop.symm
  have h3 := saw_sum_eq m n hm hn hcop
  linarith

/-- Закон взаимности Дедекинда для натуральных взаимно простых `m, n > 0`. -/
theorem dedekindSum_reciprocity_nat (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    dedekindSum (m : ℤ) (n : ℤ) + dedekindSum (n : ℤ) (m : ℤ)
      = -1 / 4 + ((m : ℚ) ^ 2 + (n : ℚ) ^ 2 + 1) / (12 * (m : ℚ) * (n : ℚ)) := by
  rw [dedekindSum_add_eq m n hm hn hcop]
  rw [gapS_eq_sylv n m hcop.symm hn hm, dedekindSum_basic n, dedekindSum_basic m]
  unfold sylv
  have hmq : (m : ℚ) ≠ 0 := by
    have : (0 : ℕ) < m := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  field_simp
  try ring

/-- **ЗАКОН ВЗАИМНОСТИ ДЕДЕКИНДА**:
для взаимно простых `m, n > 0`

    s(m, n) + s(n, m) = −1/4 + (m² + n² + 1)/(12·m·n). -/
theorem dedekindSum_reciprocity (m n : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hcop : IsCoprime m n) :
    dedekindSum m n + dedekindSum n m
      = -1 / 4 + ((m : ℚ) ^ 2 + (n : ℚ) ^ 2 + 1) / (12 * (m : ℚ) * (n : ℚ)) := by
  have hm' : ((m.natAbs : ℕ) : ℤ) = m := by
    rw [Int.natAbs_of_nonneg hm.le]
  have hn' : ((n.natAbs : ℕ) : ℤ) = n := by
    rw [Int.natAbs_of_nonneg hn.le]
  have hcop' : Nat.Coprime m.natAbs n.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hm1 : 1 ≤ m.natAbs := by
    have : (0 : ℤ) < ((m.natAbs : ℕ) : ℤ) := by rw [hm']; exact hm
    exact_mod_cast this
  have hn1 : 1 ≤ n.natAbs := by
    have : (0 : ℤ) < ((n.natAbs : ℕ) : ℤ) := by rw [hn']; exact hn
    exact_mod_cast this
  have h := dedekindSum_reciprocity_nat m.natAbs n.natAbs hm1 hn1 hcop'
  rw [hm', hn'] at h
  have hmq : (((m.natAbs : ℕ)) : ℚ) = (m : ℚ) := by
    have h' := congrArg (fun z : ℤ => (z : ℚ)) hm'
    simpa using h'
  have hnq : (((n.natAbs : ℕ)) : ℚ) = (n : ℚ) := by
    have h' := congrArg (fun z : ℤ => (z : ℚ)) hn'
    simpa using h'
  rw [← hmq, ← hnq]
  exact h

end DedekindStart
