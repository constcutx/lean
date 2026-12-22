import Mathlib

-- ============================================================
-- rotate_shift.lean — DLOG-минимум: «умножение циклического числа = поворот»
-- ============================================================
-- КОНТЕКСТ (machine-checked базис для статьи). Классический факт:
--     1/7 = 0.142857 142857...,  и
--     142857·2 = 285714, 142857·3 = 428571, ..., 142857·6 = 857142,
-- т.е. умножение T-значного «циклического числа»
--     N = (10^T − 1)/p      (p простое, ord_p(10) = T)
-- на k (1 ≤ k ≤ p−1) есть циклический сдвиг его цифр. Общая форма:
--     цифры(N·k) = rotate^s(цифры N),   где  10^s ≡ k  (mod p).
--
-- ЧТО ПРОВЕРЕНО В ЭТОМ ФАЙЛЕ (без sorry / axiom / native_decide / unsafe):
--   R1 — численные витрины: 142857·2..·7 (norm_num) и таблица как List;
--   R2 — определение rot (сдвиг T-значного числа на 1 разряд влево; старшая
--        цифра переезжает в конец) и общая теория значений:
--          rot_eq         : 10·x = (x / 10^{T-1})·(10^T − 1) + rot T x
--          rot_lt         : x < 10^T ⟹ rot T x < 10^T
--          rot_modEq      : rot T x ≡ 10·x [MOD 10^T − 1]   (любое x, T ≥ 1)
--          rot_iter_modEq : rot^[k] x ≡ 10^k·x [MOD 10^T − 1]
--          rot_modEq_of_modEq : rot сохраняет классы вычетов
--        + частные случаи T = 6 (10^6 − 1 = 999999);
--   R3 — каноничность остатка: x ≡ y [MOD m], x < m, y < m ⟹ x = y
--        (через Nat.mod_eq_of_lt) и её DLOG-версия для m = 10^T − 1;
--   БОНУС — ЧИСЛОВОЕ ЯДРО DLOG-ТЕОРЕМЫ (rot_mul_cyclic):
--        p простое, p ∤ 10, p·N = 10^T − 1, 1 ≤ k ≤ p−1  ⟹
--            rot T (k·N) = (10·k % p)·N,
--        т.е. поворот числа k·N реализует умножение k на 10 по модулю p
--        (k ↦ 10·k mod p — и есть цикл умножения циклического числа);
--        для p = 7, T = 6, N = 142857 — таблица умножения 142857 на 1..6.
--
-- ЧЕГО НЕ ХВАТАЕТ ДО ПОЛНОЙ ФОРМАЛИЗАЦИИ (честный TODO, см. §7):
--   1) слой цифр: toDigits / ofDigits и доказательство, что rot на значениях
--      совпадает с List.rotate списка цифр (сдвиг строки, а не числа);
--   2) вывод N = (10^T − 1)/p из ord_p(10) = T (теория порядка в (ZMod p)ˣ —
--      по образцу reptend_n3.lean) и того, что T-значные строки k·N
--      (1 ≤ k ≤ p−1) попарно различны (нет вырожденных периодов);
--   3) дискретный логарифм как алгоритм в Lean не нужен и здесь не строится:
--      доказанное ядро — чистая арифметика rot_modEq / rot_mul_cyclic.
-- ============================================================

namespace RotateShift

-- ============================================================
-- §1. R1: ЧИСЛЕННЫЕ ВИТРИНЫ (norm_num)
-- ============================================================

/-- Витрина: 142857·2 = 285714 (умножение = поворот 142857 влево на 1). -/
theorem cycle_mul_2 : 142857 * 2 = 285714 := by norm_num

/-- Витрина: 142857·3 = 428571. -/
theorem cycle_mul_3 : 142857 * 3 = 428571 := by norm_num

/-- Витрина: 142857·4 = 571428. -/
theorem cycle_mul_4 : 142857 * 4 = 571428 := by norm_num

/-- Витрина: 142857·5 = 714285. -/
theorem cycle_mul_5 : 142857 * 5 = 714285 := by norm_num

/-- Витрина: 142857·6 = 857142. -/
theorem cycle_mul_6 : 142857 * 6 = 857142 := by norm_num

/-- «Обёртка» цикла: 142857·7 = 999999 = 10^6 − 1 (то самое p·N = 10^T − 1). -/
theorem cycle_mul_7 : 142857 * 7 = 999999 := by norm_num

/-- Та же таблица одним равенством списков (142857·1, …, 142857·6). -/
theorem cycle_table :
    [1, 2, 3, 4, 5, 6].map (fun k => 142857 * k)
      = [142857, 285714, 428571, 571428, 714285, 857142] := by decide

/-- Целочисленная форма обёртки: 7·142857 = 10^6 − 1. -/
theorem cycle_wrap : 7 * 142857 = 10 ^ 6 - 1 := by norm_num

-- ============================================================
-- §2. R2: ОПРЕДЕЛЕНИЕ ПОВОРОТА
-- ============================================================

/-- `rot T x` — циклический сдвиг `T`-значного числа `x` на один разряд влево:
старшая цифра переезжает в конец. Если `x = q·10^{T-1} + r` (где `q` — старшая
цифра, `r` — остальные `T-1` цифр), то `rot T x = r·10 + q`.

Формула: `rot T x = (x % 10^{T-1})·10 + x / 10^{T-1}`. Для `T = 1` (модуль
`10^0 = 1`) — тождественное отображение: `rot 1 x = x`. -/
def rot (T x : ℕ) : ℕ := (x % 10 ^ (T - 1)) * 10 + x / 10 ^ (T - 1)

-- ============================================================
-- §3. R2: ОБЩАЯ ТЕОРИЯ (ПАРАМЕТР T)
-- ============================================================
-- Математика. Обозначим d = 10^{T-1}. Разложение x = q·d + r (q = x/d,
-- r = x % d) даёт
--     10·x = q·10·d + 10·r = q·(10·d − 1) + (10·r + q)
--          = q·(10^T − 1) + rot T x
-- (так как 10^T = d·10, T ≥ 1). Отсюда сразу:
--     • rot T x ≡ 10·x [MOD 10^T − 1]  — для ЛЮБОГО x (граничных условий нет);
--     • если x < 10^T, то q ≤ 9, r ≤ d−1, значит rot T x ≤ 10d − 1 < 10^T.

/-- КЛЮЧЕВОЕ ТОЖДЕСТВО (значения): 10·x = q·(10^T − 1) + rot T x,
где q = x / 10^{T-1}. Эквивалентно: строка «10·x» получается из строки «x»
поворотом цифр — на уровне модуля 10^T − 1. -/
theorem rot_eq (T x : ℕ) (hT : 1 ≤ T) :
    10 * x = (x / 10 ^ (T - 1)) * (10 ^ T - 1) + rot T x := by
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT
  have hpow : 10 ^ T = 10 ^ (T - 1) * 10 := by
    conv_lhs => rw [← hT']
    exact Nat.pow_succ 10 (T - 1)
  have hd : 0 < 10 ^ (T - 1) := by positivity
  have hd10 : 1 ≤ 10 ^ (T - 1) * 10 := by omega
  have hm : (10 ^ T - 1) + 1 = 10 ^ (T - 1) * 10 := by
    rw [hpow]
    exact Nat.sub_add_cancel hd10
  calc
    10 * x
        = 10 * (x % 10 ^ (T - 1) + 10 ^ (T - 1) * (x / 10 ^ (T - 1))) := by
          rw [Nat.mod_add_div]
    _ = 10 * (x % 10 ^ (T - 1)) + (10 ^ (T - 1) * 10) * (x / 10 ^ (T - 1)) := by
          ring
    _ = 10 * (x % 10 ^ (T - 1)) + ((10 ^ T - 1) + 1) * (x / 10 ^ (T - 1)) := by
          rw [← hm]
    _ = (x / 10 ^ (T - 1)) * (10 ^ T - 1) + rot T x := by
          rw [rot]
          ring

/-- ОЦЕНКА: поворот `T`-значного числа (`T ≥ 1`, `x < 10^T`) снова лежит
в диапазоне `[0, 10^T)`. Доказательство (в ℕ): q = x/d ≤ 9, r = x%d ≤ d−1,
поэтому rot T x = r·10 + q ≤ 10(d−1) + 9 = 10d − 1 < 10d = 10^T. -/
theorem rot_lt (T x : ℕ) (hT : 1 ≤ T) (hx : x < 10 ^ T) : rot T x < 10 ^ T := by
  have hpow : 10 ^ T = 10 ^ (T - 1) * 10 := by
    conv_lhs => rw [← Nat.sub_add_cancel hT]
    exact Nat.pow_succ 10 (T - 1)
  have hd : 0 < 10 ^ (T - 1) := by positivity
  have hr : x % 10 ^ (T - 1) < 10 ^ (T - 1) := Nat.mod_lt x hd
  have hq : x / 10 ^ (T - 1) < 10 :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hx)
  rw [rot, hpow]
  omega

/-- ГЛАВНАЯ ЛЕММА R2: `rot T x ≡ 10·x [MOD 10^T − 1]` — для ВСЕХ x и T ≥ 1
(не только для x < 10^T): поворот на один разряд = умножение на 10 в кольце
ℤ/(10^T − 1). Именно в этом кольце «живёт» циклическое число. -/
theorem rot_modEq (T x : ℕ) (hT : 1 ≤ T) : rot T x ≡ 10 * x [MOD 10 ^ T - 1] := by
  show rot T x % (10 ^ T - 1) = (10 * x) % (10 ^ T - 1)
  rw [rot_eq T x hT]
  rw [Nat.mul_add_mod_self_right]

/-- k-кратная итерация: `rot^[k] x ≡ 10^k·x [MOD 10^T − 1]`
(поворот на k разрядов = умножение на 10^k в ℤ/(10^T − 1);
индукция: rot_modEq + Nat.ModEq.mul_left). -/
theorem rot_iter_modEq (T x k : ℕ) (hT : 1 ≤ T) :
    (rot T)^[k] x ≡ 10 ^ k * x [MOD 10 ^ T - 1] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc rot T ((rot T)^[k] x)
          ≡ 10 * (rot T)^[k] x [MOD 10 ^ T - 1] := rot_modEq T ((rot T)^[k] x) hT
        _ ≡ 10 * (10 ^ k * x) [MOD 10 ^ T - 1] := Nat.ModEq.mul_left 10 ih
        _ ≡ 10 ^ (k + 1) * x [MOD 10 ^ T - 1] := by
            have h : 10 * (10 ^ k * x) = 10 ^ (k + 1) * x := by
              rw [Nat.pow_succ]
              ring
            rw [h]

/-- Поворот сохраняет классы вычетов по модулю 10^T − 1:
x ≡ y ⟹ rot T x ≡ rot T y. -/
theorem rot_modEq_of_modEq (T x y : ℕ) (hT : 1 ≤ T) (h : x ≡ y [MOD 10 ^ T - 1]) :
    rot T x ≡ rot T y [MOD 10 ^ T - 1] :=
  (rot_modEq T x hT).trans ((Nat.ModEq.mul_left 10 h).trans (rot_modEq T y hT).symm)

/-- Частный случай T = 6: rot 6 x < 10^6 для x < 10^6. -/
theorem rot_lt_six (x : ℕ) (hx : x < 10 ^ 6) : rot 6 x < 10 ^ 6 :=
  rot_lt 6 x (by norm_num) hx

/-- Частный случай T = 6: rot 6 x ≡ 10·x [MOD 10^6 − 1]. -/
theorem rot_modEq_six (x : ℕ) : rot 6 x ≡ 10 * x [MOD 10 ^ 6 - 1] :=
  rot_modEq 6 x (by norm_num)

/-- То же с явным модулем 999999. -/
theorem rot_modEq_six' (x : ℕ) : rot 6 x ≡ 10 * x [MOD 999999] := by
  have h := rot_modEq 6 x (by norm_num)
  norm_num at h
  exact h

/-- Кратная итерация для T = 6 с явным модулем. -/
theorem rot_iter_modEq_six (x k : ℕ) :
    (rot 6)^[k] x ≡ 10 ^ k * x [MOD 999999] := by
  have h := rot_iter_modEq 6 x k (by norm_num)
  norm_num at h
  exact h

-- ============================================================
-- §4. R3: КАНОНИЧНОСТЬ ОСТАТКА
-- ============================================================

/-- Каноничность представителя вычета: числа из `[0, m)`, сравнимые по
модулю `m`, равны. Доказательство ровно через `Nat.mod_eq_of_lt`:
`x ≡ y [MOD m]` означает `x % m = y % m`, а `x % m = x`, `y % m = y`.
(Эквивалент `Nat.ModEq.eq_of_lt_of_lt` из mathlib — здесь дано прямое
доказательство, как в задаче.) -/
theorem modEq_eq_of_lt {m x y : ℕ} (h : x ≡ y [MOD m]) (hx : x < m) (hy : y < m) :
    x = y := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- DLOG-версия каноничности: по модулю `10^T − 1` в диапазоне `[0, 10^T − 1)`
вычет определяет число однозначно — поэтому поворот `rot T` (и умножение на
10) однозначно восстанавливаются по остатку; значение `10^T − 1` (все девятки)
отождествляется с 0 и в этот диапазон не входит. -/
theorem dlog_residue_unique (T x y : ℕ) (h : x ≡ y [MOD 10 ^ T - 1])
    (hx : x < 10 ^ T - 1) (hy : y < 10 ^ T - 1) : x = y :=
  modEq_eq_of_lt h hx hy

-- ============================================================
-- §5. БОНУС: ЧИСЛОВОЕ ЯДРО DLOG-ТЕОРЕМЫ
-- ============================================================
-- ТЕОРЕМА (rot_mul_cyclic). Пусть p — простое, p ∤ 10, N ≥ 1 и p·N = 10^T − 1
-- (т.е. N — «циклическое число» периода T для 1/p), 1 ≤ k ≤ p−1. Тогда
--     rot T (k·N) = (10·k % p) · N.
-- Смысл: поворот числа k·N на разряд реализует умножение индекса k на 10
-- по модулю p; орбита k ↦ 10k mod p длины T = период 1/p, и таблица
-- k·N (1 ≤ k ≤ p−1) замыкается в цикл из T-значных чисел.
--
-- Доказательство (всё — элементарная арифметика ℕ):
--   x = k·N < 10^T  (kN ≤ (p−1)N = 10^T − 1 − N < 10^T);
--   10k = p·q + r (q = 10k/p, r = 10k % p), r ≠ 0 при 1 ≤ k ≤ p−1, p ∤ 10;
--   10·x = 10kN = q·(pN) + rN = q·(10^T − 1) + rN   ⟹  10x ≡ rN  [MOD 10^T−1];
--   rot T x ≡ 10x (rot_modEq)   ⟹  rot T x ≡ rN  [MOD 10^T − 1];
--   rN < 10^T − 1 (канонический диапазон!), rot T x ≤ 10^T − 1;
--   если rot T x = 10^T − 1, то его остаток 0 ≠ rN > 0 — противоречие;
--   значит rot T x < 10^T − 1, и остаток rN восстанавливает значение.

/-- ГЛАВНАЯ ТЕОРЕМА ФАЙЛА: умножение циклического числа `k·N` на уровне значений
= поворот на 1 разряд, индекс результата равен `10·k mod p`. -/
theorem rot_mul_cyclic (T p N k : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hpN : p * N = 10 ^ T - 1) (hp : p.Prime) (hp10 : ¬ p ∣ 10)
    (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    rot T (k * N) = (10 * k % p) * N := by
  have hp2 : 2 ≤ p := hp.two_le
  -- (a) x = k·N < 10^T: kN ≤ (p−1)N = (10^T − 1) − N < 10^T
  have hx : k * N < 10 ^ T := by
    have h1 : k * N ≤ (p - 1) * N := Nat.mul_le_mul_right N hk
    have h2 : (p - 1) * N = (10 ^ T - 1) - N := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, hpN]
    rw [h2] at h1
    have hpos : 0 < 10 ^ T := by positivity
    omega
  -- (b) r = 10·k % p ≠ 0: иначе p ∣ 10k, откуда p ∣ 10 или p ∣ k — оба нельзя
  have hr : 10 * k % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ 10 * k := Nat.dvd_of_mod_eq_zero h0
    have hpk : p ∣ k := (hp.dvd_mul.mp hdvd).resolve_left hp10
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hpk
    omega
  -- (c) 10·(k·N) ≡ r·N [MOD 10^T − 1] — разложение 10k = p·q + r
  have hmod : 10 * (k * N) ≡ (10 * k % p) * N [MOD 10 ^ T - 1] := by
    have hdiv : p * (10 * k / p) + 10 * k % p = 10 * k := Nat.div_add_mod (10 * k) p
    have heq : 10 * (k * N) = (10 * k / p) * (10 ^ T - 1) + (10 * k % p) * N := by
      calc 10 * (k * N) = (10 * k) * N := by ring
        _ = (p * (10 * k / p) + 10 * k % p) * N := by rw [hdiv]
        _ = (10 * k / p) * (p * N) + (10 * k % p) * N := by ring
        _ = (10 * k / p) * (10 ^ T - 1) + (10 * k % p) * N := by rw [hpN]
    show (10 * (k * N)) % (10 ^ T - 1) = ((10 * k % p) * N) % (10 ^ T - 1)
    rw [heq, Nat.mul_add_mod_self_right]
  have hmod' : rot T (k * N) ≡ (10 * k % p) * N [MOD 10 ^ T - 1] :=
    (rot_modEq T (k * N) hT).trans hmod
  -- (d) r·N < 10^T − 1: r ≤ p−1 ⟹ rN ≤ (p−1)N < 10^T − 1
  have hrN_lt : (10 * k % p) * N < 10 ^ T - 1 := by
    have hrp : 10 * k % p < p := Nat.mod_lt (10 * k) (by omega)
    have h1 : (10 * k % p) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N (by omega)
    have h2 : (p - 1) * N = (10 ^ T - 1) - N := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, hpN]
    rw [h2] at h1
    have h10T : 1 < 10 ^ T := Nat.one_lt_pow (by omega) (by norm_num)
    have hposm : 0 < 10 ^ T - 1 := Nat.sub_pos_of_lt h10T
    omega
  -- (e) остаток rot T (kN) равен r·N; значение rot не может быть 10^T − 1
  have hrot_lt : rot T (k * N) < 10 ^ T := rot_lt T (k * N) hT hx
  have hrot_le : rot T (k * N) ≤ 10 ^ T - 1 := by omega
  have hrN_pos : 0 < (10 * k % p) * N := Nat.mul_pos (Nat.pos_of_ne_zero hr) hN
  have hkey : rot T (k * N) % (10 ^ T - 1) = (10 * k % p) * N := by
    have h := hmod'
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hrN_lt] at h
  have hrot_lt_m : rot T (k * N) < 10 ^ T - 1 := by
    rcases Nat.lt_or_eq_of_le hrot_le with hlt | heq
    · exact hlt
    · exfalso
      have h0 : rot T (k * N) % (10 ^ T - 1) = 0 := by rw [heq, Nat.mod_self]
      rw [h0] at hkey
      exact hrN_pos.ne' hkey.symm
  exact (Nat.mod_eq_of_lt hrot_lt_m).symm.trans hkey

-- ============================================================
-- §6. ВИТРИНА p = 7: N = 142857 = (10^6 − 1)/7
-- ============================================================

/-- Нормировка циклического числа: (10^6 − 1)/7 = 142857. -/
theorem seven_N : (10 ^ 6 - 1) / 7 = 142857 := by norm_num

/-- Целочисленность: 7·142857 = 10^6 − 1 (гипотеза `hpN` теоремы rot_mul_cyclic). -/
theorem seven_mul_N : 7 * 142857 = 10 ^ 6 - 1 := by norm_num

/-- Период: 10^6 ≡ 1 [MOD 7] (ord_7(10) ∣ 6). -/
theorem ten_pow_six_mod_seven : 10 ^ 6 ≡ 1 [MOD 7] := by decide

/-- Минимальность: для 0 < k < 6 имеем 10^k ≢ 1 [MOD 7], т.е. ord_7(10) = 6 —
десятичная дробь 1/7 имеет период ровно 6 (отсюда T = 6 и N = 142857). -/
theorem ten_order_seven (k : ℕ) (hk1 : 0 < k) (hk6 : k < 6) :
    ¬ 10 ^ k ≡ 1 [MOD 7] := by
  interval_cases k <;> decide

/-- ГЛАВНАЯ ВИТРИНА: rot 6 (k·142857) = (10·k % 7)·142857 — таблица умножения
циклического числа 142857 на 1..6, записанная как правило поворота:
умножение k ↦ 10k mod 7 есть поворот цифр (цикл 1→3→2→6→4→5→1). -/
theorem cycle_seven (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 6) :
    rot 6 (k * 142857) = (10 * k % 7) * 142857 :=
  rot_mul_cyclic 6 7 142857 k (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hk1 hk

/-- Та же таблица в «развёрнутом» виде (индексы под поворотом считаются
явно, k = 1..6, через interval_cases + norm_num). -/
theorem cycle_table_rot (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 6) :
    rot 6 (142857 * k) = 142857 * (10 * k % 7) := by
  interval_cases k <;> norm_num [rot]

-- Явный цикл поворотов числа 142857 (каждый шаг — norm_num):
-- 142857 → 428571 → 285714 → 857142 → 571428 → 714285 → 142857.

/-- Шаг 1 цикла: rot 6 142857 = 428571 = 3·142857. -/
example : rot 6 142857 = 428571 := by norm_num [rot]

/-- Шаг 2 цикла: rot 6 428571 = 285714 = 2·142857. -/
example : rot 6 428571 = 285714 := by norm_num [rot]

/-- Шаг 3 цикла: rot 6 285714 = 857142 = 6·142857. -/
example : rot 6 285714 = 857142 := by norm_num [rot]

/-- Шаг 4 цикла: rot 6 857142 = 571428 = 4·142857. -/
example : rot 6 857142 = 571428 := by norm_num [rot]

/-- Шаг 5 цикла: rot 6 571428 = 714285 = 5·142857. -/
example : rot 6 571428 = 714285 := by norm_num [rot]

/-- Шаг 6 (замыкание): rot 6 714285 = 142857 = 1·142857. -/
example : rot 6 714285 = 142857 := by norm_num [rot]

/-- Обёртка: 142857·7 = 999999 = 10^6 − 1 ≡ 0, следующий поворот возвращает
цикл к началу («все девятки» — класс нуля в ℤ/(10^6 − 1)). -/
example : rot 6 (142857 * 6) = 142857 * 4 := by norm_num [rot]

/-- Итерации поворота (s = 0..5): (rot 6)^[s] 142857 = 142857·(10^s % 7). -/
theorem cycle_iter_table (s : ℕ) (hs : s ≤ 5) :
    (rot 6)^[s] 142857 = 142857 * (10 ^ s % 7) := by
  interval_cases s <;> decide

-- ============================================================
-- §7. TODO: ЧТО УШЛО БЫ В ПОЛНУЮ ФОРМАЛИЗАЦИЮ DLOG-ТЕОРЕМЫ
-- ============================================================
-- Доказанное ядро (R2 + rot_mul_cyclic) — арифметика ЗНАЧЕНИЙ. Полная теорема
-- «умножение циклического числа = поворот ЕГО ЦИФР» требует ещё:
--
-- 1) ЦИФРОВОЙ СЛОЙ. Нужны toDigits : ℕ → List ℕ (или Vector ℕ T) и ofDigits,
--    леммы ofDigits_toDigits, ofDigits (rotate l) = rot T (ofDigits l) при
--    |l| = T — т.е. доказательство, что `rot` на значениях = List.rotate на
--    списке цифр. Требуется индукция по списку + арифметика 10^i
--    (в файле отсутствует; это стандартный, но объёмный слой).
--
-- 2) ПЕРИОД И НОРМИРОВКА N. Из того, что ord_p(10) = T (порядок 10 в
--    (ZMod p)ˣ или в мультипликативной группе ℤ/p), следует p ∣ 10^T − 1,
--    т.е. N = (10^T − 1)/p ∈ ℕ, и N имеет ровно T цифр. Формализация —
--    теория порядка как в reptend_n3.lean (orderOf, IsCyclic, ...).
--    Для p = 7, T = 6 это проверено численно (§6: 7·142857 = 10^6 − 1).
--
-- 3) РАЗЛИЧИМОСТЬ СТРОК. Чтобы T перестановок rot^[s](N) (s = 0..T−1)
--    исчерпывали {k·N : 1 ≤ k ≤ p−1}, нужна инъективность: kN = k′N и
--    k ≠ k′ (1 ≤ k,k′ ≤ p−1) невозможна — следует из каноничности (R3)
--    и того, что 10^s mod p пробегает все классы. В числовом виде для p = 7
--    это §6.
--
-- 4) АЛГОРИТМ DLOG (s = dlog_10(k)) в Lean не нужен: существование s с
--    10^s ≡ k идёт из цикличности орбиты умножения на 10 по модулю p
--    (ord_p(10) = T), а не из вычислений. Дискретный логарифм — вне Lean.
--
-- Итог: R1 (витрины) и R2/R3 + числовое ядро DLOG-теоремы — machine-checked;
-- цифровой слой и теория порядка — честный TODO (в файле их нет).
-- ============================================================

end RotateShift
