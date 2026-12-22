import Mathlib

-- ============================================================
-- rota_music.lean — РОТАЦИОННАЯ АРИФМЕТИКА И МУЗЫКА (LEANIFY, A11)
-- ============================================================
-- Специализации численных результатов проекта (БЕЗ sorry/axiom/native_decide):
--
--  §1 РОТАЦИЯ. В кольце ℤ/(bⁿ−1) умножение на b — циклический сдвиг цифровой
--     записи (rot b n). Доказаны: точное тождество деления, КЛЮЧЕВОЙ СЛУЧАЙ
--     на значениях  (b·x) % (bⁿ−1) = rot b n x  (x < bⁿ, x ≠ bⁿ−1; граничный
--     случай x = bⁿ−1 — класс нуля: rot = bⁿ−1 ≡ 0), итерации (×bᵏ) и
--     «периодное» следствие: p·N = bⁿ−1 ⟹ (bᵏ·N) % (bⁿ−1) = (bᵏ % p)·N.
--     Витрины: 142857 → 428571 (10·142857 mod 999999), полный цикл из 6 поворотов,
--     бинарный случай 0b10110100·2 mod 255 = 0b01101001.
--     (Численный источник: ath/research/rotational_arithmetic.md §2; числовое ядро
--      базы 10 — ath/lean/rotate_shift.lean.)
--
--  §2 ДЕВЯТКИ (casting out nines). n ≡ сумма цифр [MOD 9] (mathlib:
--     Nat.modEq_nine_digits_sum), делимость на 9 через сумму цифр (Nat.nine_dvd_iff);
--     витрины: 142857 → 27 → 0 (mod 9), блок 142857142857 → 54; ВСЕ повороты
--     142857 кратны 9 (следствие §1).
--
--  §3 МУЗЫКА. Пифагорейская комма: 2¹⁹ < 3¹² (12 квинт больше 7 октав:
--     (3/2)¹² > 2⁷); комма МЕНЬШЕ полутона: 3¹⁴⁴ < 2²²⁹, т.е.
--     (3¹²/2¹⁹)¹² < 2 ⟺ 3¹²/2¹⁹ < 2^(1/12) = полутон (равномерный темперированный).
--     Численно: 3¹² = 531441, 2¹⁹ = 524288, комма 7153/524288 ≈ 1.01364 (~23.46 цента);
--     3¹⁴⁴ ≈ 5.075·10⁶⁸ < 2²²⁹ ≈ 8.627·10⁶⁸. Обратное неравенство (кома > полутона)
--     ложно — доказано отрицание.
-- ============================================================

namespace RotaMusic

/-! ## §1. Ротация: умножение на b = циклический сдвиг в ℤ/(bⁿ−1) -/

/-- `rot b n x` — циклический сдвиг `n`-разрядной записи числа `x` в базе `b`
на один разряд влево: младшие `n−1` разряда сдвигаются вверх, старший разряд
переезжает в конец. Формула: при `d = b^(n−1)` имеем
`rot b n x = (x % d) * b + x / d`.
(Ср. численные витрины `ath/research/rotational_arithmetic.md` §2:
142857·10 mod 999999 = 428571.) -/
def rot (b n x : ℕ) : ℕ := (x % b ^ (n - 1)) * b + x / b ^ (n - 1)

/-! Вспомогательная арифметика (граничные значения поворота). -/

/-- Граничная оценка: при `2 ≤ b`, `2 ≤ D` выполнено
`(D−2)·b + (b−1) < D·b − 1`. Это «строгость» случая `r ≤ d−2`
в граничной лемме `rot_eq_last_iff`. -/
private theorem sub_two_mul_add_lt (b D : ℕ) (hb : 2 ≤ b) (hD : 2 ≤ D) :
    (D - 2) * b + (b - 1) < D * b - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  rw [show 2 + k - 2 = k by omega, Nat.add_mul]
  omega

/-- Тождество: при `1 ≤ b`, `1 ≤ d` имеем `(d−1)·b + (b−1) = d·b − 1`
(запись из одних цифр `b−1`: `d·(b−1) + (d−1) = d·b − 1`). -/
private theorem sub_one_mul_add_pred (b d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    (d - 1) * b + (b - 1) = d * b - 1 := by
  have h1 : (d - 1) * b = d * b - b := by rw [Nat.sub_mul, one_mul]
  have h2 : b ≤ d * b := by
    have := Nat.mul_le_mul_right b hd
    simpa using this
  omega

/-- КЛЮЧЕВОЕ ТОЖДЕСТВО (значения): при `1 ≤ b`, `1 ≤ n`
`b·x = (x / bⁿ⁻¹)·(bⁿ−1) + rot b n x`.
Смысл: строка «b·x» отличается от строки «x» циклическим сдвигом цифр ровно
на слагаемое, кратное `bⁿ−1`; в кольце ℤ/(bⁿ−1) это и есть поворот. -/
theorem rot_eq (b n x : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    b * x = (x / b ^ (n - 1)) * (b ^ n - 1) + rot b n x := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : b ^ n = b ^ (n - 1) * b := by
    conv_lhs => rw [← hn']
    exact Nat.pow_succ b (n - 1)
  have hbd : 1 ≤ b ^ (n - 1) * b := by
    have h1 : 0 < b ^ (n - 1) * b := Nat.mul_pos (pow_pos (by omega) _) (by omega)
    omega
  have hm : (b ^ n - 1) + 1 = b ^ (n - 1) * b := by
    rw [hpow]
    exact Nat.sub_add_cancel hbd
  calc
    b * x = b * (x % b ^ (n - 1) + b ^ (n - 1) * (x / b ^ (n - 1))) := by
      rw [Nat.mod_add_div]
    _ = b * (x % b ^ (n - 1)) + (b ^ (n - 1) * b) * (x / b ^ (n - 1)) := by ring
    _ = b * (x % b ^ (n - 1)) + ((b ^ n - 1) + 1) * (x / b ^ (n - 1)) := by rw [← hm]
    _ = (x / b ^ (n - 1)) * (b ^ n - 1) + rot b n x := by
      rw [rot, Nat.add_mul, one_mul]
      ac_rfl

/-- СРАВНЕНИЕ ПО МОДУЛЮ (для ВСЕХ x, без граничных условий):
`rot b n x ≡ b·x [MOD bⁿ−1]` — поворот на разряд есть умножение на `b`
в кольце ℤ/(bⁿ−1). -/
theorem rot_modEq (b n x : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    rot b n x ≡ b * x [MOD b ^ n - 1] := by
  show rot b n x % (b ^ n - 1) = (b * x) % (b ^ n - 1)
  rw [rot_eq b n x hb hn, Nat.mul_add_mod_self_right]

/-- ОЦЕНКА: при `2 ≤ b`, `1 ≤ n`, `x < bⁿ` поворот снова лежит в `[0, bⁿ)`. -/
theorem rot_lt (b n x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x < b ^ n) :
    rot b n x < b ^ n := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : b ^ n = b ^ (n - 1) * b := by
    conv_lhs => rw [← hn']
    exact Nat.pow_succ b (n - 1)
  have hd : 0 < b ^ (n - 1) := pow_pos (by omega) _
  have hr : x % b ^ (n - 1) < b ^ (n - 1) := Nat.mod_lt x hd
  have hq : x / b ^ (n - 1) < b := by
    apply Nat.div_lt_of_lt_mul
    rw [← hpow]
    exact hx
  rw [rot, hpow]
  have h1 : (x % b ^ (n - 1)) * b ≤ (b ^ (n - 1) - 1) * b :=
    Nat.mul_le_mul_right b (by omega)
  have h2 : (b ^ (n - 1) - 1) * b + (b - 1) = b ^ (n - 1) * b - 1 :=
    sub_one_mul_add_pred b (b ^ (n - 1)) (by omega) (by omega)
  have hdb : 1 ≤ b ^ (n - 1) * b := by
    have := Nat.mul_pos hd (by omega : 0 < b)
    omega
  omega

/-- ГРАНИЧНОЕ ЗНАЧЕНИЕ: поворот «всех девяток» — снова «все девятки»
(в записи из `b−1` сдвиг ничего не меняет). -/
theorem rot_last (b n : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    rot b n (b ^ n - 1) = b ^ n - 1 := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : b ^ n = b ^ (n - 1) * b := by
    conv_lhs => rw [← hn']
    exact Nat.pow_succ b (n - 1)
  have hd : 0 < b ^ (n - 1) := pow_pos (by omega) _
  have hdecomp : b ^ n - 1 = (b - 1) * b ^ (n - 1) + (b ^ (n - 1) - 1) := by
    have h := sub_one_mul_add_pred (b ^ (n - 1)) b (by omega) (by omega)
    rw [h]
    rw [hpow, Nat.mul_comm b (b ^ (n - 1))]
  have hmod : (b ^ n - 1) % b ^ (n - 1) = b ^ (n - 1) - 1 := by
    rw [hdecomp, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (show b ^ (n - 1) - 1 < b ^ (n - 1) by omega)]
  have hdiv : (b ^ n - 1) / b ^ (n - 1) = b - 1 := by
    rw [hdecomp]
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [show b - 1 + 1 = b by omega]
      have h2 := sub_one_mul_add_pred (b ^ (n - 1)) b (by omega) (by omega)
      rw [h2]
      have h3 : 1 ≤ b * b ^ (n - 1) := by
        have := Nat.mul_pos (by omega : 0 < b) hd
        omega
      omega
  rw [rot, hmod, hdiv, sub_one_mul_add_pred b (b ^ (n - 1)) (by omega) (by omega),
    ← hpow]

/-- ГРАНИЧНАЯ ХАРАКТЕРИЗАЦИЯ: для `x < bⁿ` значение `rot b n x` равно `bⁿ−1`
ровно тогда, когда `x = bⁿ−1` (запись из одних цифр `b−1`; как вычет — класс
нуля, и «представитель» `bⁿ−1` в `[0, bⁿ)` переходит сам в себя). -/
theorem rot_eq_last_iff (b n x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x < b ^ n) :
    rot b n x = b ^ n - 1 ↔ x = b ^ n - 1 := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : b ^ n = b ^ (n - 1) * b := by
    conv_lhs => rw [← hn']
    exact Nat.pow_succ b (n - 1)
  have hd : 0 < b ^ (n - 1) := pow_pos (by omega) _
  have hble : b ≤ b ^ (n - 1) * b := by
    have := Nat.mul_le_mul_right b (show 1 ≤ b ^ (n - 1) by omega)
    simpa using this
  have hdle : b ^ (n - 1) ≤ b ^ (n - 1) * b := by
    have := Nat.mul_le_mul_left (b ^ (n - 1)) (show 1 ≤ b by omega)
    simpa using this
  constructor
  · intro h
    have hrot : (x % b ^ (n - 1)) * b + x / b ^ (n - 1) = b ^ n - 1 := by
      have h1 := h
      rw [rot] at h1
      exact h1
    have hr_lt : x % b ^ (n - 1) < b ^ (n - 1) := Nat.mod_lt x hd
    have hq_lt : x / b ^ (n - 1) < b := by
      apply Nat.div_lt_of_lt_mul
      rw [← hpow]
      exact hx
    have hr : x % b ^ (n - 1) = b ^ (n - 1) - 1 := by
      by_contra hne
      have hrle : x % b ^ (n - 1) ≤ b ^ (n - 1) - 2 := by omega
      have hD2 : 2 ≤ b ^ (n - 1) := by
        by_contra hlt
        have h1 : b ^ (n - 1) = 1 := by omega
        exact hne (by rw [h1]; simp [Nat.mod_one])
      have h1 : (x % b ^ (n - 1)) * b + x / b ^ (n - 1)
          ≤ (b ^ (n - 1) - 2) * b + (b - 1) := by
        have hmul := Nat.mul_le_mul_right b hrle
        omega
      have h2 : (b ^ (n - 1) - 2) * b + (b - 1) < b ^ (n - 1) * b - 1 :=
        sub_two_mul_add_lt b (b ^ (n - 1)) hb hD2
      omega
    have hq : x / b ^ (n - 1) = b - 1 := by
      have h' : (b ^ (n - 1) - 1) * b + x / b ^ (n - 1) = b ^ (n - 1) * b - 1 := by
        have hh := hrot
        rw [hpow] at hh
        rw [hr] at hh
        exact hh
      rw [Nat.sub_mul, one_mul] at h'
      omega
    have hxde : x = b ^ (n - 1) * (b - 1) + (b ^ (n - 1) - 1) := by
      calc x = b ^ (n - 1) * (x / b ^ (n - 1)) + x % b ^ (n - 1) :=
            (Nat.div_add_mod x (b ^ (n - 1))).symm
        _ = b ^ (n - 1) * (b - 1) + (b ^ (n - 1) - 1) := by rw [hq, hr]
    rw [hxde, Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
    omega
  · intro h
    rw [h]
    exact rot_last b n hb hn

/-- КЛЮЧЕВОЙ СЛУЧАЙ: для `x < bⁿ`, `x ≠ bⁿ−1` умножение на основание по
модулю `bⁿ−1` В ТОЧНОСТИ равно циклическому сдвигу:
`(b·x) % (bⁿ−1) = rot b n x`.
(Единственное исключение `x = bⁿ−1` — запись из одних цифр `b−1`: её поворот
не меняет запись, но как вычет это 0; см. `rot_last` и `rot_modEq`.) -/
theorem rot_mul_mod_of_lt (b n x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x < b ^ n)
    (hne : x ≠ b ^ n - 1) :
    (b * x) % (b ^ n - 1) = rot b n x := by
  have hcongr : rot b n x % (b ^ n - 1) = (b * x) % (b ^ n - 1) :=
    rot_modEq b n x (by omega) hn
  have hlt : rot b n x < b ^ n := rot_lt b n x hb hn hx
  have hne' : rot b n x ≠ b ^ n - 1 :=
    fun h => hne ((rot_eq_last_iff b n x hb hn hx).mp h)
  have hlt' : rot b n x < b ^ n - 1 := by omega
  rw [← hcongr, Nat.mod_eq_of_lt hlt']

/-- Частный случай базы 10, n = 6: `(10·x) % (10⁶−1) = rot 10 6 x`
для шестизначного `x`, кроме `x = 999999`. -/
theorem move_six (x : ℕ) (hx : x < 10 ^ 6) (hne : x ≠ 10 ^ 6 - 1) :
    (10 * x) % (10 ^ 6 - 1) = rot 10 6 x :=
  rot_mul_mod_of_lt 10 6 x (by norm_num) (by norm_num) hx hne

/-- То же в ориентации «поворот = остаток». -/
theorem move_six' (x : ℕ) (hx : x < 10 ^ 6) (hne : x ≠ 10 ^ 6 - 1) :
    rot 10 6 x = (10 * x) % (10 ^ 6 - 1) :=
  (move_six x hx hne).symm

/-! ### §1.1 Витрины (численные результаты `rotational_arithmetic.md` §2) -/

/-- 10·142857 mod 999999 = 428571 (сдвиг 142857 влево на разряд). -/
theorem shift_142857 : (10 * 142857) % 999999 = 428571 := by norm_num

/-- Заворачивание переполнения: 100000·10 mod 999999 = 1 (10⁶ ≡ 1). -/
theorem shift_100000 : (10 * 100000) % 999999 = 1 := by norm_num

/-- Граничное значение: 10·999999 mod 999999 = 0 (все девятки — класс нуля). -/
theorem shift_999999 : (10 * 999999) % 999999 = 0 := by norm_num

/-- Значение поворота: rot 10 6 142857 = 428571. -/
theorem rot_six_142857 : rot 10 6 142857 = 428571 := by norm_num [rot]

/-- Значение поворота: rot 10 6 100000 = 1 (старший разряд в младший). -/
theorem rot_six_100000 : rot 10 6 100000 = 1 := by norm_num [rot]

/-- Витрина ключевого случая: rot 10 6 142857 = (10·142857) mod 999999. -/
theorem rot_eq_mod_142857 : rot 10 6 142857 = (10 * 142857) % 999999 :=
  (move_six' 142857 (by norm_num) (by norm_num)).trans (by norm_num [rot])

/-- Граничный случай поворота: rot 10 6 999999 = 999999. -/
theorem rot_six_999999 : rot 10 6 999999 = 999999 := by norm_num [rot]

/-- Шаг 1 цикла: rot 10 6 142857 = 428571 (= 3·142857). -/
theorem rot_cycle_1 : rot 10 6 142857 = 428571 := by norm_num [rot]

/-- Шаг 2 цикла: rot 10 6 428571 = 285714 (= 2·142857). -/
theorem rot_cycle_2 : rot 10 6 428571 = 285714 := by norm_num [rot]

/-- Шаг 3 цикла: rot 10 6 285714 = 857142 (= 6·142857). -/
theorem rot_cycle_3 : rot 10 6 285714 = 857142 := by norm_num [rot]

/-- Шаг 4 цикла: rot 10 6 857142 = 571428 (= 4·142857). -/
theorem rot_cycle_4 : rot 10 6 857142 = 571428 := by norm_num [rot]

/-- Шаг 5 цикла: rot 10 6 571428 = 714285 (= 5·142857). -/
theorem rot_cycle_5 : rot 10 6 571428 = 714285 := by norm_num [rot]

/-- Шаг 6 (замыкание): rot 10 6 714285 = 142857 (= 1·142857). -/
theorem rot_cycle_6 : rot 10 6 714285 = 142857 := by norm_num [rot]

/-- Полный цикл поворотов 142857 одной строкой (k = 0..5). -/
theorem rot_cycle_list :
    ((List.range 6).map (fun k => (rot 10 6)^[k] 142857))
      = [142857, 428571, 285714, 857142, 571428, 714285] := by decide

/-- Тот же цикл как ТАБЛИЦА УМНОЖЕНИЯ: k-й поворот = (10ᵏ mod 7)·142857. -/
theorem rot_cycle_multiples :
    ((List.range 6).map (fun k => (rot 10 6)^[k] 142857))
      = (([1, 3, 2, 6, 4, 5] : List ℕ).map (fun m => m * 142857)) := by decide

/-- Бинарная витрина: 0b10110100·2 mod 255 = 0b01101001 (180 → 105). -/
theorem shift_binary : (2 * 180) % 255 = 105 := by norm_num

/-- Та же бинарная витрина как поворот: rot 2 8 180 = 105. -/
theorem rot_binary : rot 2 8 180 = 105 := by norm_num [rot]

/-- Бинарный ключевой случай: (2·180) mod 255 = rot 2 8 180. -/
theorem shift_binary' : (2 * 180) % 255 = rot 2 8 180 := by norm_num [rot]

/-! ### §1.2 Итерации: поворот на k разрядов = умножение на bᵏ -/

/-- Итерации поворота по модулю: `(rot b n)^[k] x ≡ bᵏ·x [MOD bⁿ−1]`
(для всех x). -/
theorem rot_iter_modEq (b n k x : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (rot b n)^[k] x ≡ b ^ k * x [MOD b ^ n - 1] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc rot b n ((rot b n)^[k] x)
          ≡ b * (rot b n)^[k] x [MOD b ^ n - 1] := rot_modEq b n _ hb hn
        _ ≡ b * (b ^ k * x) [MOD b ^ n - 1] := Nat.ModEq.mul_left b ih
        _ ≡ b ^ (k + 1) * x [MOD b ^ n - 1] := by
            have h : b * (b ^ k * x) = b ^ (k + 1) * x := by
              rw [Nat.pow_succ]
              ring
            rw [h]

/-- Версия на значениях: для `x < bⁿ−1` итерации поворота совпадают с
остатками степеней основания: `(bᵏ·x) % (bⁿ−1) = (rot b n)^[k] x`. -/
theorem rot_iter_mod_of_lt (b n k x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hx : x < b ^ n - 1) :
    (b ^ k * x) % (b ^ n - 1) = (rot b n)^[k] x := by
  have hM : 0 < b ^ n - 1 := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  induction k with
  | zero =>
      rw [pow_zero, one_mul, Function.iterate_zero_apply, Nat.mod_eq_of_lt hx]
  | succ k ih =>
      have hlt : (rot b n)^[k] x < b ^ n - 1 := by
        rw [← ih]
        exact Nat.mod_lt _ hM
      have hlt' : (rot b n)^[k] x < b ^ n := by omega
      have hne : (rot b n)^[k] x ≠ b ^ n - 1 := by omega
      have hp : b ^ (k + 1) * x = b * (b ^ k * x) := by
        rw [Nat.pow_succ]
        ring
      have hmod : (b * (b ^ k * x)) % (b ^ n - 1)
          = (b * ((b ^ k * x) % (b ^ n - 1))) % (b ^ n - 1) := by
        simp only [Nat.mul_mod, Nat.mod_mod]
      rw [hp, hmod, ih, Function.iterate_succ_apply']
      exact rot_mul_mod_of_lt b n ((rot b n)^[k] x) hb hn hlt' hne

/-! ### §1.3 Числа-периоды: p·N = bⁿ−1 ⟹ умножение = поворот -/

/-- «ПЕРИОДНОЕ» СЛЕДСТВИЕ (обобщение таблицы умножения циклического числа):
если `p·N = bⁿ−1`, то для любого `k`
`(bᵏ·N) % (bⁿ−1) = (bᵏ % p)·N` — умножение сводится к повороту индекса
(10ᵏ mod p — дискретный логарифм) в кольце ℤ/(bⁿ−1). -/
theorem cyclic_mul_mod (b n p N k : ℕ) (hp : 1 ≤ p) (hN : 1 ≤ N)
    (hpN : p * N = b ^ n - 1) :
    (b ^ k * N) % (b ^ n - 1) = (b ^ k % p) * N := by
  have hM1 : 1 ≤ b ^ n - 1 := by
    rw [← hpN]
    have h1 : 0 < p * N := Nat.mul_pos (by omega) (by omega)
    omega
  have hdecomp : b ^ k * N
      = (b ^ k / p) * (b ^ n - 1) + (b ^ k % p) * N := by
    calc b ^ k * N = (p * (b ^ k / p) + b ^ k % p) * N := by rw [Nat.div_add_mod]
      _ = (b ^ k / p) * (p * N) + (b ^ k % p) * N := by ring
      _ = (b ^ k / p) * (b ^ n - 1) + (b ^ k % p) * N := by rw [hpN]
  have hlt : (b ^ k % p) * N < b ^ n - 1 := by
    have h1 : b ^ k % p ≤ p - 1 := by
      have := Nat.mod_lt (b ^ k) (show 0 < p by omega)
      omega
    calc (b ^ k % p) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N h1
      _ = p * N - N := by rw [Nat.sub_mul, one_mul]
      _ = b ^ n - 1 - N := by rw [hpN]
      _ < b ^ n - 1 := by omega
  rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Витрина p = 7, N = 142857, n = 6 (10⁶−1 = 7·142857):
`(10ᵏ·142857) % 999999 = (10ᵏ mod 7)·142857` — таблица умножения циклического
числа как таблица поворотов. -/
theorem seven_cyclic_mul (k : ℕ) :
    (10 ^ k * 142857) % 999999 = (10 ^ k % 7) * 142857 := by
  have h := cyclic_mul_mod 10 6 7 142857 k (by norm_num) (by norm_num) (by norm_num)
  rwa [show 10 ^ 6 - 1 = 999999 by norm_num] at h

/-- ГЛАВНАЯ ВИТРИНА: k-кратный поворот 142857 равен умножению на `10ᵏ mod 7`:
`(rot 10 6)^[k] 142857 = (10ᵏ mod 7)·142857`. Орбита поворота исчерпывает
таблицу умножения 142857 на 1..6 (порядок 10 mod 7 равен 6). -/
theorem seven_rot_mul (k : ℕ) :
    (rot 10 6)^[k] 142857 = (10 ^ k % 7) * 142857 := by
  have h1 := rot_iter_mod_of_lt 10 6 k 142857 (by norm_num) (by norm_num)
    (by norm_num : 142857 < 10 ^ 6 - 1)
  have h2 := seven_cyclic_mul k
  have h3 : (10 ^ k * 142857) % (10 ^ 6 - 1) = (10 ^ k % 7) * 142857 := by
    rw [show 10 ^ 6 - 1 = 999999 by norm_num]
    exact h2
  exact h1.symm.trans h3

/-! ## §2. Casting out nines: делимость на 9 через сумму цифр -/

/-- CASTING OUT NINES (mathlib: `Nat.modEq_nine_digits_sum`):
`n ≡ сумма цифр(n) [MOD 9]` (цифры — в базе 10, порядок не важен для суммы). -/
theorem cast_out_nines (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 9] :=
  Nat.modEq_nine_digits_sum n

/-- Делимость на 9 через сумму цифр (mathlib: `Nat.nine_dvd_iff`):
`9 ∣ n ↔ 9 ∣ сумма цифр(n)`. -/
theorem nine_dvd_iff_digit_sum (n : ℕ) : 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum :=
  Nat.nine_dvd_iff n

/-- Сумма цифр 142857 = 1+4+2+8+5+7 = 27. -/
theorem digits_sum_142857 : (Nat.digits 10 142857).sum = 27 := by decide

/-- Витрина: 142857 ≡ 27 [MOD 9]. -/
theorem modEq_142857 : (142857 : ℕ) ≡ 27 [MOD 9] := by
  have h := Nat.modEq_nine_digits_sum 142857
  rwa [digits_sum_142857] at h

/-- Следствие витрины: 27 ≡ 0 [MOD 9], значит 142857 ≡ 0, т.е. 9 ∣ 142857. -/
theorem nine_dvd_142857 : 9 ∣ 142857 := by decide

/-- Сумма цифр блока-повтора: 142857142857 → 54. -/
theorem digits_sum_block : (Nat.digits 10 142857142857).sum = 54 := by decide

/-- Блок-сумма: 142857142857 ≡ 54 ≡ 0 [MOD 9] (ср. §3.1 `rotational_arithmetic.md`). -/
theorem modEq_block : (142857142857 : ℕ) ≡ 54 [MOD 9] := by decide

/-- ИНВАРИАНТНОСТЬ ПРИ ПОВОРОТАХ (§1 + §2): любой поворот 142857 делится на 9 —
`9 ∣ (rot 10 6)^[k] 142857` для всех k (следствие `seven_rot_mul` и 9 ∣ 142857). -/
theorem nine_dvd_seven_rot (k : ℕ) : 9 ∣ (rot 10 6)^[k] 142857 := by
  rw [seven_rot_mul k]
  exact dvd_mul_of_dvd_right nine_dvd_142857 (10 ^ k % 7)

/-! ## §3. Музыка: пифагорейская комма и полутон -/

/-- ПИФАГОРЕЙСКАЯ КОММА > 1 (в логарифмическом смысле): 3¹² > 2¹⁹,
т.е. 12 чистых квинт (3/2)¹² больше 7 октав 2⁷.
Численно: 3¹² = 531441, 2¹⁹ = 524288, разность 7153. -/
theorem comma_pos : 2 ^ 19 < 3 ^ 12 := by norm_num

/-- Двенадцать квинт больше семи октав в рациональной форме: (3/2)¹² > 2⁷. -/
theorem twelve_fifths_gt_seven_octaves : (2 : ℚ) ^ 7 < ((3 : ℚ) / 2) ^ 12 := by
  norm_num

/-- Точное значение коммы: 3¹²/2¹⁹ = 531441/524288. -/
theorem comma_value : (3 : ℚ) ^ 12 / 2 ^ 19 = 531441 / 524288 := by norm_num

/-- Комма больше единицы: 1 < 3¹²/2¹⁹ (≈ 1.01364, ~23.46 цента). -/
theorem comma_gt_one : (1 : ℚ) < (3 : ℚ) ^ 12 / 2 ^ 19 := by norm_num

/-- Комма меньше целого тона: 3¹²/2¹⁹ < 2. -/
theorem comma_lt_two : (3 : ℚ) ^ 12 / 2 ^ 19 < 2 := by norm_num

/-- КОММА МЕНЬШЕ ПОЛУТОНА (точная целочисленная форма):
3¹⁴⁴ < 2²²⁹. Эквивалентно (3¹²/2¹⁹)¹² < 2, т.е. 3¹²/2¹⁹ < 2^(1/12) —
полутон равномерной темперации равен корню 12-й степени из 2. -/
theorem comma_lt_semitone : 3 ^ 144 < 2 ^ 229 := by norm_num

/-- Та же граница в рациональной форме: (3¹²/2¹⁹)¹² < 2. -/
theorem comma_pow12_lt_two : (((3 : ℚ) ^ 12) / 2 ^ 19) ^ 12 < 2 := by norm_num

/-- Та же граница в «натуральной» форме (без дробей):
(3¹²)¹² < 2·(2¹⁹)¹², т.е. 3¹⁴⁴ < 2²²⁹ — эквивалент `comma_pow12_lt_two`
после умножения на (2¹⁹)¹². -/
theorem comma_pow12_lt_two_nat :
    (3 ^ 12) ^ 12 < 2 * (2 ^ 19) ^ 12 := by norm_num

/-- КОММА МЕНЬШЕ ПОЛУТОНА (вещественная форма):
3¹²/2¹⁹ < 2^(1/12), где 2^(1/12) — полутон (12-TET). -/
theorem comma_lt_semitone_root :
    ((3 : ℝ) ^ 12 / 2 ^ 19) < (2 : ℝ) ^ ((12 : ℝ)⁻¹) := by
  rw [Real.lt_rpow_inv_iff_of_pos (by positivity) (by norm_num)
    (by norm_num : (0 : ℝ) < 12)]
  norm_num

/-- То же с явной записью `1/12` для полутона. -/
theorem comma_lt_semitone_root' :
    ((3 : ℝ) ^ 12 / 2 ^ 19) < (2 : ℝ) ^ ((1 : ℝ) / 12) := by
  rw [one_div]
  exact comma_lt_semitone_root

/-- Обратное (ложное) неравенство: комма НЕ больше полутона;
`¬ (2^(1/12) < 3¹²/2¹⁹)` — «настоящая» квинта ниже темперированной. -/
theorem semitone_gt_comma_not : ¬ ((2 : ℝ) ^ ((12 : ℝ)⁻¹) < (3 : ℝ) ^ 12 / 2 ^ 19) :=
  not_lt.mpr (le_of_lt comma_lt_semitone_root)

/-! ## §4. Честный TODO (что осталось за рамками файла) -/
-- 1) ЦИФРОВОЙ СЛОЙ. `rot` здесь — арифметика ЗНАЧЕНИЙ; тождество
--    «rot b n x = значение числа с циклически сдвинутым списком цифр»
--    (ofDigits (List.rotate l) = rot b n (ofDigits l), |l| = n) не формализовано
--    (объёмная индукция по списку цифр; см. TODO `rotate_shift.lean` §7).
-- 2) ТЕОРИЯ ПЕРИОДА. Для приложений нужно «ord_p(10) = n ⟹ p·N = 10ⁿ−1,
--    N = (10ⁿ−1)/p — число-период» — теория порядка в (ZMod p)ˣ, не входит.
--    Здесь `hpN : p·N = bⁿ−1` берётся гипотезой (для 7·142857 = 10⁶−1 —
--    проверено norm_num).
-- 3) ЦЕНТЫ. «Комма ≈ 23.46 цента < 100 центов» использует log₂; формализован
--    точный алгебраический эквивалент (3¹⁴⁴ < 2²²⁹ и 3¹²/2¹⁹ < 2^(1/12)),
--    без анализа (логарифмов и вещественной оценки 1200·log₂).
-- 4) БЛОК-СУММЫ как алгоритм быстрого приведения (mod bᵏ−1 суммой k-значных
--    блоков) — численные замеры в `rotational_arithmetic.md` §3, в Lean не
--    формализованы (сложность/время — вне рамок).

end RotaMusic
