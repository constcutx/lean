import Mathlib
import rotate_shift

-- ============================================================
-- rotate_neg.lean — ROT-NEG: «поворот с отрицанием» в ℤ/(bⁿ+1)  (LEANIFY §99, P2)
-- ============================================================
-- КОНТЕКСТ. В кольце ℤ/(bⁿ−1) умножение на базу b — циклический сдвиг цифровой
-- записи (ядро: rotate_shift.lean, переиспользовано в §5). В «негациклическом»
-- кольце ℤ/(bⁿ+1) выполнено bⁿ ≡ −1, и сдвиг идёт С ОТРИЦАНИЕМ выехавшего
-- старшего разряда: если x = q·bⁿ⁻¹ + r (q = x / bⁿ⁻¹ — старший разряд/блок,
-- r = x % bⁿ⁻¹ — младшие n−1 разрядов), то ТОЧНО
--     b·x + q = q·(bⁿ+1) + b·r,      т.е.   b·x = q·(bⁿ+1) + (b·r − q),
-- так что по модулю bⁿ+1:  b·x ≡ b·r − q  («сдвиг влево на разряд МИНУС
-- выехавший старший разряд»). Численный источник — ROTARITH
-- (ath/research/rotational_arithmetic.md §2, run-лог):
--     `142857·10 mod 1000001 = 428569 = 428570 − 1` (старший разряд 1 вычтен);
--     `0b10110100·2 mod 257 = 0b01100111 = 103 = 104 − 1`.
--
-- ЧТО ПРОВЕРЕНО В ЭТОМ ФАЙЛЕ (без sorry / axiom / native_decide):
--   N1 (§1–§2) — определение rotNeg (канонический представитель b·r − q в
--        [0, bⁿ+1)) и ТЕОРЕМА СДВИГА С ОТРИЦАНИЕМ для произвольной базы b:
--            mul_mod_rotNeg : (b·x) % (bⁿ+1) = rotNeg b n x   (x ≤ bⁿ, b ≥ 2, n ≥ 1);
--   N2 (§2) — «×bⁿ = −x»:  pow_mul_mod_neg : (bⁿ·x) % (bⁿ+1) = ((bⁿ+1) − x%(bⁿ+1))%(bⁿ+1)
--        (для всех x — чистое следствие bⁿ ≡ −1) и порядок: pow_two_n_mod : b^(2n) % (bⁿ+1) = 1;
--   N3 (§2) — итерации: rotNeg_iter_modEq : (rotNeg)^[k] x ≡ bᵏ·x (mod bⁿ+1),
--        замыкание rotNeg_iter_two_n : (rotNeg)^[2n] x = x (орбита ×b замкнута за 2n шагов);
--   N4 (§2) — ZMod-слой: zmod_pow_neg : bⁿ = −1 в ZMod (bⁿ+1); zmod_rotNeg:
--        образ rotNeg в ZMod = умножение на b (мост «значения ↔ кольцо», ср. §99-план);
--   N5 (§3) — витрины базы 10 (norm_num): 142857 ↦ 428569 = 428570 − 1; ×10⁶ = −x
--        (857144 = 1000001 − 142857); 10¹² ≡ 1; цикл из 12 поворотов; связь с циклическим
--        ядром: 428571 (цикл) − 428569 (негацикл) = 2 = удвоенный старший разряд;
--   N6 (§4) — другие базы: бинарная (180 ↦ 103 = 104 − 1; 2⁸·180 ≡ −180 mod 257; 2¹⁶ ≡ 1),
--        тернарная (3²+1 = 10: 8 ↦ 4);
--   N7 (§5) — СРАВНЕНИЕ С ЦИКЛИЧЕСКИМ ЯДРОМ (rotate_shift.lean): в ℤ/(10⁶+1)
--        RotateShift.rot 6 x ≡ rotNeg 10 6 x + 2·(x / 10⁵) — два поворота различаются
--        ровно удвоенным старшим разрядом (витрина 428571 = 428569 + 2).
--
-- ЧЕГО НЕТ (честный TODO, см. §6): цифровой слой (toDigits/ofDigits), минимальность
--   2n (ord(b) = 2n — в файле только делимость b^(2n) ≡ 1), алгоритмы/сложность.
-- ============================================================

namespace RotateNeg

-- ============================================================
-- §1. Определение: поворот с отрицанием
-- ============================================================

/-- `rotNeg b n x` — «поворот с отрицанием» записи `x` по модулю `bⁿ+1`:
канонический представитель в `[0, bⁿ+1)` значения `b·r − q`, где
`q = x / bⁿ⁻¹` — старший разряд (блок), `r = x % bⁿ⁻¹` — младшие `n−1`
разрядов. Формула: `(b·r + (bⁿ+1) − q) % (bⁿ+1)`.
Прибавление модуля делает значение неотрицательным; для `x ≤ bⁿ` имеем
`q ≤ b < bⁿ+1`, так что вычитание не усекается. -/
def rotNeg (b n x : ℕ) : ℕ :=
  (b * (x % b ^ (n - 1)) + (b ^ n + 1) - x / b ^ (n - 1)) % (b ^ n + 1)

/-- Оценка: значение поворота с отрицанием всегда лежит в `[0, bⁿ+1)`. -/
theorem rotNeg_lt (b n x : ℕ) : rotNeg b n x < b ^ n + 1 :=
  Nat.mod_lt _ (by positivity)

-- ============================================================
-- §2. Общая теория (произвольная база b)
-- ============================================================

/-- КЛЮЧЕВОЕ ТОЖДЕСТВО (значения): для `q = x / bⁿ⁻¹`, `r = x % bⁿ⁻¹`
`b·x + q = q·(bⁿ+1) + b·r`,
т.е. `b·x = q·(bⁿ+1) + (b·r − q)`: в кольце ℤ/(bⁿ+1) умножение на b — это
сдвиг с ВЫЧИТАНИЕМ выехавшего старшего разряда q. -/
theorem rotNeg_key (b n x : ℕ) (hn : 1 ≤ n) :
    b * x + x / b ^ (n - 1) =
      (x / b ^ (n - 1)) * (b ^ n + 1) + b * (x % b ^ (n - 1)) := by
  have hpow : b ^ n = b ^ (n - 1) * b := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact Nat.pow_succ b (n - 1)
  have hde : b ^ (n - 1) * (x / b ^ (n - 1)) + x % b ^ (n - 1) = x :=
    Nat.div_add_mod x (b ^ (n - 1))
  calc b * x + x / b ^ (n - 1)
      = b * (b ^ (n - 1) * (x / b ^ (n - 1)) + x % b ^ (n - 1)) +
          x / b ^ (n - 1) := by
        rw [hde]
    _ = (x / b ^ (n - 1)) * (b ^ n + 1) + b * (x % b ^ (n - 1)) := by
        rw [hpow]
        ring

/-- ГЛАВНАЯ ТЕОРЕМА (§99): для `x ≤ bⁿ` умножение на базу по модулю `bⁿ+1`
в ТОЧНОСТИ равно повороту с отрицанием:
`(b·x) % (bⁿ+1) = rotNeg b n x`.
(Условие `x ≤ bⁿ` обеспечивает `q = x / bⁿ⁻¹ ≤ b < bⁿ+1`; для `x < bⁿ` —
частный случай, `x = bⁿ` — граничное значение.) -/
theorem mul_mod_rotNeg (b n x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x ≤ b ^ n) :
    (b * x) % (b ^ n + 1) = rotNeg b n x := by
  set m := b ^ n + 1 with hm
  set d := b ^ (n - 1) with hd
  set q := x / d with hq
  set r := x % d with hr
  have hpow : b ^ n = d * b := by
    rw [hd]
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact Nat.pow_succ b (n - 1)
  have hd_pos : 0 < d := by
    rw [hd]
    positivity
  have hr_lt : r < d := by
    rw [hr]
    exact Nat.mod_lt x hd_pos
  have hq_le : q ≤ b := by
    rw [hq]
    apply Nat.div_le_of_le_mul
    rw [← hpow]
    exact hx
  have hd1 : 1 ≤ d := by
    rw [hd]
    exact Nat.one_le_pow (n - 1) b (by omega)
  have hb_lt_m : b < m := by
    rw [hm, hpow]
    calc b = 1 * b := (one_mul b).symm
      _ ≤ d * b := Nat.mul_le_mul_right b hd1
      _ < d * b + 1 := Nat.lt_succ_self _
  have hdq : d * q + r = x := by
    rw [hq, hr]
    exact Nat.div_add_mod x d
  have hkey : b * x + q = q * m + b * r := by
    rw [← hdq, hm, hpow]
    ring
  -- b·x + q ≡ b·r  (mod m): ключевое тождество с q·m ≡ 0
  have hA : b * x + q ≡ b * r [MOD m] := by
    show (b * x + q) % m = (b * r) % m
    rw [hkey, Nat.mul_add_mod_self_right]
  -- (b·r + m − q) + q = b·r + m ≡ b·r  (mod m)
  have hB : (b * r + m - q) + q ≡ b * r [MOD m] := by
    have hsub : (b * r + m - q) + q = b * r + m :=
      Nat.sub_add_cancel (by omega)
    show ((b * r + m - q) + q) % m = (b * r) % m
    rw [hsub, Nat.add_mod_right]
  have h4 : b * x ≡ b * r + m - q [MOD m] :=
    Nat.ModEq.add_right_cancel' q (hA.trans hB.symm)
  rw [rotNeg, ← hm, ← hd, ← hq, ← hr]
  exact h4

/-- Модулярная форма главной теоремы: `rotNeg b n x ≡ b·x [MOD bⁿ+1]` —
поворот с отрицанием есть умножение на b в ℤ/(bⁿ+1). -/
theorem rotNeg_modEq (b n x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x ≤ b ^ n) :
    rotNeg b n x ≡ b * x [MOD b ^ n + 1] := by
  show rotNeg b n x % (b ^ n + 1) = (b * x) % (b ^ n + 1)
  rw [Nat.mod_eq_of_lt (rotNeg_lt b n x)]
  exact (mul_mod_rotNeg b n x hb hn hx).symm

/-- ОЦЕНКА: для `x ≤ bⁿ` поворот снова лежит в `[0, bⁿ]` (в частности,
не выходит за канонический диапазон `[0, bⁿ+1)`). -/
theorem rotNeg_le_pow (b n y : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hy : y ≤ b ^ n) :
    rotNeg b n y ≤ b ^ n := by
  have h := mul_mod_rotNeg b n y hb hn hy
  rw [← h]
  have hlt := Nat.mod_lt (b * y) (show 0 < b ^ n + 1 by positivity)
  omega

/-- Итерации поворота с отрицанием не выходят за `[0, bⁿ+1)`. -/
theorem rotNeg_iter_lt (b n k y : ℕ) (hy : y < b ^ n + 1) :
    (rotNeg b n)^[k] y < b ^ n + 1 := by
  induction k with
  | zero => simpa using hy
  | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact rotNeg_lt b n _

/-- ОЦЕНКА ИТЕРАЦИЙ: для `y ≤ bⁿ` все итерации поворота лежат в `[0, bⁿ]`
(индукция + `rotNeg_le_pow`). -/
theorem rotNeg_iter_le (b n k y : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hy : y ≤ b ^ n) :
    (rotNeg b n)^[k] y ≤ b ^ n := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact rotNeg_le_pow b n _ hb hn ih

/-- ИТЕРАЦИИ: поворот на k разрядов = умножение на bᵏ в ℤ/(bⁿ+1):
`(rotNeg)^[k] x ≡ bᵏ·x [MOD bⁿ+1]` (для `x ≤ bⁿ`; индукция + сохранение
диапазона `rotNeg_iter_le`). -/
theorem rotNeg_iter_modEq (b n k x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x ≤ b ^ n) :
    (rotNeg b n)^[k] x ≡ b ^ k * x [MOD b ^ n + 1] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hle : (rotNeg b n)^[k] x ≤ b ^ n := rotNeg_iter_le b n k x hb hn hx
      calc rotNeg b n ((rotNeg b n)^[k] x)
          ≡ b * (rotNeg b n)^[k] x [MOD b ^ n + 1] := rotNeg_modEq b n _ hb hn hle
        _ ≡ b * (b ^ k * x) [MOD b ^ n + 1] := Nat.ModEq.mul_left b ih
        _ ≡ b ^ (k + 1) * x [MOD b ^ n + 1] := by
            have h : b * (b ^ k * x) = b ^ (k + 1) * x := by
              rw [Nat.pow_succ]
              ring
            rw [h]

/-- ПОРЯДОК ×b ДЕЛИТ 2n: `b^(2n) % (bⁿ+1) = 1` — два умножения на bⁿ
дают тождество (b^(2n) = (bⁿ)² ≡ (−1)² = 1). -/
theorem pow_two_n_mod (b n : ℕ) (hb : 1 ≤ b) :
    b ^ (2 * n) % (b ^ n + 1) = 1 := by
  have hfac : b ^ (2 * n) - 1 = (b ^ n + 1) * (b ^ n - 1) := by
    have h2 : b ^ (2 * n) = b ^ n * b ^ n := by
      rw [show 2 * n = n + n by ring, pow_add]
    rw [h2]
    simpa using Nat.mul_self_sub_mul_self_eq (b ^ n) 1
  have hpos : 1 ≤ b ^ (2 * n) := Nat.one_le_pow (2 * n) b (by omega)
  have hk : b ^ (2 * n) = (b ^ n + 1) * (b ^ n - 1) + 1 := by omega
  have hlt : 1 < b ^ n + 1 := by
    have h1n : 0 < b ^ n := pow_pos (by omega) n
    omega
  rw [hk, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- ЗАМЫКАНИЕ ОРБИТЫ: `(rotNeg)^[2n] x = x` для `x ≤ bⁿ` — умножение на bⁿ
дважды даёт тождество (ср. `pow_two_n_mod`); орбита поворота с отрицанием
замкнута за 2n шагов. -/
theorem rotNeg_iter_two_n (b n x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x ≤ b ^ n) :
    (rotNeg b n)^[2 * n] x = x := by
  have hiter : (rotNeg b n)^[2 * n] x ≡ b ^ (2 * n) * x [MOD b ^ n + 1] :=
    rotNeg_iter_modEq b n (2 * n) x hb hn hx
  have hpow : b ^ (2 * n) ≡ 1 [MOD b ^ n + 1] := by
    show b ^ (2 * n) % (b ^ n + 1) = 1 % (b ^ n + 1)
    have h1n : 0 < b ^ n := pow_pos (by omega) n
    rw [pow_two_n_mod b n (by omega), Nat.mod_eq_of_lt (by omega : 1 < b ^ n + 1)]
  have hone : b ^ (2 * n) * x ≡ x [MOD b ^ n + 1] := by
    have h := hpow.mul_right x
    rwa [one_mul] at h
  have hfin : (rotNeg b n)^[2 * n] x ≡ x [MOD b ^ n + 1] := hiter.trans hone
  have hlt : (rotNeg b n)^[2 * n] x < b ^ n + 1 :=
    rotNeg_iter_lt b n (2 * n) x (by omega)
  exact Nat.ModEq.eq_of_lt_of_lt hfin hlt (by omega)

/-- «×bⁿ = −x» (§99): `(bⁿ·x) % (bⁿ+1) = ((bⁿ+1) − x mod (bⁿ+1)) mod (bⁿ+1)`
для ВСЕХ x — чистое следствие `bⁿ ≡ −1` (bⁿ = (bⁿ+1) − 1): умножение на bⁿ
в ℤ/(bⁿ+1) есть смена знака. -/
theorem pow_mul_mod_neg (b n x : ℕ) :
    (b ^ n * x) % (b ^ n + 1) =
      (b ^ n + 1 - x % (b ^ n + 1)) % (b ^ n + 1) := by
  set m := b ^ n + 1 with hm
  set z := x % m with hz
  have hz_lt : z < m := by
    rw [hz]
    exact Nat.mod_lt x (by rw [hm]; positivity)
  have h0 : (b ^ n * x + z) % m = 0 := by
    have h1 : (b ^ n * x + x) % m = 0 := by
      have he : b ^ n * x + x = m * x := by
        rw [hm]
        ring
      rw [he, Nat.mul_mod_right]
    rw [hz, Nat.add_mod_mod, h1]
  have h1 : b ^ n * x + z ≡ 0 [MOD m] := by
    show (b ^ n * x + z) % m = 0 % m
    rw [h0, Nat.zero_mod]
  have h2 : (m - z) + z ≡ 0 [MOD m] := by
    have hsub : (m - z) + z = m := Nat.sub_add_cancel (le_of_lt hz_lt)
    show ((m - z) + z) % m = 0 % m
    rw [hsub, Nat.mod_self, Nat.zero_mod]
  have h3 : b ^ n * x ≡ m - z [MOD m] :=
    Nat.ModEq.add_right_cancel' z (h1.trans h2.symm)
  exact h3

/-- ГРАНИЧНЫЙ СЛУЧАЙ: `x = bⁿ⁻¹` (единица в старшем разряде) переходит в
`bⁿ ≡ −1`: `rotNeg b n (bⁿ⁻¹) = bⁿ`. Аналог циклического `rot 100000 = 1`. -/
theorem rotNeg_pow_pred (b n : ℕ) (hb : 1 ≤ b) :
    rotNeg b n (b ^ (n - 1)) = b ^ n := by
  have hd : 0 < b ^ (n - 1) := pow_pos (by omega) _
  rw [rotNeg, Nat.mod_self, Nat.mul_zero, Nat.zero_add, Nat.div_self hd,
    show b ^ n + 1 - 1 = b ^ n by omega,
    Nat.mod_eq_of_lt (Nat.lt_succ_self (b ^ n))]

-- ============================================================
-- §2.1. ZMod-слой: соотношение bⁿ = −1 и умножение на b
-- ============================================================

/-- Соотношение негациклического кольца: `bⁿ = −1` в `ZMod (bⁿ+1)`. -/
theorem zmod_pow_neg (b n : ℕ) : ((b : ZMod (b ^ n + 1)) ^ n) = -1 := by
  have h : ((b ^ n + 1 : ℕ) : ZMod (b ^ n + 1)) = 0 := ZMod.natCast_self (b ^ n + 1)
  push_cast at h
  rw [eq_neg_iff_add_eq_zero]
  exact h

/-- «×bⁿ = −x» в ZMod: `bⁿ·x = −x`. -/
theorem zmod_pow_mul_neg (b n x : ℕ) :
    ((b : ZMod (b ^ n + 1)) ^ n) * (x : ZMod (b ^ n + 1)) =
      -(x : ZMod (b ^ n + 1)) := by
  rw [zmod_pow_neg]
  ring

/-- Мост «значения ↔ кольцо»: образ `rotNeg` в `ZMod (bⁿ+1)` равен умножению
на b (для `x ≤ bⁿ`). -/
theorem zmod_rotNeg (b n x : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hx : x ≤ b ^ n) :
    ((rotNeg b n x : ℕ) : ZMod (b ^ n + 1)) =
      (b : ZMod (b ^ n + 1)) * (x : ZMod (b ^ n + 1)) := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact rotNeg_modEq b n x hb hn hx

-- ============================================================
-- §3. ВИТРИНЫ БАЗЫ 10 (норм-числа: norm_num)
-- ============================================================

/-- Общая витрина: для любого x ≤ 10⁶ умножение на 10 по модулю 1000001 —
поворот с отрицанием. -/
theorem rotNeg_ten_six (x : ℕ) (hx : x ≤ 10 ^ 6) :
    (10 * x) % (10 ^ 6 + 1) = rotNeg 10 6 x :=
  mul_mod_rotNeg 10 6 x (by norm_num) (by norm_num) hx

/-- Общая витрина: ×10⁶ = −x в ℤ/(10⁶+1). -/
theorem rotNeg_ten_six_pow (x : ℕ) :
    (10 ^ 6 * x) % (10 ^ 6 + 1) =
      (10 ^ 6 + 1 - x % (10 ^ 6 + 1)) % (10 ^ 6 + 1) :=
  pow_mul_mod_neg 10 6 x

/-- Общая витрина итераций: (rotNeg 10 6)^[k] ≡ 10ᵏ·x (mod 10⁶+1). -/
theorem rotNeg_ten_six_iter (k x : ℕ) (hx : x ≤ 10 ^ 6) :
    (rotNeg 10 6)^[k] x ≡ 10 ^ k * x [MOD 10 ^ 6 + 1] :=
  rotNeg_iter_modEq 10 6 k x (by norm_num) (by norm_num) hx

/-- Общая витрина замыкания: 12 негациклических поворотов — тождество. -/
theorem rotNeg_ten_six_two_six (x : ℕ) (hx : x ≤ 10 ^ 6) :
    (rotNeg 10 6)^[12] x = x := by
  have h := rotNeg_iter_two_n 10 6 x (by norm_num) (by norm_num) hx
  have h26 : 2 * 6 = (12 : ℕ) := by norm_num
  rwa [h26] at h

/-- ГЛАВНАЯ ВИТРИНА: 142857·10 mod 1000001 = 428569 (сдвиг 428570 минус
старший разряд 1). -/
theorem neg_shift_142857 : rotNeg 10 6 142857 = 428569 := by norm_num [rotNeg]

/-- То же через умножение: (10·142857) mod (10⁶+1) = 428569. -/
theorem neg_shift_142857_ring : (10 * 142857) % (10 ^ 6 + 1) = 428569 := by norm_num

/-- Формула «сдвиг минус вычитание» на числах: rotNeg = 10·r − q. -/
theorem neg_shift_142857_shift_minus :
    rotNeg 10 6 142857 = 10 * (142857 % 10 ^ 5) - 142857 / 10 ^ 5 := by
  norm_num [rotNeg]

/-- Сдвиг дал 428570, старший разряд 1 вычтен: rotNeg = 428570 − 1. -/
theorem neg_shift_142857_sub_one : rotNeg 10 6 142857 = 428570 - 1 := by
  norm_num [rotNeg]

/-- Циклический сосед (ядро rotate_shift.lean): rot 6 142857 = 428571. -/
theorem cyc_shift_142857 : RotateShift.rot 6 142857 = 428571 := by
  norm_num [RotateShift.rot]

/-- Разница двух поворотов 142857 — удвоенный старший разряд: 428571 − 428569 = 2. -/
theorem cyc_sub_neg_142857 :
    RotateShift.rot 6 142857 - rotNeg 10 6 142857 = 2 := by
  norm_num [RotateShift.rot, rotNeg]

/-- Сумма двух поворотов 142857 — удвоенный чистый сдвиг: 428571 + 428569 = 2·428570. -/
theorem cyc_add_neg_142857 :
    RotateShift.rot 6 142857 + rotNeg 10 6 142857 = 2 * 428570 := by
  norm_num [RotateShift.rot, rotNeg]

/-- Проверка вопроса «428571+428569 = 999999+?»: сумма равна 857140 = 2·428570
(никакого «999999 + …» нет; правильные тождества: разность = 2·q, сумма = 2·(10r)). -/
theorem check_sum_428571_428569 : 428571 + 428569 = 2 * 428570 := by norm_num

/-- Численно: сумма поворотов равна 857140. -/
theorem check_sum_428571_428569' : 428571 + 428569 = 857140 := by norm_num

/-- Проверка «428569·10 mod 999999»: в циклическом кольце ℤ/(10⁶−1) это 285694
(циклический поворот 428569); аккуратно — это ДРУГОЕ кольцо. -/
theorem check_428569_cyc : (428569 * 10) % 999999 = 285694 := by norm_num

/-- Тот же 428569 в негациклическом кольце: 428569·10 mod 1000001 = 285686. -/
theorem check_428569_neg : (428569 * 10) % (10 ^ 6 + 1) = 285686 := by norm_num

/-- Циклический поворот 428569 средствами ядра: rot 6 428569 = 285694. -/
theorem check_428569_rot_cyc : RotateShift.rot 6 428569 = 285694 := by
  norm_num [RotateShift.rot]

/-- Негациклический поворот 428569: rotNeg 10 6 428569 = 285686. -/
theorem check_428569_rot_neg : rotNeg 10 6 428569 = 285686 := by norm_num [rotNeg]

/-- Разность колец на 428569 — удвоенный старший разряд (4): 285694 − 285686 = 8. -/
theorem check_428569_diff :
    (428569 * 10) % 999999 - (428569 * 10) % (10 ^ 6 + 1) =
      2 * (428569 / 10 ^ 5) := by
  norm_num

/-- «×bⁿ = −x» численно: 142857·10⁶ mod 1000001 = 857144. -/
theorem pow_mul_142857 : (10 ^ 6 * 142857) % (10 ^ 6 + 1) = 857144 := by norm_num

/-- Тот же факт в форме дополнения: 857144 = 1000001 − 142857. -/
theorem pow_mul_142857'_complement :
    (10 ^ 6 * 142857) % (10 ^ 6 + 1) = 10 ^ 6 + 1 - 142857 := by norm_num

/-- −x и x дополняют модуль: 142857 + 857144 = 1000001. -/
theorem minus_x_sum : 142857 + 857144 = 10 ^ 6 + 1 := by norm_num

/-- Двойное отрицание: 857144·10⁶ mod 1000001 = 142857 (×(−1)·(−1) = ×1). -/
theorem double_neg : (857144 * 10 ^ 6) % (10 ^ 6 + 1) = 142857 := by norm_num

/-- 10⁶ ≡ −1: остаток 10⁶ по модулю 10⁶+1 равен 10⁶. -/
theorem pow_six_mod : (10 ^ 6) % (10 ^ 6 + 1) = 10 ^ 6 := by norm_num

/-- Порядок ×10 делит 12 = 2·6: 10¹² ≡ 1 (mod 1000001). -/
theorem order_twelve : (10 ^ 12) % (10 ^ 6 + 1) = 1 := by norm_num

/-- Витрина rotNeg для x = bⁿ⁻¹: 100000 ↦ 1000000 = 10⁶ ≡ −1. -/
theorem ten_pow_pred_rot : rotNeg 10 6 100000 = 10 ^ 6 := by norm_num [rotNeg]

/-- Шаг 6 цикла: после шести поворотов 142857 ↦ 857144 = −142857. -/
theorem rotNeg_cycle_six : (rotNeg 10 6)^[6] 142857 = 857144 := by decide

/-- Замыкание: после 12 поворотов цикл возвращается к 142857. -/
theorem rotNeg_cycle_twelve : (rotNeg 10 6)^[12] 142857 = 142857 := by decide

/-- Полный цикл из 13 значений (k = 0..12) одной строкой. -/
theorem rotNeg_cycle_list :
    ((List.range 13).map (fun k => (rotNeg 10 6)^[k] 142857)) =
      [142857, 428569, 285686, 856858, 568572, 685715, 857144,
       571432, 714315, 143143, 431429, 314286, 142857] := by decide

-- ============================================================
-- §3.1. ZMod-витрины базы 10
-- ============================================================

/-- 10⁶ = −1 в ZMod (1000001). -/
theorem zmod_ten_six : ((10 : ZMod (10 ^ 6 + 1)) ^ 6) = -1 := zmod_pow_neg 10 6

/-- ×10⁶ = −x в ZMod (1000001). -/
theorem zmod_ten_six_mul (x : ℕ) :
    ((10 : ZMod (10 ^ 6 + 1)) ^ 6) * (x : ZMod (10 ^ 6 + 1)) =
      -(x : ZMod (10 ^ 6 + 1)) :=
  zmod_pow_mul_neg 10 6 x

/-- Образ rotNeg(142857) = 428569 в ZMod (1000001) равен 10·142857. -/
theorem zmod_rotNeg_ten_six :
    ((rotNeg 10 6 142857 : ℕ) : ZMod (10 ^ 6 + 1)) =
      (10 : ZMod (10 ^ 6 + 1)) * (142857 : ZMod (10 ^ 6 + 1)) :=
  zmod_rotNeg 10 6 142857 (by norm_num) (by norm_num) (by norm_num)

-- ============================================================
-- §4. ДРУГИЕ БАЗЫ (обобщение базы проверено численно)
-- ============================================================

/-- Бинарная витрина ROTARITH: 0b10110100·2 mod 257 = 0b01100111 = 103 = 104 − 1. -/
theorem binary_180 : (2 * 180) % (2 ^ 8 + 1) = 103 := by norm_num

/-- То же как поворот с отрицанием: rotNeg 2 8 180 = 103. -/
theorem binary_180_rot : rotNeg 2 8 180 = 103 := by norm_num [rotNeg]

/-- Формула «сдвиг минус старший разряд» бинарно: 2·(180 % 2⁷) − 180 / 2⁷ = 104 − 1. -/
theorem binary_180_shift_minus :
    rotNeg 2 8 180 = 2 * (180 % 2 ^ 7) - 180 / 2 ^ 7 := by
  norm_num [rotNeg]

/-- ×2⁸ = −x в ℤ/(257): 2⁸·180 mod 257 = 257 − 180 = 77. -/
theorem binary_pow_mul : (2 ^ 8 * 180) % (2 ^ 8 + 1) = 2 ^ 8 + 1 - 180 := by
  norm_num

/-- Граница: 2⁸ ≡ −1, 2¹⁶ ≡ 1 (mod 257). -/
theorem binary_order : (2 ^ 16) % (2 ^ 8 + 1) = 1 := by norm_num

/-- Граничное значение: rotNeg 2 8 128 = 256 = 2⁸ ≡ −1. -/
theorem binary_pow_pred : rotNeg 2 8 128 = 256 := by norm_num [rotNeg]

/-- Тернарная витрина: ℤ/(3²+1) = ℤ/10, 8 ↦ 10·(8 % 3) − (8 / 3) = 6 − 2 = 4. -/
theorem ternary_8 : rotNeg 3 2 8 = 4 := by norm_num [rotNeg]

/-- То же через умножение: (3·8) mod 10 = 4. -/
theorem ternary_8_ring : (3 * 8) % (3 ^ 2 + 1) = 4 := by norm_num

/-- ×3² = −x тернарно: 3²·5 mod 10 = 5 (= −5 mod 10). -/
theorem ternary_pow_mul : (3 ^ 2 * 5) % (3 ^ 2 + 1) = 5 := by norm_num

-- ============================================================
-- §5. СРАВНЕНИЕ С ЦИКЛИЧЕСКИМ ЯДРОМ (rotate_shift.lean)
-- ============================================================

/-- Переиспользование ядра rotate_shift: циклический поворот по модулю 10⁶−1. -/
theorem cyc_rotate_modEq (x : ℕ) : RotateShift.rot 6 x ≡ 10 * x [MOD 999999] :=
  RotateShift.rot_modEq_six' x

/-- ГЛАВНАЯ СВЯЗКА ДВУХ КОЛЕЦ: в ℤ/(10⁶+1) циклический поворот (ядро
rotate_shift.lean) и поворот с отрицанием отличаются ровно на УДВОЕННЫЙ
старший разряд: RotateShift.rot 6 x ≡ rotNeg 10 6 x + 2·(x / 10⁵).
(rot = 10r + q, rotNeg ≡ 10r − q  ⟹  rot − rotNeg ≡ 2q.) -/
theorem rot_vs_rotNeg (x : ℕ) (hx : x ≤ 10 ^ 6) :
    RotateShift.rot 6 x ≡ rotNeg 10 6 x + 2 * (x / 10 ^ 5) [MOD 10 ^ 6 + 1] := by
  set m := 10 ^ 6 + 1 with hm
  set q := x / 10 ^ 5 with hq
  set r := x % 10 ^ 5 with hr
  have hde : 10 ^ 5 * q + r = x := by
    rw [hq, hr]
    exact Nat.div_add_mod x (10 ^ 5)
  have hkey : 10 * x + q = q * m + 10 * r := by
    rw [← hde, hm]
    ring
  have hA : rotNeg 10 6 x ≡ 10 * x [MOD m] :=
    rotNeg_modEq 10 6 x (by norm_num) (by norm_num) hx
  have hkey' : 10 * x + q ≡ 10 * r [MOD m] := by
    show (10 * x + q) % m = (10 * r) % m
    rw [hkey, Nat.mul_add_mod_self_right]
  have h1 : rotNeg 10 6 x + q ≡ 10 * r [MOD m] :=
    (hA.add_right q).trans hkey'
  have h2 : (rotNeg 10 6 x + q) + q ≡ 10 * r + q [MOD m] := h1.add_right q
  have h3 : RotateShift.rot 6 x = 10 * r + q := by
    have h61 : (6 : ℕ) - 1 = 5 := by norm_num
    rw [RotateShift.rot, h61, ← hr, ← hq]
    ring
  have h4 : rotNeg 10 6 x + 2 * q ≡ RotateShift.rot 6 x [MOD m] := by
    rw [h3]
    have heq : rotNeg 10 6 x + 2 * q = (rotNeg 10 6 x + q) + q := by ring
    rw [heq]
    exact h2
  exact h4.symm

/-- Численная витрина связки: 428571 = 428569 + 2·1. -/
theorem rot_vs_rotNeg_142857 :
    RotateShift.rot 6 142857 = rotNeg 10 6 142857 + 2 * (142857 / 10 ^ 5) := by
  norm_num [RotateShift.rot, rotNeg]

-- ============================================================
-- §6. ЧЕСТНЫЙ TODO (что осталось за рамками файла)
-- ============================================================
-- 1) ЦИФРОВОЙ СЛОЙ: toDigits / ofDigits и утверждение «rotNeg на значениях =
--    List.rotate / негациклическая перестановка цифр» (аналогично TODO
--    rotate_shift.lean §7) — объёмная индукция по списку цифр.
-- 2) МИНИМАЛЬНОСТЬ ПОРЯДКА: здесь доказано лишь b^(2n) ≡ 1 (mod bⁿ+1)
--    (pow_two_n_mod) и замыкание орбиты за 2n шагов; утверждение «порядок ×b
--    равен РОВНО 2n» (нет меньшего k) требует арифметики/оценок по цифрам.
-- 3) СЛОЖНОСТЬ/АЛГОРИТМЫ (поворот вместо умножения как в ROTARITH §4) —
--    программные замеры вне Lean.
-- ============================================================

end RotateNeg
