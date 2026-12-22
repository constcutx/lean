/-
# weiferich_witnesses.lean — machine-checked витрины пар Вифериха

Знаменитые «пары Вифериха» (численные факты, впервые найденные
вычислениями, здесь — машинно проверенные в Lean 4 + Mathlib):

  * p = 1093, b = 2 :  2^1092 ≡ 1 (mod 1093²),  1093² = 1194649
        (1093 — первая пара Вифериха по базе 2; найдена ~1913, Мейснер)
  * p = 3511, b = 2 :  2^3510 ≡ 1 (mod 3511²),  3511² = 12327121
        (3511 — вторая пара Вифериха по базе 2; найдена Биди ~1930-е)
  * p =  487, b = 10: 10^486 ≡ 1 (mod 487²),   487² = 237169
        (487 — знаменитая пара Вифериха по базе 10)
  * p =    3, b = 10: 10^2 ≡ 1 (mod 3²),       3² = 9 (тривиальная витрина)

ТЕХНИКА (без sorry/axiom/native_decide — всё norm_num/ring/rw).
`norm_num` НЕ сокращает элементы ZMod n по модулю n: он вычислит
(65536 : ZMod 1194649)^2 = 4294967296, но не отождествит результат с 204141
(проверено: такая цель остаётся нерешённой). Поэтому каждый шаг лестницы
квадратов

    2^(2^(k+1)) = (2^(2^k))²

доказывается на уровне ℕ (`x² % n = y` — с этим norm_num справляется,
все произведения < 1.5·10¹²), а затем результат переносится в ZMod n двумя
лифтинг-леммами:

  ww_zmod_nat_of_mod : a % n = b ⟹ (a : ZMod n) = (b : ZMod n)
  ww_zmod_sq_of_mod  : x² % n = y ⟹ (x : ZMod n)² = (y : ZMod n)

Финальная сборка показателя — в ZMod через pow_add (1092 = 1024+64+4,
3510 = 2048+1024+256+128+32+16+4+2, 486 = 256+128+64+32+4+2); произведение
значений лестницы сворачивается в один Nat-каст (`push_cast; ring`), который
затем закрывается `norm_num`: итоговое произведение < n² и сравнимо с 1.

Малые шаги лестницы (значение < n) закрываются norm_num прямо в ZMod.

Сборка (cwd = ath/lean):
  python3 m2_compile.py weiferich_witnesses.lean --olean
-/

import Mathlib

namespace WeiferichWitnesses

-- ============================================================
-- §0. ЛИФТИНГ-ЛЕММЫ: числовое сравнение по модулю ⟶ равенство в ZMod n
-- ============================================================

/-- `a % n = b ⟹ (a : ZMod n) = (b : ZMod n)` (сравнение через
нат-представитель). -/
lemma ww_zmod_nat_of_mod {n a b : ℕ} (h : a % n = b) : (a : ZMod n) = (b : ZMod n) := by
  rw [← h, ZMod.natCast_mod]

/-- `x² % n = y ⟹ (x : ZMod n)² = (y : ZMod n)` — основной шаг лестницы
квадратов: квадрат переносится из ℕ-арифметики (mod n) в ZMod n. -/
lemma ww_zmod_sq_of_mod {n x y : ℕ} (h : x ^ 2 % n = y) :
    (x : ZMod n) ^ 2 = (y : ZMod n) := by
  rw [← Nat.cast_pow]
  exact ww_zmod_nat_of_mod h

-- ============================================================
-- §1. ПРОСТОТЫ И КВАДРАТЫ ЧИСЕЛ ВИТРИН
-- ============================================================

theorem ww_prime_1093 : Nat.Prime 1093 := by norm_num
theorem ww_prime_3511 : Nat.Prime 3511 := by norm_num
theorem ww_prime_487 : Nat.Prime 487 := by norm_num

theorem ww_sq_1093 : 1093 ^ 2 = 1194649 := by norm_num
theorem ww_sq_3511 : 3511 ^ 2 = 12327121 := by norm_num
theorem ww_sq_487 : 487 ^ 2 = 237169 := by norm_num
theorem ww_sq_3 : 3 ^ 2 = 9 := by norm_num

-- ============================================================
-- §2. p = 1093, b = 2:  лестница квадратов до 2^1024 (mod 1194649)
--   2^1 = 2, 2^2 = 4, 2^4 = 16, 2^8 = 256, 2^16 = 65536,
--   2^32 = 204141, 2^64 = 606814, 2^128 = 153273,
--   2^256 = 1034593, 2^512 = 1064629, 2^1024 = 917050
-- ============================================================

theorem ww_1093_pow2 : (2 : ZMod 1194649) ^ 2 = 4 := by norm_num
theorem ww_1093_pow4 : (2 : ZMod 1194649) ^ 4 = 16 := by norm_num
theorem ww_1093_pow8 : (2 : ZMod 1194649) ^ 8 = 256 := by norm_num
theorem ww_1093_pow16 : (2 : ZMod 1194649) ^ 16 = 65536 := by norm_num

/-- 65536² = 4294967296 ≡ 204141 (mod 1194649). -/
theorem ww_1093_pow32 : (2 : ZMod 1194649) ^ 32 = 204141 := by
  calc (2 : ZMod 1194649) ^ 32 = ((2 : ZMod 1194649) ^ 16) ^ 2 := by rw [← pow_mul]
    _ = (65536 : ZMod 1194649) ^ 2 := by rw [ww_1093_pow16]
    _ = 204141 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_1093_pow64 : (2 : ZMod 1194649) ^ 64 = 606814 := by
  calc (2 : ZMod 1194649) ^ 64 = ((2 : ZMod 1194649) ^ 32) ^ 2 := by rw [← pow_mul]
    _ = (204141 : ZMod 1194649) ^ 2 := by rw [ww_1093_pow32]
    _ = 606814 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_1093_pow128 : (2 : ZMod 1194649) ^ 128 = 153273 := by
  calc (2 : ZMod 1194649) ^ 128 = ((2 : ZMod 1194649) ^ 64) ^ 2 := by rw [← pow_mul]
    _ = (606814 : ZMod 1194649) ^ 2 := by rw [ww_1093_pow64]
    _ = 153273 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_1093_pow256 : (2 : ZMod 1194649) ^ 256 = 1034593 := by
  calc (2 : ZMod 1194649) ^ 256 = ((2 : ZMod 1194649) ^ 128) ^ 2 := by rw [← pow_mul]
    _ = (153273 : ZMod 1194649) ^ 2 := by rw [ww_1093_pow128]
    _ = 1034593 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_1093_pow512 : (2 : ZMod 1194649) ^ 512 = 1064629 := by
  calc (2 : ZMod 1194649) ^ 512 = ((2 : ZMod 1194649) ^ 256) ^ 2 := by rw [← pow_mul]
    _ = (1034593 : ZMod 1194649) ^ 2 := by rw [ww_1093_pow256]
    _ = 1064629 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_1093_pow1024 : (2 : ZMod 1194649) ^ 1024 = 917050 := by
  calc (2 : ZMod 1194649) ^ 1024 = ((2 : ZMod 1194649) ^ 512) ^ 2 := by rw [← pow_mul]
    _ = (1064629 : ZMod 1194649) ^ 2 := by rw [ww_1093_pow512]
    _ = 917050 := ww_zmod_sq_of_mod (by norm_num)

/-- 🎯 ПЕРВАЯ ПАРА ВИФЕРИХА (база 2): 2^1092 ≡ 1 (mod 1093²).
1092 = 1024 + 64 + 4; 917050·606814·16 ≡ 1 (mod 1194649). -/
theorem ww_1093 : (2 : ZMod 1194649) ^ 1092 = 1 := by
  calc (2 : ZMod 1194649) ^ 1092
      = (2 : ZMod 1194649) ^ 1024 * (2 : ZMod 1194649) ^ 64 * (2 : ZMod 1194649) ^ 4 := by
          rw [show (1092 : ℕ) = 1024 + 64 + 4 by norm_num, pow_add, pow_add]
    _ = (917050 : ZMod 1194649) * (606814 : ZMod 1194649) * (16 : ZMod 1194649) := by
          rw [ww_1093_pow1024, ww_1093_pow64, ww_1093_pow4]
    _ = ((917050 * 606814 * 16 : ℕ) : ZMod 1194649) := by
          push_cast
          ring
    _ = 1 := ww_zmod_nat_of_mod (by norm_num)

/-- Числовая форма витрины 1093: `2^1092 % 1194649 = 1`. -/
theorem ww_1093_nat : 2 ^ 1092 % 1194649 = 1 := by
  have h : ((2 ^ 1092 : ℕ) : ZMod 1194649) = 1 := by
    rw [Nat.cast_pow]
    exact ww_1093
  have hm : 2 ^ 1092 % 1194649 = 1 % 1194649 :=
    (ZMod.natCast_eq_natCast_iff (2 ^ 1092) 1 1194649).mp h
  rwa [Nat.mod_eq_of_lt (by norm_num : 1 < 1194649)] at hm

/-- Витрина 1093 в исходной формулировке «mod 1093²». -/
theorem ww_1093_sq : (2 : ZMod (1093 ^ 2)) ^ 1092 = 1 := by
  rw [ww_sq_1093]
  exact ww_1093

-- ============================================================
-- §3. p = 3511, b = 2:  лестница квадратов до 2^2048 (mod 12327121)
--   2^1 = 2, 2^2 = 4, 2^4 = 16, 2^8 = 256, 2^16 = 65536,
--   2^32 = 5129188, 2^64 = 3246902, 2^128 = 9157347, 2^256 = 697606,
--   2^512 = 4048398, 2^1024 = 2640854, 2^2048 = 4162203
-- ============================================================

theorem ww_3511_pow2 : (2 : ZMod 12327121) ^ 2 = 4 := by norm_num
theorem ww_3511_pow4 : (2 : ZMod 12327121) ^ 4 = 16 := by norm_num
theorem ww_3511_pow8 : (2 : ZMod 12327121) ^ 8 = 256 := by norm_num
theorem ww_3511_pow16 : (2 : ZMod 12327121) ^ 16 = 65536 := by norm_num

/-- 65536² = 4294967296 ≡ 5129188 (mod 12327121). -/
theorem ww_3511_pow32 : (2 : ZMod 12327121) ^ 32 = 5129188 := by
  calc (2 : ZMod 12327121) ^ 32 = ((2 : ZMod 12327121) ^ 16) ^ 2 := by rw [← pow_mul]
    _ = (65536 : ZMod 12327121) ^ 2 := by rw [ww_3511_pow16]
    _ = 5129188 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_3511_pow64 : (2 : ZMod 12327121) ^ 64 = 3246902 := by
  calc (2 : ZMod 12327121) ^ 64 = ((2 : ZMod 12327121) ^ 32) ^ 2 := by rw [← pow_mul]
    _ = (5129188 : ZMod 12327121) ^ 2 := by rw [ww_3511_pow32]
    _ = 3246902 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_3511_pow128 : (2 : ZMod 12327121) ^ 128 = 9157347 := by
  calc (2 : ZMod 12327121) ^ 128 = ((2 : ZMod 12327121) ^ 64) ^ 2 := by rw [← pow_mul]
    _ = (3246902 : ZMod 12327121) ^ 2 := by rw [ww_3511_pow64]
    _ = 9157347 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_3511_pow256 : (2 : ZMod 12327121) ^ 256 = 697606 := by
  calc (2 : ZMod 12327121) ^ 256 = ((2 : ZMod 12327121) ^ 128) ^ 2 := by rw [← pow_mul]
    _ = (9157347 : ZMod 12327121) ^ 2 := by rw [ww_3511_pow128]
    _ = 697606 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_3511_pow512 : (2 : ZMod 12327121) ^ 512 = 4048398 := by
  calc (2 : ZMod 12327121) ^ 512 = ((2 : ZMod 12327121) ^ 256) ^ 2 := by rw [← pow_mul]
    _ = (697606 : ZMod 12327121) ^ 2 := by rw [ww_3511_pow256]
    _ = 4048398 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_3511_pow1024 : (2 : ZMod 12327121) ^ 1024 = 2640854 := by
  calc (2 : ZMod 12327121) ^ 1024 = ((2 : ZMod 12327121) ^ 512) ^ 2 := by rw [← pow_mul]
    _ = (4048398 : ZMod 12327121) ^ 2 := by rw [ww_3511_pow512]
    _ = 2640854 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_3511_pow2048 : (2 : ZMod 12327121) ^ 2048 = 4162203 := by
  calc (2 : ZMod 12327121) ^ 2048 = ((2 : ZMod 12327121) ^ 1024) ^ 2 := by rw [← pow_mul]
    _ = (2640854 : ZMod 12327121) ^ 2 := by rw [ww_3511_pow1024]
    _ = 4162203 := ww_zmod_sq_of_mod (by norm_num)

/-- 🎯 ВТОРАЯ ПАРА ВИФЕРИХА (база 2): 2^3510 ≡ 1 (mod 3511²).
3510 = 2048+1024+256+128+32+16+4+2;
4162203·2640854·697606·9157347·5129188·65536·16·4 ≡ 1 (mod 12327121). -/
theorem ww_3511 : (2 : ZMod 12327121) ^ 3510 = 1 := by
  calc (2 : ZMod 12327121) ^ 3510
      = (2 : ZMod 12327121) ^ 2048 * (2 : ZMod 12327121) ^ 1024 *
          (2 : ZMod 12327121) ^ 256 * (2 : ZMod 12327121) ^ 128 *
          (2 : ZMod 12327121) ^ 32 * (2 : ZMod 12327121) ^ 16 *
          (2 : ZMod 12327121) ^ 4 * (2 : ZMod 12327121) ^ 2 := by
          rw [show (3510 : ℕ) = 2048 + 1024 + 256 + 128 + 32 + 16 + 4 + 2 by norm_num,
              pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    _ = (4162203 : ZMod 12327121) * (2640854 : ZMod 12327121) *
          (697606 : ZMod 12327121) * (9157347 : ZMod 12327121) *
          (5129188 : ZMod 12327121) * (65536 : ZMod 12327121) *
          (16 : ZMod 12327121) * (4 : ZMod 12327121) := by
          rw [ww_3511_pow2048, ww_3511_pow1024, ww_3511_pow256, ww_3511_pow128,
              ww_3511_pow32, ww_3511_pow16, ww_3511_pow4, ww_3511_pow2]
    _ = ((4162203 * (2640854 * (697606 * (9157347 * (5129188 *
          (65536 * (16 * 4)))))) : ℕ) : ZMod 12327121) := by
          push_cast
          ring
    _ = 1 := ww_zmod_nat_of_mod (by norm_num)

/-- Числовая форма витрины 3511: `2^3510 % 12327121 = 1`. -/
theorem ww_3511_nat : 2 ^ 3510 % 12327121 = 1 := by
  have h : ((2 ^ 3510 : ℕ) : ZMod 12327121) = 1 := by
    rw [Nat.cast_pow]
    exact ww_3511
  have hm : 2 ^ 3510 % 12327121 = 1 % 12327121 :=
    (ZMod.natCast_eq_natCast_iff (2 ^ 3510) 1 12327121).mp h
  rwa [Nat.mod_eq_of_lt (by norm_num : 1 < 12327121)] at hm

/-- Витрина 3511 в исходной формулировке «mod 3511²». -/
theorem ww_3511_sq : (2 : ZMod (3511 ^ 2)) ^ 3510 = 1 := by
  rw [ww_sq_3511]
  exact ww_3511

-- ============================================================
-- §4. p = 487, b = 10:  лестница квадратов до 10^256 (mod 237169)
--   10^1 = 10, 10^2 = 100, 10^4 = 10000, 10^8 = 151851,
--   10^16 = 207345, 10^32 = 87226, 10^64 = 230725,
--   10^128 = 20561, 10^256 = 119563
-- ============================================================

theorem ww_487_pow2 : (10 : ZMod 237169) ^ 2 = 100 := by norm_num
theorem ww_487_pow4 : (10 : ZMod 237169) ^ 4 = 10000 := by norm_num

/-- 10000² = 100000000 ≡ 151851 (mod 237169). -/
theorem ww_487_pow8 : (10 : ZMod 237169) ^ 8 = 151851 := by
  calc (10 : ZMod 237169) ^ 8 = ((10 : ZMod 237169) ^ 4) ^ 2 := by rw [← pow_mul]
    _ = (10000 : ZMod 237169) ^ 2 := by rw [ww_487_pow4]
    _ = 151851 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_487_pow16 : (10 : ZMod 237169) ^ 16 = 207345 := by
  calc (10 : ZMod 237169) ^ 16 = ((10 : ZMod 237169) ^ 8) ^ 2 := by rw [← pow_mul]
    _ = (151851 : ZMod 237169) ^ 2 := by rw [ww_487_pow8]
    _ = 207345 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_487_pow32 : (10 : ZMod 237169) ^ 32 = 87226 := by
  calc (10 : ZMod 237169) ^ 32 = ((10 : ZMod 237169) ^ 16) ^ 2 := by rw [← pow_mul]
    _ = (207345 : ZMod 237169) ^ 2 := by rw [ww_487_pow16]
    _ = 87226 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_487_pow64 : (10 : ZMod 237169) ^ 64 = 230725 := by
  calc (10 : ZMod 237169) ^ 64 = ((10 : ZMod 237169) ^ 32) ^ 2 := by rw [← pow_mul]
    _ = (87226 : ZMod 237169) ^ 2 := by rw [ww_487_pow32]
    _ = 230725 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_487_pow128 : (10 : ZMod 237169) ^ 128 = 20561 := by
  calc (10 : ZMod 237169) ^ 128 = ((10 : ZMod 237169) ^ 64) ^ 2 := by rw [← pow_mul]
    _ = (230725 : ZMod 237169) ^ 2 := by rw [ww_487_pow64]
    _ = 20561 := ww_zmod_sq_of_mod (by norm_num)

theorem ww_487_pow256 : (10 : ZMod 237169) ^ 256 = 119563 := by
  calc (10 : ZMod 237169) ^ 256 = ((10 : ZMod 237169) ^ 128) ^ 2 := by rw [← pow_mul]
    _ = (20561 : ZMod 237169) ^ 2 := by rw [ww_487_pow128]
    _ = 119563 := ww_zmod_sq_of_mod (by norm_num)

/-- 🎯 ПАРА ВИФЕРИХА (база 10): 10^486 ≡ 1 (mod 487²).
486 = 256+128+64+32+4+2;
119563·20561·230725·87226·10000·100 ≡ 1 (mod 237169). -/
theorem ww_487 : (10 : ZMod 237169) ^ 486 = 1 := by
  calc (10 : ZMod 237169) ^ 486
      = (10 : ZMod 237169) ^ 256 * (10 : ZMod 237169) ^ 128 *
          (10 : ZMod 237169) ^ 64 * (10 : ZMod 237169) ^ 32 *
          (10 : ZMod 237169) ^ 4 * (10 : ZMod 237169) ^ 2 := by
          rw [show (486 : ℕ) = 256 + 128 + 64 + 32 + 4 + 2 by norm_num,
              pow_add, pow_add, pow_add, pow_add, pow_add]
    _ = (119563 : ZMod 237169) * (20561 : ZMod 237169) *
          (230725 : ZMod 237169) * (87226 : ZMod 237169) *
          (10000 : ZMod 237169) * (100 : ZMod 237169) := by
          rw [ww_487_pow256, ww_487_pow128, ww_487_pow64, ww_487_pow32,
              ww_487_pow4, ww_487_pow2]
    _ = ((119563 * (20561 * (230725 * (87226 * (10000 * 100)))) : ℕ) : ZMod 237169) := by
          push_cast
          ring
    _ = 1 := ww_zmod_nat_of_mod (by norm_num)

/-- Числовая форма витрины 487: `10^486 % 237169 = 1`. -/
theorem ww_487_nat : 10 ^ 486 % 237169 = 1 := by
  have h : ((10 ^ 486 : ℕ) : ZMod 237169) = 1 := by
    rw [Nat.cast_pow]
    exact ww_487
  have hm : 10 ^ 486 % 237169 = 1 % 237169 :=
    (ZMod.natCast_eq_natCast_iff (10 ^ 486) 1 237169).mp h
  rwa [Nat.mod_eq_of_lt (by norm_num : 1 < 237169)] at hm

/-- Витрина 487 в исходной формулировке «mod 487²». -/
theorem ww_487_sq : (10 : ZMod (487 ^ 2)) ^ 486 = 1 := by
  rw [ww_sq_487]
  exact ww_487

-- ============================================================
-- §5. p = 3, b = 10: тривиальная витрина 10² ≡ 1 (mod 3²)
-- ============================================================

/-- 🎯 10² = 100 ≡ 1 (mod 9) — простейшая (тривиальная) витрина Вифериха. -/
theorem ww_3 : (10 : ZMod 9) ^ 2 = 1 :=
  ww_zmod_sq_of_mod (by norm_num)

/-- Числовая форма: `10^2 % 9 = 1`. -/
theorem ww_3_nat : 10 ^ 2 % 9 = 1 := by norm_num

/-- Витрина p = 3 в формулировке «mod 3²». -/
theorem ww_3_sq : (10 : ZMod (3 ^ 2)) ^ 2 = 1 := by
  rw [ww_sq_3]
  exact ww_3

end WeiferichWitnesses
