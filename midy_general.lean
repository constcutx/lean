import Mathlib

-- ============================================================
-- midy_general.lean — ОБОБЩЁННАЯ ТЕОРЕМА МИДИ для n/p (08.09, пул C5, M1).
-- Для ЛЮБОГО числителя n (0 < n < p), p простое, базы b (0 < b)
-- и периода T = ord_p(b) = 2m: половинки периода десятичной записи n/p
-- дают A + B = b^m − 1, где A — число из первой половины цифр периода
-- (d_0..d_{m−1}), B — из второй (d_m..d_{2m−1}).
--
-- МАТЕМАТИКА. Остатки длинного деления r_i = n·b^i mod p (r_0 = n),
-- цифры d_i = ⌊b·r_i/p⌋; при ord_p(b) = 2m выполнено b^m ≡ −1 (mod p),
-- откуда r_{m+i} = p − r_i и, значит, поразрядный КОМПЛЕМЕНТ
-- d_{m+i} = (b−1) − d_i. Тогда
--   B = Σ_{i<m} d_{m+i}·b^{m−1−i} = Σ_{i<m} ((b−1) − d_i)·b^{m−1−i}
--     = (b−1)·(1 + b + … + b^{m−1}) − A = (b^m − 1) − A,
-- т.е. A + B = b^m − 1.
--
-- ФОРМАЛИЗАЦИЯ. Файл самодостаточен (import Mathlib), namespace MidyGeneral,
-- префикс mg_. Выведены (БЕЗ sorry):
--   * фундамент длинного деления: mg_rest_succ, mg_rest_mod_lt,
--     mg_digit_decomp, mg_digit_lt, mg_digit_le;
--   * поразрядный комплемент: mg_compl_digit_aux (алгебра шага),
--     mg_digit_complement (один индекс), mg_complement (∀ i < m);
--   * числовая теорема: mg_geom_desc (геометрическая сумма), mg_sum_halves
--     (половинки для произвольных комплементарных цифр), mg_main (A+B=b^m−1
--     для цифр n/p, когда выполнено r_{m+i} = p − r_i — следствие b^m ≡ −1).
-- Число-теоретическая посылка mg_rest_half (b^m ≡ −1 (mod p) ⟹ r_{m+i}=p−r_i)
-- также формализована (mg_rest_half) на чисто ℕ-уровне;
--   * orderOf-вариант (секция 7): mg_main_of_order — A+B=b^m−1 БЕЗ ad hoc
--     hres/hpos (вместо них гипотеза порядка orderOf (b : ZMod p) = 2m;
--     дубликат MidyZmod.mz_main из midy_zmod.lean — «см. mz_main»).
--     mg_main (с hres/hpos) УСТАРЕВАЕТ, но сохранён: его вызывает mz_main.
-- ============================================================

set_option linter.style.haveILetI false

namespace MidyGeneral

-- ============================================================
-- 1. ОСТАТКИ И ЦИФРЫ длинного деления n/p в базе b
--    r_0 = n, r_{i+1} = (b·r_i) mod p;  d_i = ⌊b·r_i/p⌋.
-- ============================================================

/-- Остаток r_i ≡ n·b^i (mod p) (r_0 = n при n < p). -/
def mg_r (p b n : ℕ) (i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифра d_i = ⌊b·r_i/p⌋ — цифра периода n/p на позиции i. -/
def mg_d (p b n : ℕ) (i : ℕ) : ℕ := (b * mg_r p b n i) / p

/-- Шаг длинного деления: r_{i+1} = (b·r_i) mod p. -/
theorem mg_rest_succ (p b n i : ℕ) :
    mg_r p b n (i + 1) = (b * mg_r p b n i) % p := by
  unfold mg_r
  have harg : n * b ^ (i + 1) = (n * b ^ i) * b := by
    rw [pow_succ]
    ring
  rw [harg]
  calc
    ((n * b ^ i) * b) % p = (((n * b ^ i) % p) * b) % p := by
      rw [← Nat.mod_mul_mod (n * b ^ i) b p]
    _ = (b * ((n * b ^ i) % p)) % p := by
      congr 1
      rw [Nat.mul_comm]

/-- Остаток лежит в [0, p): r_i < p при 0 < p. -/
theorem mg_rest_mod_lt (p b n i : ℕ) (hp : 0 < p) : mg_r p b n i < p := by
  unfold mg_r
  exact Nat.mod_lt (n * b ^ i) hp

/-- Разложение длинного деления: b·r_i = d_i·p + r_{i+1}. -/
theorem mg_digit_decomp (p b n i : ℕ) :
    mg_d p b n i * p + mg_r p b n (i + 1) = b * mg_r p b n i := by
  have hd := Nat.div_add_mod (b * mg_r p b n i) p
  rw [← mg_rest_succ p b n i] at hd
  simpa [mg_d, Nat.mul_comm] using hd

/-- Цифра меньше базы: d_i < b (0 < b, 0 < p). -/
theorem mg_digit_lt (p b n i : ℕ) (hb : 0 < b) (hp : 0 < p) :
    mg_d p b n i < b := by
  unfold mg_d
  have hrm : mg_r p b n i < p := mg_rest_mod_lt p b n i hp
  have hb1 : b * mg_r p b n i < b * p := (Nat.mul_lt_mul_left hb).mpr hrm
  have hb2 : b * mg_r p b n i < p * b := by simpa [Nat.mul_comm] using hb1
  exact Nat.div_lt_of_lt_mul hb2

/-- Цифра ограничена сверху: d_i ≤ b−1 (0 < b, 0 < p). -/
theorem mg_digit_le (p b n i : ℕ) (hb : 0 < b) (hp : 0 < p) :
    mg_d p b n i ≤ b - 1 := by
  have hd : mg_d p b n i < b := mg_digit_lt p b n i hb hp
  omega

-- ============================================================
-- 2. ГЕОМЕТРИЧЕСКАЯ СУММА (в ℤ):
--    (b−1)·Σ_{i<m} b^{m−1−i} = b^m − 1   (убывающие степени)
-- ============================================================

theorem mg_geom_desc (b m : ℕ) :
    (((b : ℤ) - 1) *
        (∑ i ∈ Finset.range m, (b : ℤ) ^ (m - 1 - i))) = (b : ℤ) ^ m - 1 := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      -- нормализуем показатель в сумме: (m+1)−1−i  →  m−i
      have hshift : (∑ i ∈ Finset.range (m + 1), (b : ℤ) ^ ((m + 1) - 1 - i))
          = ∑ i ∈ Finset.range (m + 1), (b : ℤ) ^ (m - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show (m + 1) - 1 - i = m - i by omega]
      rw [hshift]
      rw [Finset.sum_range_succ]
      -- вынос общего множителя b из суммы по i < m
      have hS : (∑ i ∈ Finset.range m, (b : ℤ) ^ (m - i))
          = (b : ℤ) * (∑ i ∈ Finset.range m, (b : ℤ) ^ (m - 1 - i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        have hexp : m - i = (m - 1 - i) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      calc
        ((b : ℤ) - 1) * ((∑ i ∈ Finset.range m, (b : ℤ) ^ (m - i)) + (b : ℤ) ^ (m - m))
            = ((b : ℤ) - 1) * ((∑ i ∈ Finset.range m, (b : ℤ) ^ (m - i)) + 1) := by
              have hmm : (b : ℤ) ^ (m - m) = 1 := by simp
              rw [hmm]
        _ = ((b : ℤ) - 1) * ((b : ℤ) * (∑ i ∈ Finset.range m, (b : ℤ) ^ (m - 1 - i)) + 1) := by
              rw [hS]
        _ = (b : ℤ) * (((b : ℤ) - 1) * (∑ i ∈ Finset.range m, (b : ℤ) ^ (m - 1 - i))) + ((b : ℤ) - 1) := by
              ring
        _ = (b : ℤ) * ((b : ℤ) ^ m - 1) + ((b : ℤ) - 1) := by rw [ih]
        _ = (b : ℤ) ^ (m + 1) - 1 := by
              rw [pow_succ]
              ring

-- ============================================================
-- 3. ЧИСЛОВАЯ ТЕОРЕМА (поразрядный комплемент ⟹ A + B = b^m − 1)
--    для произвольного набора цифр d.
-- ============================================================

/-- Если вторая половина периода — поразрядный комплемент первой
(d_{m+i} = (b−1) − d_i, 0 ≤ i < m), то суммы половинок дают A+B = b^m−1:
Σ_{i<m} d_{m+i}·b^{m−1−i} + Σ_{i<m} d_i·b^{m−1−i} = b^m − 1  (в ℤ). -/
theorem mg_sum_halves (b m : ℕ) (d : ℕ → ℕ) (hb1 : 1 ≤ b)
    (hd : ∀ i, i < m → d i ≤ b - 1)
    (hcomp : ∀ i, i < m → d (m + i) = b - 1 - d i) :
    (∑ i ∈ Finset.range m, (d (m + i) : ℤ) * (b : ℤ) ^ (m - 1 - i))
      + (∑ i ∈ Finset.range m, (d i : ℤ) * (b : ℤ) ^ (m - 1 - i))
      = (b : ℤ) ^ m - 1 := by
  rw [← Finset.sum_add_distrib]
  have hpair : ∀ i, i < m →
      (d (m + i) : ℤ) * (b : ℤ) ^ (m - 1 - i) + (d i : ℤ) * (b : ℤ) ^ (m - 1 - i)
        = ((b : ℤ) - 1) * (b : ℤ) ^ (m - 1 - i) := by
    intro i him
    have hsumC : (d (m + i) : ℤ) + (d i : ℤ) = (b : ℤ) - 1 := by
      rw [hcomp i him]
      have hcast : (((b - 1 - d i : ℕ) : ℤ)) = ((b : ℤ) - 1) - (d i : ℤ) := by
        rw [Nat.cast_sub (hd i him)]
        rw [Nat.cast_sub hb1]
        ring
      rw [hcast]
      ring
    calc
      (d (m + i) : ℤ) * (b : ℤ) ^ (m - 1 - i) + (d i : ℤ) * (b : ℤ) ^ (m - 1 - i)
          = ((d (m + i) : ℤ) + (d i : ℤ)) * (b : ℤ) ^ (m - 1 - i) := by
            rw [add_mul]
      _ = ((b : ℤ) - 1) * (b : ℤ) ^ (m - 1 - i) := by rw [hsumC]
  rw [Finset.sum_congr rfl (fun i hi => hpair i (Finset.mem_range.mp hi))]
  rw [← Finset.mul_sum]
  exact mg_geom_desc b m

-- ============================================================
-- 4. ПОРАЗРЯДНЫЙ КОМПЛЕМЕНТ: если остатки комплементарны
--    (r_{m+i} = p − r_i — следствие b^m ≡ −1 mod p), то комплементарны
--    и цифры: d_{m+i} = (b−1) − d_i.
-- ============================================================

/-- Алгебра шага: если r′ = p − r (0 < r < p) — комплементарный остаток
и следующий остаток (b·r) mod p ненулевой, то цифра при r′ —
комплемент цифры при r: ⌊b·r′/p⌋ = (b−1) − ⌊b·r/p⌋. -/
theorem mg_compl_digit_aux (b p r : ℕ) (hb : 0 < b) (hr0 : 0 < r) (hrp : r < p)
    (hu0 : 0 < (b * r) % p) :
    (b * (p - r)) / p = b - 1 - (b * r) / p := by
  set q : ℕ := (b * r) / p
  set u : ℕ := (b * r) % p
  have hp : 0 < p := by omega
  have hq : q < b := by
    dsimp [q]
    have hb1 : b * r < b * p := (Nat.mul_lt_mul_left hb).mpr hrp
    have hb2 : b * r < p * b := by simpa [Nat.mul_comm] using hb1
    exact Nat.div_lt_of_lt_mul hb2
  have hq1 : q ≤ b - 1 := by omega
  have hu : u < p := by dsimp [u]; exact Nat.mod_lt (b * r) hp
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have hbr : q * p + u = b * r := by
    dsimp [q, u]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (b * r) p)
  -- b·(p−r) = (b−1−q)·p + (p−u): доказываем кастом в ℤ
  have hsplitN : b * (p - r) = (b - 1 - q) * p + (p - u) := by
    have hbrZ : (b : ℤ) * (r : ℤ) = (q : ℤ) * (p : ℤ) + (u : ℤ) := by
      exact_mod_cast hbr.symm
    have hcast1 : (((b - 1 - q : ℕ) : ℤ)) = (b : ℤ) - 1 - (q : ℤ) := by
      rw [Nat.cast_sub hq1]
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      ring
    have hcast2 : (((p - u : ℕ) : ℤ)) = (p : ℤ) - (u : ℤ) := by
      exact Nat.cast_sub (le_of_lt hu)
    have hz : ((b * (p - r) : ℕ) : ℤ) = ((((b - 1 - q) * p + (p - u)) : ℕ) : ℤ) := by
      calc
        ((b * (p - r) : ℕ) : ℤ) = (b : ℤ) * (((p - r : ℕ) : ℤ)) := by
          rw [Nat.cast_mul]
        _ = (b : ℤ) * ((p : ℤ) - (r : ℤ)) := by rw [Nat.cast_sub (le_of_lt hrp)]
        _ = (b : ℤ) * (p : ℤ) - (b : ℤ) * (r : ℤ) := by ring
        _ = (b : ℤ) * (p : ℤ) - ((q : ℤ) * (p : ℤ) + (u : ℤ)) := by rw [hbrZ]
        _ = ((b : ℤ) - 1 - (q : ℤ)) * (p : ℤ) + ((p : ℤ) - (u : ℤ)) := by ring
        _ = (((b - 1 - q : ℕ) : ℤ)) * (p : ℤ) + (((p - u : ℕ) : ℤ)) := by
            rw [hcast1, hcast2]
        _ = ((((b - 1 - q) * p + (p - u)) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul]
    exact_mod_cast hz
  have hs2 : p - u < p := by omega
  have hdiv : (b * (p - r)) / p = b - 1 - q := by
    apply Nat.div_eq_of_lt_le <;> nlinarith [hsplitN, hs2]
  simpa [q] using hdiv

/-- Поразрядный комплемент (один индекс): при r_{m+i} = p − r_i
(и 0 < r_i, 0 < r_{i+1}) цифра d_{m+i} = (b−1) − d_i. -/
theorem mg_digit_complement (p b n m i : ℕ) (_hm : i < m) (hb : 0 < b)
    (hp : 0 < p)
    (hres : mg_r p b n (m + i) = p - mg_r p b n i)
    (hr0 : 0 < mg_r p b n i)
    (hsucc : 0 < mg_r p b n (i + 1)) :
    mg_d p b n (m + i) = b - 1 - mg_d p b n i := by
  unfold mg_d
  rw [hres]
  apply mg_compl_digit_aux b p (mg_r p b n i) hb hr0 (mg_rest_mod_lt p b n i hp)
  rw [← mg_rest_succ p b n i]
  exact hsucc

/-- Поразрядный комплемент для ВСЕХ i < m: если r_{m+i} = p − r_i
и все остатки r_0..r_m положительны, то ∀ i < m: d_{m+i} = (b−1) − d_i. -/
theorem mg_complement (p b n m : ℕ) (hb : 0 < b) (hp : 0 < p)
    (hres : ∀ i, i < m → mg_r p b n (m + i) = p - mg_r p b n i)
    (hpos : ∀ i, i < m + 1 → 0 < mg_r p b n i) :
    ∀ i, i < m → mg_d p b n (m + i) = b - 1 - mg_d p b n i := by
  intro i hi
  apply mg_digit_complement p b n m i hi hb hp (hres i hi) (hpos i (by omega))
  apply hpos (i + 1) (by omega)

-- ============================================================
-- 5. ВЫВОД КОМПЛЕМЕНТА ОСТАТКОВ из b^m ≡ −1 (mod p):
--    r_{m+i} = p − r_i  (0 < r_i).  [чисто ℕ-уровень]
-- ============================================================

/-- x·(p−1) ≡ −x (mod p): (x·(p−1)) % p = p − x при 0 < x < p. -/
theorem mg_mul_pred_mod (x p : ℕ) (hx0 : 0 < x) (hxp : x < p) :
    (x * (p - 1)) % p = p - x := by
  have hp1 : 1 ≤ p := by omega
  have hsplit : x * (p - 1) = (x - 1) * p + (p - x) := by
    have hz : ((x * (p - 1) : ℕ) : ℤ) = ((((x - 1) * p + (p - x)) : ℕ) : ℤ) := by
      calc
        ((x * (p - 1) : ℕ) : ℤ) = (x : ℤ) * (((p - 1 : ℕ) : ℤ)) := by
          rw [Nat.cast_mul]
        _ = (x : ℤ) * ((p : ℤ) - 1) := by
            rw [Nat.cast_sub hp1]
            ring
        _ = (x : ℤ) * (p : ℤ) - (x : ℤ) := by ring
        _ = ((x : ℤ) - 1) * (p : ℤ) + ((p : ℤ) - (x : ℤ)) := by ring
        _ = (((x - 1 : ℕ) : ℤ)) * (p : ℤ) + (((p - x : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_sub (le_of_lt hxp)]
            ring
        _ = ((((x - 1) * p + (p - x)) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul]
    exact_mod_cast hz
  rw [hsplit]
  calc
    (((x - 1) * p + (p - x)) % p) = ((((x - 1) * p) % p + (p - x) % p) % p) := by
      rw [Nat.add_mod]
    _ = (p - x) % p := by
      have hzp : ((x - 1) * p) % p = 0 := by
        rw [Nat.mul_mod]
        simp
      rw [hzp]
      simp
    _ = p - x := by
      exact Nat.mod_eq_of_lt (by omega)

/-- Комплемент остатков: если b^m ≡ −1 (mod p) (т.е. b^m % p = p − 1)
и 0 < r_i < p, то r_{m+i} = p − r_i. -/
theorem mg_rest_half (p b n m i : ℕ) (_hp : 0 < p)
    (hbm : b ^ m % p = p - 1)
    (hr0 : 0 < mg_r p b n i) (hri : mg_r p b n i < p) :
    mg_r p b n (m + i) = p - mg_r p b n i := by
  unfold mg_r
  have harg : n * b ^ (m + i) = (n * b ^ i) * b ^ m := by
    rw [pow_add]
    ring
  rw [harg]
  calc
    (((n * b ^ i) * b ^ m) % p) = (((n * b ^ i) % p * (b ^ m % p)) % p) := by
      rw [Nat.mul_mod]
    _ = ((mg_r p b n i) * (p - 1)) % p := by
      rw [hbm]
      rfl
    _ = p - mg_r p b n i := by
      exact mg_mul_pred_mod (mg_r p b n i) p hr0 hri

-- ============================================================
-- 6. ГЛАВНАЯ ТЕОРЕМА: A + B = b^m − 1 (число-версия для n/p)
-- ============================================================

/-- ОБОБЩЁННЫЙ МИДИ (число-версия): период n/p в базе b имеет длину 2m;
половинки периода A = (d_0..d_{m−1})_b и B = (d_m..d_{2m−1})_b
удовлетворяют A + B = b^m − 1 (в ℤ) при условии комплементарности остатков
r_{m+i} = p − r_i (i < m; это следствие b^m ≡ −1 mod p — см. mg_rest_half).

ВНИМАНИЕ (устаревает): ad hoc посылки hres/hpos сняты — берите
mg_main_of_order (секция 7: гипотеза порядка orderOf (b : ZMod p) = 2m)
или MidyZmod.mz_main (midy_zmod.lean). mg_main сохранён: его вызывает
mz_main (midy_zmod.lean). -/
theorem mg_main (p b n m : ℕ) (hb : 0 < b) (hp : 0 < p)
    (hres : ∀ i, i < m → mg_r p b n (m + i) = p - mg_r p b n i)
    (hpos : ∀ i, i < m + 1 → 0 < mg_r p b n i) :
    (∑ i ∈ Finset.range m, (mg_d p b n (m + i) : ℤ) * (b : ℤ) ^ (m - 1 - i))
      + (∑ i ∈ Finset.range m, (mg_d p b n i : ℤ) * (b : ℤ) ^ (m - 1 - i))
      = (b : ℤ) ^ m - 1 := by
  refine mg_sum_halves b m (mg_d p b n) ?hb1 ?hd ?hcomp
  · omega
  · intro i hi
    exact mg_digit_le p b n i hb hp
  · exact mg_complement p b n m hb hp hres hpos

-- ============================================================
-- 7. orderOf-ВАРИАНТ: mg_main_of_order (A+B=b^m−1 БЕЗ ad hoc hres/hpos).
--    Гипотезы порядка: orderOf (b : ZMod p) = 2m, 0 < m (p простое, Fact).
--    Цепочка: orderOf = 2m ⟹ b^m = −1 (mg_b_pow_m_eq_neg_one) ⟹
--    b^m % p = p−1 (mg_pow_neg_one_mod) ⟹ комплемент ОСТАТКОВ
--    r_{m+i} = p − r_i (mg_r_shift_comp, через mg_rest_half); hpos
--    (положительность остатков) выводится из (n : ZMod p) ≠ 0 и
--    (b : ZMod p) ≠ 0 (mg_rest_pos). Далее — как в mg_main.
--    Это ДУБЛИКАТ MidyZmod.mz_main (midy_zmod.lean): «см. mz_main».
--    Дубликат, а не алиас: midy_general самодостаточен (import Mathlib) и
--    НЕ может импортировать midy_zmod (циклическая зависимость: midy_zmod
--    импортирует midy_general). Вспомогательные леммы — копии mz_* из
--    namespace MidyZmod (midy_zmod.lean), переименованные в mg_-префикс.
-- ============================================================

/-- (x : ZMod p), p простое: x² = 1 и x ≠ 1 ⟹ x = −1. В поле нет делителей
нуля: (x−1)(x+1) = x²−1 = 0; x ≠ 1 ⟹ x−1 ≠ 0 ⟹ x = −1.
[копия MidyZmod.mz_neg_one_unique] -/
theorem mg_neg_one_unique (p : ℕ) [Fact p.Prime] {x : ZMod p}
    (hx2 : x ^ 2 = 1) (hxne : x ≠ 1) : x = -1 := by
  have hfac : (x - 1) * (x + 1) = 0 := by
    calc
      (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx2]; norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact (hxne (sub_eq_zero.mp h1)).elim
  · simpa using (eq_neg_of_add_eq_zero_left h2)

/-- b^m = −1 (в ZMod p) при orderOf (b : ZMod p) = 2m и 0 < m (p простое).
y = b^m: y² = b^{2m} = 1 (pow_orderOf_eq_one); y ≠ 1: иначе orderOf b ∣ m,
т.е. 2m ∣ m — невозможно при 0 < m; остаётся y = −1 (mg_neg_one_unique).
[копия MidyZmod.mz_b_pow_m_eq_neg_one] -/
theorem mg_b_pow_m_eq_neg_one (p b m : ℕ) [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = 2 * m) (hm : 0 < m) :
    (b : ZMod p) ^ m = -1 := by
  have hpow1 : (b : ZMod p) ^ (2 * m) = 1 := by
    simpa [hT] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  have hy2 : ((b : ZMod p) ^ m) ^ 2 = 1 := by
    calc
      ((b : ZMod p) ^ m) ^ 2 = (b : ZMod p) ^ (m * 2) := (pow_mul (b : ZMod p) m 2).symm
      _ = (b : ZMod p) ^ (2 * m) := by rw [mul_comm]
      _ = 1 := hpow1
  have hyne1 : (b : ZMod p) ^ m ≠ 1 := by
    intro h1
    have hd : 2 * m ∣ m := by
      simpa [hT] using ((orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr h1)
    have hle : 2 * m ≤ m := Nat.le_of_dvd hm hd
    omega
  exact mg_neg_one_unique p hy2 hyne1

/-- ((a % p : ℕ) : ZMod p) = (a : ZMod p) — нат-представитель класса.
[копия MidyZmod.mz_nat_mod_cast] -/
lemma mg_nat_mod_cast (p a : ℕ) : (((a % p : ℕ) : ZMod p)) = (a : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_mod a p)

/-- (−1 : ZMod p) = ((p−1) : ZMod p) при 0 < p. [копия MidyZmod.mz_neg_one_cast] -/
lemma mg_neg_one_cast (p : ℕ) (hp : 0 < p) : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
  have hsub : (p - 1 : ℕ) + 1 = p := by omega
  have hc := congrArg (fun k : ℕ => (k : ZMod p)) hsub
  rw [Nat.cast_add, Nat.cast_one] at hc
  have h2 : (((p - 1 : ℕ) : ZMod p) + 1) = 0 := by
    rw [hc]
    exact ZMod.natCast_self p
  exact (eq_neg_of_add_eq_zero_left h2).symm

/-- Степень переезжает через каст: ((b^m : ℕ) : ZMod p) = (b : ZMod p)^m.
[копия MidyZmod.mz_nat_pow_cast] -/
lemma mg_nat_pow_cast (p b m : ℕ) : ((b ^ m : ℕ) : ZMod p) = (b : ZMod p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        ((b ^ Nat.succ m : ℕ) : ZMod p) = ((b ^ m * b : ℕ) : ZMod p) := by rw [pow_succ]
        _ = ((b ^ m : ℕ) : ZMod p) * (b : ZMod p) := by rw [Nat.cast_mul]
        _ = (b : ZMod p) ^ m * (b : ZMod p) := by rw [ih]
        _ = (b : ZMod p) ^ Nat.succ m := by
          exact (pow_succ (a := (b : ZMod p)) (n := m)).symm

/-- (b : ZMod p)^m = −1 ⟹ b^m % p = p − 1 (равенство классов ⟹ равенство
канонических представителей). [копия MidyZmod.mz_pow_neg_one_mod] -/
lemma mg_pow_neg_one_mod (p b m : ℕ) [Fact p.Prime]
    (hbm : (b : ZMod p) ^ m = -1) : b ^ m % p = p - 1 := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hz1 : (((b ^ m % p : ℕ) : ZMod p) = (b : ZMod p) ^ m) :=
    (mg_nat_mod_cast p (b ^ m)).trans (mg_nat_pow_cast p b m)
  have hz2 : (((b ^ m % p : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p)) := by
    calc
      (((b ^ m % p : ℕ) : ZMod p)) = (b : ZMod p) ^ m := hz1
      _ = -1 := hbm
      _ = ((p - 1 : ℕ) : ZMod p) := mg_neg_one_cast p hp
  -- равенство классов ⟹ сравнение по модулю p ⟹ равенство представителей < p
  have hcong : (b ^ m % p) % p = (p - 1) % p := by
    simpa [Nat.ModEq] using
      ((ZMod.natCast_eq_natCast_iff (a := b ^ m % p) (b := p - 1) (c := p)).mp hz2)
  have hmod1 : (b ^ m % p) % p = b ^ m % p := Nat.mod_mod (b ^ m) p
  rw [hmod1] at hcong
  have hmod2 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  rwa [hmod2] at hcong

/-- 0 < n < p ⟹ (n : ZMod p) ≠ 0. [копия MidyZmod.mz_n_cast_ne_zero] -/
lemma mg_n_cast_ne_zero (p n : ℕ) (_hp : 0 < p) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  have hv := congrArg (ZMod.val (n := p)) hz
  have hval : ((n : ZMod p).val) = n := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hnp
  rw [hval] at hv
  simp at hv
  omega

/-- b^m = −1 (0 < m) в поле ⟹ b ≠ 0 (иначе 0 = b^m = −1, а −1 ≠ 0).
[копия MidyZmod.mz_b_ne_zero_of_pow_neg_one] -/
theorem mg_b_ne_zero_of_pow_neg_one (p : ℕ) [Fact p.Prime] {b : ZMod p} (m : ℕ)
    (hm : 0 < m) (hbm : b ^ m = -1) : b ≠ 0 := by
  intro hb0
  have hz : (-1 : ZMod p) = 0 := by
    calc
      (-1 : ZMod p) = b ^ m := hbm.symm
      _ = 0 := by
        rw [hb0]
        exact zero_pow (ne_of_gt hm)
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact (neg_ne_zero.mpr one_ne_zero) hz

/-- Положительность остатка r_i = (n·b^i) % p: 0 < r_i при (n : ZMod p) ≠ 0
и (b : ZMod p) ≠ 0 (p простое; p ∤ n·b^i). [копия MidyZmod.mz_rest_pos] -/
theorem mg_rest_pos (p b n i : ℕ) [Fact p.Prime]
    (hnz : (n : ZMod p) ≠ 0) (hbz : (b : ZMod p) ≠ 0) :
    0 < mg_r p b n i := by
  unfold mg_r
  by_contra h
  have hz0 : (n * b ^ i) % p = 0 := Nat.eq_zero_of_not_pos h
  have hrepr : (((n * b ^ i) % p : ℕ) : ZMod p) = ((n * b ^ i : ℕ) : ZMod p) :=
    mg_nat_mod_cast p (n * b ^ i)
  have hgoal0 : ((n * b ^ i : ℕ) : ZMod p) = 0 := by
    rw [← hrepr, hz0]
    simp
  have hfac : (n : ZMod p) * (b : ZMod p) ^ i = 0 := by
    have h1 : ((n * b ^ i : ℕ) : ZMod p) = (n : ZMod p) * ((b ^ i : ℕ) : ZMod p) := by
      rw [Nat.cast_mul]
    calc
      (n : ZMod p) * (b : ZMod p) ^ i = (n : ZMod p) * ((b ^ i : ℕ) : ZMod p) := by
        rw [← mg_nat_pow_cast p b i]
      _ = ((n * b ^ i : ℕ) : ZMod p) := h1.symm
      _ = 0 := hgoal0
  exact (mul_ne_zero hnz (pow_ne_zero i hbz)) hfac

/-- Комплемент ОСТАТКОВ из b^m = −1 (в ZMod p): r_{m+i} = p − r_i
(0 < r_i < p). [копия MidyZmod.mz_r_shift_comp: переносит (b^m ≡ −1 mod p)
в mg_rest_half] -/
theorem mg_r_shift_comp (p b n m i : ℕ) [Fact p.Prime]
    (hbm : (b : ZMod p) ^ m = -1)
    (hr0 : 0 < mg_r p b n i) :
    mg_r p b n (m + i) = p - mg_r p b n i := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  exact mg_rest_half p b n m i hp (mg_pow_neg_one_mod p b m hbm) hr0
    (mg_rest_mod_lt p b n i hp)

/-- ОБОБЩЁННЫЙ МИДИ ЧЕРЕЗ ПОРЯДОК БАЗЫ: A + B = b^m − 1, БЕЗ hres/hpos.
p простое (Fact), 0 < b, 0 < m, 0 < n < p и orderOf (b : ZMod p) = 2m
(период n/p в базе b в точности 2m). Тогда b^m = −1 (mg_b_pow_m_eq_neg_one)
⟹ комплемент остатков (mg_r_shift_comp) и цифр ⟹ mg_main.
См. MidyZmod.mz_main (midy_zmod.lean) — тот же результат; здесь дубликат
для самодостаточности midy_general (import Mathlib, без цикла на midy_zmod). -/
theorem mg_main_of_order (p b n m : ℕ) [Fact p.Prime] (hb : 0 < b) (hm : 0 < m)
    (hT : orderOf (b : ZMod p) = 2 * m) (hn0 : 0 < n) (hnp : n < p) :
    (∑ i ∈ Finset.range m, (mg_d p b n (m + i) : ℤ) * (b : ℤ) ^ (m - 1 - i))
      + (∑ i ∈ Finset.range m, (mg_d p b n i : ℤ) * (b : ℤ) ^ (m - 1 - i))
      = (b : ℤ) ^ m - 1 := by
  have hp : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hbm : (b : ZMod p) ^ m = -1 := mg_b_pow_m_eq_neg_one p b m hT hm
  have hbz : (b : ZMod p) ≠ 0 := mg_b_ne_zero_of_pow_neg_one p m hm hbm
  have hnz : (n : ZMod p) ≠ 0 := mg_n_cast_ne_zero p n hp hn0 hnp
  refine mg_main p b n m hb hp ?hres ?hpos
  · intro i hi
    exact mg_r_shift_comp p b n m i hbm (mg_rest_pos p b n i hnz hbz)
  · intro i hi
    exact mg_rest_pos p b n i hnz hbz

end MidyGeneral
