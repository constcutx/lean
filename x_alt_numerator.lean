import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Prime

-- ============================================================
-- x_alt_numerator.lean — DFT-3b: СДВИГ-АРГУМЕНТ ДЛЯ ЧИСЛИТЕЛЯ (задача B5 пула)
--
-- ТЕОРЕМА (xn_main): для полного периода T = p−1 числа 1/p при основании b
-- (b — первообразный корень по модулю p: orderOf (b : ZMod p) = p−1) и
-- p ≡ 3 (mod 4), для ЛЮБОГО числителя n (1 ≤ n < p):
--     X_{T/2}(n/P) = (n/p) · X_{T/2}(1/P),
-- где (n/p) — символ Лежандра, X(n/P) = Σ_{i<T} d_i(n/P)·(−1)^i, d_i — цифры
-- периода дроби n/p (остатки r_i(n) = (n·b^i) % p, d_i(n) = (b·r_i(n))/p).
-- (Проверено численно 37/37 для p < 1200.)
--
-- МАТЕМАТИКА (доказательство через сдвиг): full-reptend (hord) ⟹ степени b
-- пробегают все ненулевые классы (xn_pow_repr): для n < p, n ≥ 1 существует s
-- с b^s ≡ n (mod p). Тогда период n/p — ЦИКЛИЧЕСКИЙ СДВИГ периода 1/p на s
-- позиций (лемма A: xn_d_shift: d_i(n) = d_{(i+s) mod T}(1) — умножение
-- числителя на b^s сдвигает период; здесь только в модулярной форме).
-- Знакопеременная сумма при циклическом сдвиге на s умножается на (−1)^s
-- (xn_sum_cyclic: стандартная переиндексация; T = p−1 чётно при p ≡ 3 mod 4,
-- поэтому (−1)^T = 1). И (−1)^s = χ(b^s) = (n/p) (13z: xn_z13_int,
-- χ(b) = −1 для примитивного b при p ≡ 3 (mod 4)).
-- ИТОГ: X(n/P) = (n/p)·X(1/P).
--
-- САМОДОСТАТОЧНОСТЬ: import ТОЛЬКО Mathlib; namespace XAltNumerator; префикс xn_.
-- Копии лемм из x_13z_int.lean (X13zInt, a2_*, rc=0), conv_s3_real.lean
-- (ConvS3Real, r3_*, rc=0), orbit_shift.lean (OrbitShift, os_*, rc=0) —
-- помечены комментариями-источниками. БЕЗ sorry.
-- ============================================================

noncomputable section

open scoped BigOperators

namespace XAltNumerator

-- локальные инстансы (Fact/NeZero) внутри доказательств — намеренно;
-- линтер стиля here отключается (стиль x_13z_int.lean).
set_option linter.style.haveILetI false

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ (адаптация r3_r/r3_d из conv_s3_real.lean на числитель n,
--      ср. также OrbitShift.os_r/os_d в orbit_shift.lean)
-- ============================================================

/-- Знак: sgn i = (−1)^i (в ℤ). [копия ConvS3Real.s3_sgn / X13zInt.a2_sgn] -/
def xn_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

/-- Остатки длинного деления дроби n/p в базе b: r_i(n) = (n·b^i) % p
(r_0 = n%p = n при n < p). [адаптация r3_r из conv_s3_real.lean] -/
def xn_r (p b n i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифры n/p: d_i(n) = (b·r_i(n))/p = ⌊b·r_i/p⌋ (в ℕ). -/
def xn_d (p b n i : ℕ) : ℕ := (b * xn_r p b n i) / p

/-- X(n/P) = Σ_{i<p−1} sgn(i)·d_i(n) — знакопеременная сумма цифр периода n/p. -/
def xn_X (p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (p - 1), xn_sgn i * (xn_d p b n i : ℤ)

/-- X(1/P) — знакопеременная сумма цифр периода 1/p. -/
def xn_X1 (p b : ℕ) : ℤ := xn_X p b 1

-- ============================================================
-- §2. ЛЕММА 13z (Int-форма) — [копия x_13z_int.lean, X13zInt, rc=0;
--      имена a2_* переименованы в xn_*]
-- Знак: для примитивного корня b (orderOf b = p−1) и p ≡ 3 (mod 4):
-- sgn i = (r/p), если (r : ZMod p) = b^i.
-- ============================================================

/-- xn_sgn (i + 1) = −xn_sgn i. -/
theorem xn_sgn_succ (i : ℕ) : xn_sgn (i + 1) = -xn_sgn i := by
  unfold xn_sgn
  rw [pow_succ]
  ring

/-- xn_sgn i ∈ {1, −1}. -/
theorem xn_sgn_eq_one_or_neg_one (i : ℕ) : xn_sgn i = 1 ∨ xn_sgn i = -1 := by
  induction i with
  | zero => left; simp [xn_sgn]
  | succ i ih =>
      rcases ih with hi | hi
      · right
        rw [xn_sgn_succ, hi]
      · left
        rw [xn_sgn_succ, hi]
        norm_num

/-- (sgn i : ZMod p) = (−1 : ZMod p)^i. -/
theorem xn_sgn_zmod (p : ℕ) (i : ℕ) : (xn_sgn i : ZMod p) = (-1 : ZMod p) ^ i := by
  unfold xn_sgn
  rw [Int.cast_pow]
  congr 1
  norm_num

/-- p % 4 = 3 → 2 < p. -/
theorem xn_two_lt_of_mod_four (p : ℕ) (hp4 : p % 4 = 3) : 2 < p := by
  have hpmod : p = 4 * (p / 4) + 3 := by
    calc
      p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
      _ = 4 * (p / 4) + 3 := by rw [hp4]
  have hge : 3 ≤ p := by
    rw [hpmod]
    exact Nat.le_add_left 3 (4 * (p / 4))
  omega

/-- Если x, y ∈ {1, −1} (в ℤ) равны в ZMod p и 2 < p, то x = y в ℤ. -/
theorem xn_eq_of_zmod_eq (p : ℕ) {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hpgt : 2 < p) (hxy : (x : ZMod p) = (y : ZMod p)) : x = y := by
  haveI : Fact (2 < p) := ⟨hpgt⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exfalso
    exact ZMod.neg_one_ne_one (by simpa using hxy.symm)
  · exfalso
    exact ZMod.neg_one_ne_one (by simpa using hxy)
  · rfl

/-- (1 ≠ 0) в ZMod p для простого p. -/
theorem xn_one_ne_zero_zmod (p : ℕ) [Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact one_ne_zero

/-- b^{p−1} = 1 для элемента b порядка p−1. -/
theorem xn_pow_order_eq_one (p : ℕ) {b : ZMod p} (hb : orderOf b = p - 1) :
    b ^ (p - 1) = 1 := by
  simpa [hb] using (pow_orderOf_eq_one (x := b))

/-- b^i ≠ 0: b^{p−1} = 1 (p ≥ 2) и 0^n = 0 при n ≥ 1, поэтому b^i ≠ 0. -/
theorem xn_b_pow_ne_zero (p : ℕ) [Fact p.Prime] {b : ZMod p} (hb : orderOf b = p - 1)
    (i : ℕ) : b ^ i ≠ 0 := by
  have hpow1 : b ^ (p - 1) = 1 := xn_pow_order_eq_one p hb
  have hp1 : 0 < p - 1 := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  intro h0
  have h1 : (b ^ i) ^ (p - 1) = 0 := by
    rw [h0]
    exact zero_pow (ne_of_gt hp1)
  have h2 : (b ^ i) ^ (p - 1) = 1 := by
    calc
      (b ^ i) ^ (p - 1) = b ^ (i * (p - 1)) := by rw [pow_mul]
      _ = b ^ ((p - 1) * i) := congrArg (fun e : ℕ => b ^ e) (mul_comm i (p - 1))
      _ = (b ^ (p - 1)) ^ i := by rw [← pow_mul]
      _ = 1 ^ i := by rw [hpow1]
      _ = 1 := by simp
  have hone : (1 : ZMod p) ≠ 0 := xn_one_ne_zero_zmod p
  exact hone ((h1.symm.trans h2).symm)

/-- p % 4 = 3 → p = 2·(p/2) + 1 (p нечётно). -/
theorem xn_odd_pow_half (p : ℕ) (hp4 : p % 4 = 3) : p = 2 * (p / 2) + 1 := by
  have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
  rw [Nat.odd_of_mod_four_eq_three hp4] at hdm
  exact hdm.symm

/-- Для примитивного корня b (порядок p−1) и p ≡ 3 (mod 4):
b^{p/2} = b^{(p−1)/2} = −1 (единственный элемент порядка 2 — это −1). -/
theorem xn_pow_half_eq_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) : b ^ (p / 2) = -1 := by
  have hpdef : p = 2 * (p / 2) + 1 := xn_odd_pow_half p hp4
  have htwo : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm : p - 1 = 2 * (p / 2) := by omega
  have hpm' : (p / 2) * 2 = p - 1 := by
    have h := hpm
    rw [mul_comm 2 (p / 2)] at h
    exact h.symm
  have hmpos : 0 < p / 2 := by
    by_contra h
    have hp0 : p / 2 = 0 := Nat.eq_zero_of_not_pos h
    omega
  have hpow1 : b ^ (p - 1) = 1 := by
    simpa [hb] using (pow_orderOf_eq_one (x := b))
  -- y := b^{p/2}: y² = 1, y ≠ 1 ⟹ y = −1
  have hy2 : (b ^ (p / 2)) ^ 2 = 1 := by
    calc
      (b ^ (p / 2)) ^ 2 = b ^ ((p / 2) * 2) := (pow_mul b (p / 2) 2).symm
      _ = b ^ (p - 1) := congrArg (fun e : ℕ => b ^ e) hpm'
      _ = 1 := hpow1
  have hyne1 : b ^ (p / 2) ≠ 1 := by
    intro h1
    have hd : (p - 1) ∣ p / 2 := by
      rw [← hb]
      exact (orderOf_dvd_iff_pow_eq_one (x := b)).mpr h1
    have hle : p - 1 ≤ p / 2 := Nat.le_of_dvd hmpos hd
    omega
  have hfac : (b ^ (p / 2) - 1) * (b ^ (p / 2) + 1) = 0 := by
    calc
      (b ^ (p / 2) - 1) * (b ^ (p / 2) + 1) = (b ^ (p / 2)) ^ 2 - 1 := by ring
      _ = 0 := by rw [hy2]; norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact (hyne1 (sub_eq_zero.mp h1)).elim
  · simpa using (eq_neg_of_add_eq_zero_left h2)

/-- 13z (ZMod-форма, квадратичный характер): для примитивного корня b
(порядок p−1) и p ≡ 3 (mod 4): (−1)^i = χ(b^i) в ZMod p. -/
theorem xn_z13_quadraticChar (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) :
    ((-1 : ZMod p) ^ i) = (quadraticChar (ZMod p) (b ^ i) : ZMod p) := by
  have hy := xn_pow_half_eq_neg_one p hp4 hb
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three hp4
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    rintro rfl
    norm_num at hpodd
  calc
    (-1 : ZMod p) ^ i = (b ^ (p / 2)) ^ i := by rw [← hy]
    _ = b ^ ((p / 2) * i) := by rw [pow_mul b (p / 2) i]
    _ = b ^ (i * (p / 2)) := by exact congrArg (fun e : ℕ => b ^ e) (mul_comm (p / 2) i)
    _ = (b ^ i) ^ (p / 2) := by rw [← pow_mul b i (p / 2)]
    _ = (quadraticChar (ZMod p) (b ^ i) : ZMod p) := by
      simpa [ZMod.card] using (quadraticChar_eq_pow_of_char_ne_two' hF (b ^ i)).symm

/-- 13z (ZMod-форма с символом Лежандра): (r : ZMod p) = b^i →
(−1 : ZMod p)^i = (r/p) в ZMod p. -/
theorem xn_z13_zmod (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) {r : ℤ} (hr : (r : ZMod p) = b ^ i) :
    ((-1 : ZMod p) ^ i) = (legendreSym p r : ZMod p) := by
  unfold legendreSym
  rw [hr]
  exact xn_z13_quadraticChar p hp4 hb i

/-- Лемма 13z в ℤ: p простое, p % 4 = 3, b : ZMod p — примитивный корень
(orderOf b = p−1), r : ℤ с (r : ZMod p) = b^i. Тогда sgn i = (r/p)
(РАВЕНСТВО В ℤ; обе стороны лежат в {−1, 1}). -/
theorem xn_z13_int (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) {r : ℤ} (hr : (r : ZMod p) = b ^ i) :
    xn_sgn i = legendreSym p r := by
  have hneq : (r : ZMod p) ≠ 0 := by
    rw [hr]
    exact xn_b_pow_ne_zero p hb i
  have hz : (xn_sgn i : ZMod p) = (legendreSym p r : ZMod p) := by
    calc
      (xn_sgn i : ZMod p) = (-1 : ZMod p) ^ i := xn_sgn_zmod p i
      _ = (legendreSym p r : ZMod p) := xn_z13_zmod p hp4 hb i hr
  have hx : xn_sgn i = 1 ∨ xn_sgn i = -1 := xn_sgn_eq_one_or_neg_one i
  have hy : legendreSym p r = 1 ∨ legendreSym p r = -1 := legendreSym.eq_one_or_neg_one p hneq
  have hgt : 2 < p := xn_two_lt_of_mod_four p hp4
  exact xn_eq_of_zmod_eq p hx hy hgt hz

-- ============================================================
-- §3. МОДУЛЯРНЫЕ МОСТЫ И ИНЪЕКТИВНОСТЬ СТЕПЕНЕЙ
-- ============================================================

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p).
[копия conv_s3_real.lean r3_zmod_mod_natCast / conv_batch1.lean cb1_zmod_mod_natCast, rc=0] -/
lemma xn_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- Инъективность степеней примитивного корня: из (↑b)^i = (↑b)^j
и i, j < p−1 следует i = j (порядок p−1 делит разность; mod-аргумент).
[копия conv_s3_real.lean r3_zmod_pow_inj, rc=0] -/
theorem xn_zmod_pow_inj (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) {i j : ℕ} (hi : i < p - 1) (hj : j < p - 1)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    omega
  have hcong : i ≡ j [MOD p - 1] := by
    simpa [hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Set.InjOn-форма: степени b инъективны на range (p−1). -/
theorem xn_pow_injOn (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) :
    Set.InjOn (fun i : ℕ => (b : ZMod p) ^ i) (Finset.range (p - 1) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < p - 1 := by simpa using hi
  have hj' : j < p - 1 := by simpa using hj
  exact xn_zmod_pow_inj p b hord hi' hj' h

-- ============================================================
-- §4. ЛЕММА A (СДВИГ ЦИФР): d_i(n) = d_{(i+s) mod (p−1)}(1) при b^s ≡ n
--     [модулярное ядро: r_i(n) = (n·b^i)%p; n·b^i ≡ b^{s+i} ≡ b^{(s+i) mod (p−1)}
--      (Fermat: b^{p−1} = 1 из hord); ср. orbit_shift.lean os_shift_multi]
-- ============================================================

/-- ГЛАВНОЕ ЯДРО: если (n : ZMod p) = (b : ZMod p)^s, то цифра d_i дроби n/p
равна цифре d_{(i+s) mod (p−1)} дроби 1/p (циклический сдвиг периода на s,
индекс по модулю T = p−1). Доказательство — равенство остатков в ZMod p
(цепочка степеней с редукцией по b^{p−1} = 1), перенос через
natCast_eq_natCast_iff (обе части < p). -/
theorem xn_d_shift (p b : ℕ) [Fact p.Prime] (hord : orderOf (b : ZMod p) = p - 1)
    {n s i : ℕ} (hs : (n : ZMod p) = (b : ZMod p) ^ s) :
    xn_d p b n i = xn_d p b 1 ((i + s) % (p - 1)) := by
  have hpowT1 : (b : ZMod p) ^ (p - 1) = 1 := xn_pow_order_eq_one p hord
  have hz : ((n * b ^ i : ℕ) : ZMod p) = ((b ^ ((i + s) % (p - 1)) : ℕ) : ZMod p) := by
    calc
      ((n * b ^ i : ℕ) : ZMod p) = (n : ZMod p) * ((b ^ i : ℕ) : ZMod p) := by
        rw [Nat.cast_mul]
      _ = (b : ZMod p) ^ s * (b : ZMod p) ^ i := by
        rw [hs, Nat.cast_pow]
      _ = (b : ZMod p) ^ (s + i) := by
        rw [← pow_add]
      _ = (b : ZMod p) ^ (i + s) := by
        exact congrArg (fun e : ℕ => (b : ZMod p) ^ e) (by omega : s + i = i + s)
      _ = (b : ZMod p) ^ ((p - 1) * ((i + s) / (p - 1)) + (i + s) % (p - 1)) := by
        exact congrArg (fun e : ℕ => (b : ZMod p) ^ e) (Nat.div_add_mod (i + s) (p - 1)).symm
      _ = (b : ZMod p) ^ ((p - 1) * ((i + s) / (p - 1)))
            * (b : ZMod p) ^ ((i + s) % (p - 1)) := by
        rw [pow_add]
      _ = ((b : ZMod p) ^ (p - 1)) ^ ((i + s) / (p - 1))
            * (b : ZMod p) ^ ((i + s) % (p - 1)) := by
        rw [pow_mul]
      _ = (b : ZMod p) ^ ((i + s) % (p - 1)) := by
        rw [hpowT1]
        simp
      _ = ((b ^ ((i + s) % (p - 1)) : ℕ) : ZMod p) := by
        rw [Nat.cast_pow]
  have hrem : xn_r p b n i = xn_r p b 1 ((i + s) % (p - 1)) := by
    have hmod : (n * b ^ i) % p = (b ^ ((i + s) % (p - 1))) % p := by
      exact (ZMod.natCast_eq_natCast_iff (n * b ^ i) (b ^ ((i + s) % (p - 1))) p).mp hz
    unfold xn_r
    calc
      (n * b ^ i) % p = (b ^ ((i + s) % (p - 1))) % p := hmod
      _ = (1 * b ^ ((i + s) % (p - 1))) % p := by simp
  unfold xn_d
  rw [hrem]

-- ============================================================
-- §5. ПЕРЕИНДЕКСАЦИЯ ЗНАКОПЕРЕМЕННОЙ СУММЫ ПРИ ЦИКЛИЧЕСКОМ СДВИГЕ:
--     Σ_{i<T} sgn(i)·F((i+s) mod T) = sgn(s)·Σ_{j<T} sgn(j)·F(j)
--     (нужно: (−1)^T = 1 — верно для T = p−1 при p ≡ 3 (mod 4))
-- ============================================================

/-- (−1 : ℤ)^i = (−1)^s · (−1)^{(i+s) mod T}, если (−1)^T = 1:
i+s = T·q + r ⟹ (−1)^{i+s} = ((−1)^T)^q·(−1)^r = (−1)^r; умножаем на (−1)^s
(квадрат (−1)^s равен 1). -/
lemma xn_sgn_shift_mod (T s i : ℕ) (hpowT : (-1 : ℤ) ^ T = 1) :
    xn_sgn i = xn_sgn s * xn_sgn ((i + s) % T) := by
  let q := (i + s) / T
  let r := (i + s) % T
  unfold xn_sgn
  have hdiv : T * q + r = i + s := by
    dsimp [q, r]
    exact (Nat.div_add_mod (i + s) T)
  have hred : (-1 : ℤ) ^ (i + s) = (-1 : ℤ) ^ r := by
    calc
      (-1 : ℤ) ^ (i + s) = (-1 : ℤ) ^ (T * q + r) := by
        exact congrArg (fun e : ℕ => (-1 : ℤ) ^ e) hdiv.symm
      _ = (-1 : ℤ) ^ (T * q) * (-1 : ℤ) ^ r := by
        rw [pow_add]
      _ = ((-1 : ℤ) ^ T) ^ q * (-1 : ℤ) ^ r := by
        rw [pow_mul]
      _ = (-1 : ℤ) ^ r := by
        rw [hpowT]
        simp
  have hcore : (-1 : ℤ) ^ i * (-1 : ℤ) ^ s = (-1 : ℤ) ^ r := by
    calc
      (-1 : ℤ) ^ i * (-1 : ℤ) ^ s = (-1 : ℤ) ^ (i + s) := by
        rw [← pow_add]
      _ = (-1 : ℤ) ^ r := hred
  have hbb : (-1 : ℤ) ^ s * (-1 : ℤ) ^ s = 1 := by
    calc
      (-1 : ℤ) ^ s * (-1 : ℤ) ^ s = (-1 : ℤ) ^ (s + s) := by
        rw [← pow_add]
      _ = (-1 : ℤ) ^ (2 * s) := by
        exact congrArg (fun e : ℕ => (-1 : ℤ) ^ e) (by omega : s + s = 2 * s)
      _ = ((-1 : ℤ) ^ 2) ^ s := by
        rw [pow_mul]
      _ = 1 := by
        norm_num
  have hfinal : (-1 : ℤ) ^ i = (-1 : ℤ) ^ s * (-1 : ℤ) ^ r := by
    calc
      (-1 : ℤ) ^ i = (-1 : ℤ) ^ i * ((-1 : ℤ) ^ s * (-1 : ℤ) ^ s) := by
        rw [hbb]
        ring
      _ = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ s) * (-1 : ℤ) ^ s := by
        ring
      _ = (-1 : ℤ) ^ r * (-1 : ℤ) ^ s := by
        rw [hcore]
      _ = (-1 : ℤ) ^ s * (-1 : ℤ) ^ r := by
        ring
  simpa [r] using hfinal

/-- (−1 : ℤ)^(p−1) = 1 при p ≡ 3 (mod 4) (T = p−1 чётно: p = 2·(p/2)+1). -/
lemma xn_neg_one_pow_T (p : ℕ) (hp4 : p % 4 = 3) : (-1 : ℤ) ^ (p - 1) = 1 := by
  have hodd : p = 2 * (p / 2) + 1 := xn_odd_pow_half p hp4
  have hT : p - 1 = 2 * (p / 2) := by omega
  calc
    (-1 : ℤ) ^ (p - 1) = (-1 : ℤ) ^ (2 * (p / 2)) := by
      exact congrArg (fun e : ℕ => (-1 : ℤ) ^ e) hT
    _ = ((-1 : ℤ) ^ 2) ^ (p / 2) := by
      rw [pow_mul]
    _ = 1 := by
      norm_num

/-- Инъективность сдвига с wrap-ом: из (i+s) mod T = (j+s) mod T и
i, j < T следует i = j (сокращение по модулю T). -/
lemma xn_add_mod_inj (T s : ℕ) {i j : ℕ} (hi : i < T) (hj : j < T)
    (h : (i + s) % T = (j + s) % T) : i = j := by
  have hcast : ((i + s) % T : ZMod T) = ((j + s) % T : ZMod T) :=
    congrArg (fun x : ℕ => (x : ZMod T)) h
  have h1 : ((i + s) : ZMod T) = ((j + s) : ZMod T) := by
    simpa [xn_zmod_mod_natCast] using hcast
  have h1' : (i : ZMod T) + (s : ZMod T) = (j : ZMod T) + (s : ZMod T) := by
    simpa [Nat.cast_add] using h1
  have h2 : (i : ZMod T) = (j : ZMod T) := add_right_cancel h1'
  have hmod : i ≡ j [MOD T] := (ZMod.natCast_eq_natCast_iff i j T).mp h2
  exact Nat.ModEq.eq_of_lt_of_lt hmod hi hj

/-- Переиндексация: i ↦ (i+s) mod T — биекция range T (сдвиг с wrap-ом;
сюръективность — по мощности: инъективный образ range T имеет card T). -/
theorem xn_cyclic_reindex (T s : ℕ) (G : ℕ → ℤ) (hTpos : 0 < T) :
    (∑ i ∈ Finset.range T, G ((i + s) % T)) = ∑ j ∈ Finset.range T, G j := by
  classical
  exact Finset.sum_bij (s := Finset.range T) (t := Finset.range T)
    (f := fun i : ℕ => G ((i + s) % T)) (g := G) (fun i hi => (i + s) % T)
    (by
      intro i hi
      exact Finset.mem_range.mpr (Nat.mod_lt (i + s) hTpos))
    (by
      intro i hi j hj h
      exact xn_add_mod_inj T s (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
    (by
      -- сюръективность по мощности (образ = весь range T)
      intro j hj
      let S : Finset ℕ := (Finset.range T).image (fun a : ℕ => (a + s) % T)
      have hSsub : S ⊆ Finset.range T := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt (a + s) hTpos)
      have hInj : Set.InjOn (fun a : ℕ => (a + s) % T) (Finset.range T : Set ℕ) := by
        intro a ha b hb h
        exact xn_add_mod_inj T s (by simpa using ha) (by simpa using hb) h
      have hcardS : S.card = T := by
        unfold S
        exact (Finset.card_image_of_injOn hInj).trans (Finset.card_range T)
      have hEq : S = Finset.range T := by
        exact Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_range, hcardS])
      have hjS : j ∈ S := by simpa [hEq] using hj
      rw [Finset.mem_image] at hjS
      rcases hjS with ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩)
    (by
      intro i hi
      rfl)

/-- ЗНАКОПЕРЕМЕННАЯ СУММА ПРИ ЦИКЛИЧЕСКОМ СДВИГЕ: если (−1)^T = 1
(T чётно), то Σ_{i<T} sgn(i)·F((i+s) mod T) = sgn(s)·Σ_{j<T} sgn(j)·F(j).
Доказательство: sgn i = sgn s · sgn ((i+s) mod T) поточечно (xn_sgn_shift_mod),
затем выносим sgn s и переиндексируем (xn_cyclic_reindex). -/
theorem xn_sum_cyclic (T s : ℕ) (F : ℕ → ℤ) (hTpos : 0 < T) (hpowT : (-1 : ℤ) ^ T = 1) :
    (∑ i ∈ Finset.range T, xn_sgn i * F ((i + s) % T))
      = xn_sgn s * (∑ j ∈ Finset.range T, xn_sgn j * F j) := by
  have hstep : (∑ i ∈ Finset.range T, xn_sgn i * F ((i + s) % T))
        = ∑ i ∈ Finset.range T,
            xn_sgn s * (xn_sgn ((i + s) % T) * F ((i + s) % T)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [xn_sgn_shift_mod T s i hpowT]
    ring
  rw [hstep]
  rw [← Finset.mul_sum]
  apply congrArg (fun x : ℤ => xn_sgn s * x)
  exact xn_cyclic_reindex T s (fun j : ℕ => xn_sgn j * F j) hTpos

-- ============================================================
-- §6. СУЩЕСТВОВАНИЕ СДВИГА: full-reptend (hord) ⟹ степени b пробегают
--     ВСЕ ненулевые классы ZMod p (счёт по мощности: p−1 различных
--     ненулевых степеней среди p−1 ненулевых элементов)
-- ============================================================

/-- Если (b : ZMod p) имеет порядок p−1, то всякий ненулевой элемент
является степенью b (с показателем s < p−1). -/
theorem xn_pow_repr (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) {n : ℕ} (hzn : (n : ZMod p) ≠ 0) :
    ∃ s : ℕ, s < p - 1 ∧ (n : ZMod p) = (b : ZMod p) ^ s := by
  classical
  letI : NeZero p := ⟨Nat.Prime.ne_zero (Fact.out : p.Prime)⟩
  let S : Finset (ZMod p) := (Finset.range (p - 1)).image (fun i : ℕ => (b : ZMod p) ^ i)
  have hSsub : S ⊆ (Finset.univ.erase (0 : ZMod p)) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    exact Finset.mem_erase.mpr ⟨xn_b_pow_ne_zero p hord a, Finset.mem_univ _⟩
  have hcardS : S.card = p - 1 := by
    unfold S
    exact (Finset.card_image_of_injOn (xn_pow_injOn p b hord)).trans (Finset.card_range (p - 1))
  have hcardU : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    simp [ZMod.card]
  have hEq : S = (Finset.univ.erase (0 : ZMod p)) := by
    exact Finset.eq_of_subset_of_card_le hSsub (by rw [hcardU, hcardS])
  have hmem : (n : ZMod p) ∈ (Finset.univ.erase (0 : ZMod p)) := by
    exact Finset.mem_erase.mpr ⟨hzn, Finset.mem_univ _⟩
  have hxS : (n : ZMod p) ∈ S := by
    rw [hEq]
    exact hmem
  rw [Finset.mem_image] at hxS
  rcases hxS with ⟨a, ha, hfa⟩
  exact ⟨a, Finset.mem_range.mp ha, hfa.symm⟩

-- ============================================================
-- §7. ФИНАЛ: X(n/P) = (n/p)·X(1/P)
-- ============================================================

/-- X(n) = Σ_i sgn(i)·d_{(i+s) mod (p−1)}(1): подстановка сдвига цифр
(xn_d_shift) под знакопеременную сумму. -/
theorem xn_X_shift (p b : ℕ) [Fact p.Prime] (hord : orderOf (b : ZMod p) = p - 1)
    {n s : ℕ} (hs : (n : ZMod p) = (b : ZMod p) ^ s) :
    xn_X p b n = (∑ i ∈ Finset.range (p - 1),
      xn_sgn i * (xn_d p b 1 ((i + s) % (p - 1)) : ℤ)) := by
  unfold xn_X
  apply Finset.sum_congr rfl
  intro i hi
  rw [xn_d_shift p b hord hs]

/-- ФИНАЛ (DFT-3b): для полного периода T = p−1 (b — примитивный корень,
p ≡ 3 (mod 4)) и любого 1 ≤ n < p:
X_{T/2}(n/p) = (n/p)·X_{T/2}(1/p) — знакопеременная сумма цифр периода n/p
равна знаку Лежандра (n/p), умноженному на ту же сумму для 1/p.
Доказательство: n = b^s (mod p) [xn_pow_repr]; сдвиг цифр [xn_X_shift];
знакопеременность сдвига [xn_sum_cyclic, (−1)^T = 1 из p ≡ 3 mod 4];
13z: sgn s = (n/p) [xn_z13_int]. -/
theorem xn_main (p b n : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hord : orderOf (b : ZMod p) = p - 1) (hn1 : 1 ≤ n) (hnp : n < p) :
    xn_X p b n = legendreSym p (n : ℤ) * xn_X p b 1 := by
  have hnpos : 0 < n := by omega
  have hzn : (n : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hz
    have hle : p ≤ n := Nat.le_of_dvd hnpos hd
    omega
  rcases xn_pow_repr p b hord hzn with ⟨s, hsT, hs⟩
  have hTpos : 0 < p - 1 := by
    have h23 : 2 < p := xn_two_lt_of_mod_four p hp4
    omega
  have hpowT : (-1 : ℤ) ^ (p - 1) = 1 := xn_neg_one_pow_T p hp4
  have hX : xn_X p b n = xn_sgn s * xn_X p b 1 := by
    calc
      xn_X p b n
          = (∑ i ∈ Finset.range (p - 1),
              xn_sgn i * (xn_d p b 1 ((i + s) % (p - 1)) : ℤ)) :=
            xn_X_shift p b hord hs
      _ = xn_sgn s * (∑ j ∈ Finset.range (p - 1), xn_sgn j * (xn_d p b 1 j : ℤ)) :=
            xn_sum_cyclic (p - 1) s (fun j : ℕ => (xn_d p b 1 j : ℤ)) hTpos hpowT
      _ = xn_sgn s * xn_X p b 1 := by
            rfl
  have hsgn : xn_sgn s = legendreSym p (n : ℤ) := by
    have hcast : ((n : ℤ) : ZMod p) = (n : ZMod p) := by simp
    have hr : ((n : ℤ) : ZMod p) = (b : ZMod p) ^ s := by
      rw [hcast]
      exact hs
    exact xn_z13_int p hp4 (b := (b : ZMod p)) hord (i := s) (r := (n : ℤ)) hr
  rw [hX, hsgn]

end XAltNumerator
