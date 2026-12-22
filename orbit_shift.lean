import Mathlib

-- ============================================================
-- orbit_shift.lean — ЛЕММА A: УМНОЖЕНИЕ ЧИСЛИТЕЛЯ НА b СДВИГАЕТ ПЕРИОД
-- (фундамент для орбит; задача C1 пула, машина M1)
--
-- МАТЕМАТИКА: для дроби n/p в базе b остатки длинного деления —
-- r_i = (n·b^i) % p (r_0 = n%p = n при n < p), цифры d_i = ⌊b·r_i/p⌋.
-- Если числитель умножить на b (и взять остаток по модулю p: n ↦ b·n % p),
-- то ПОСЛЕДОВАТЕЛЬНОСТЬ ЦИФР СДВИГАЕТСЯ НА 1:
--     d_i(b·n mod p) = d_{i+1}(n)   для всех i
-- (интуиция: умножение на b двигает десятичную запятую на один разряд).
-- Это чистое тождество модулярной арифметики: (b·n%p)·b^i ≡ (b·n)·b^i =
-- n·b^{i+1} (mod p) — НЕ требует простоты p, взаимной простоты b и p или
-- n < p (гипотезы добавлены по ТЗ, чтобы теорему было удобно применять
-- в контексте полного периода, где они всё равно есть).
--
-- ОПРЕДЕЛЕНИЯ (адаптация r3_r/r3_d из conv_s3_real.lean на числитель n):
--   os_r p b n i = (n·b^i) % p    — остатки дроби n/p (r_0 = n при n < p)
--   os_d p b n i = (b·os_r p b n i) / p — цифры n/p (⌊b·r_i/p⌋ в ℕ)
--
-- ДОКАЗЫВАЕМ (0 < p; [Fact p.Prime], hcop, n < p — где требуется):
--   os_rest_step : (b·os_r p b n i) % p = os_r p b n (i+1)   [шаг остатков]
--   os_longdiv   : b·os_r(n,i) = os_d(n,i)·p + os_r(n,i+1)  [деление столбиком]
--   os_r_lt      : os_r p b n i < p                          [остатки в [0,p)]
--   os_shift     : os_d p b (b·n % p) i = os_d p b n (i+1)   [ГЛАВНОЕ, ЛЕММА A]
--   os_shift_multi : os_d p b (b^s·n % p) i = os_d p b n (i+s) [s-кратный сдвиг]
--
-- САМОДОСТАТОЧНОСТЬ: import Mathlib; namespace OrbitShift; префикс os_.
-- rc = 0, без sorry.
-- ============================================================

namespace OrbitShift

-- ============================================================
-- ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Остатки дроби n/p в базе b: r_i = (n·b^i) % p (r_0 = n%p = n при n < p). -/
def os_r (p b n i : ℕ) : ℕ := (n * b ^ i) % p

/-- Цифры n/p: d_i = (b·r_i)/p = ⌊b·r_i/p⌋ (в ℕ). -/
def os_d (p b n i : ℕ) : ℕ := (b * os_r p b n i) / p

-- ============================================================
-- МОДУЛЯРНЫЕ ТОЖДЕСТВА (без гипотез; p может быть и 0)
-- ============================================================

/-- (a%p)·b по модулю p неотличимо от a·b: ((a%p)·b)%p = (a·b)%p.
(двойной Nat.mul_mod: ((a%p)%p)·(b%p) ≡ ... ≡ (a%p)·(b%p)) -/
theorem os_mul_mod_left (a b p : ℕ) : ((a % p) * b) % p = (a * b) % p := by
  have h1 := Nat.mul_mod (a % p) b p
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b p).symm

/-- a·(b%p) по модулю p неотличимо от a·b: (a·(b%p))%p = (a·b)%p. -/
theorem os_mul_mod_right (a b p : ℕ) : (a * (b % p)) % p = (a * b) % p := by
  have h1 := Nat.mul_mod a (b % p) p
  rw [Nat.mod_mod] at h1
  exact h1.trans (Nat.mul_mod a b p).symm

/-- Шаг остатков: (b·r_i) % p = r_{i+1}, т.е.
(b·((n·b^i) % p)) % p = (n·b^(i+1)) % p (мультипликативность mod + pow_succ). -/
theorem os_rest_step (p b n i : ℕ) : (b * os_r p b n i) % p = os_r p b n (i + 1) := by
  unfold os_r
  calc
    (b * ((n * b ^ i) % p)) % p = ((b % p) * (((n * b ^ i) % p) % p)) % p := by
      exact Nat.mul_mod b ((n * b ^ i) % p) p
    _ = ((b % p) * ((n * b ^ i) % p)) % p := by
      exact congrArg (fun x : ℕ => x % p)
        (congrArg (fun x : ℕ => (b % p) * x) (Nat.mod_mod (n * b ^ i) p))
    _ = (b * (n * b ^ i)) % p := by
      exact (Nat.mul_mod b (n * b ^ i) p).symm
    _ = (n * b ^ (i + 1)) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [Nat.pow_succ]
      ring

-- ============================================================
-- 1. ДЛИННОЕ ДЕЛЕНИЕ: b·r_i = d_i·p + r_{i+1} (для ЛЮБОГО i, 0 < p)
-- ============================================================

/-- b·(os_r n i) = (os_d n i)·p + os_r n (i+1): b·r_i = d_i·p + r_{i+1}
(из Nat.div_add_mod: (b·r/p)·p + (b·r)%p = b·r, и os_rest_step). -/
theorem os_longdiv (p b n i : ℕ) (hp : 0 < p) :
    b * os_r p b n i = os_d p b n i * p + os_r p b n (i + 1) := by
  have hnat : ((b * os_r p b n i) / p) * p + (b * os_r p b n i) % p
      = b * os_r p b n i := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (b * os_r p b n i) p)
  rw [os_rest_step p b n i] at hnat
  simpa [os_d] using hnat.symm

-- ============================================================
-- 2. ОСТАТКИ ЛЕЖАТ В [0, p)
-- ============================================================

/-- Остаток os_r p b n i < p при 0 < p (Nat.mod_lt). -/
theorem os_r_lt (p b n i : ℕ) (hp : 0 < p) : os_r p b n i < p := by
  simpa [os_r] using Nat.mod_lt (n * b ^ i) hp

/-- Замена числителя на его остаток не меняет последовательности остатков:
os_r p b (x % p) i = os_r p b x i (нужно в базах индукций). -/
theorem os_r_mod_eq (p b x i : ℕ) : os_r p b (x % p) i = os_r p b x i := by
  unfold os_r
  exact os_mul_mod_left x (b ^ i) p

-- ============================================================
-- 3. ГЛАВНОЕ (ЛЕММА A): СДВИГ ЦИФР УМНОЖЕНИЕМ ЧИСЛИТЕЛЯ НА b
-- ============================================================

/-- ЦИФРЫ ((b·n mod p)/p) = ЦИФРЫ (n/p), СДВИНУТЫЕ НА 1:
os_d p b (b·n % p) i = os_d p b n (i+1) для ВСЕХ i.
Доказательство: (b·n%p)·b^i ≡ (b·n)·b^i = n·b^{i+1} (mod p) — чистая
модулярная арифметика (os_mul_mod_left + pow_succ), гипотезы не нужны
(оставлены по ТЗ для удобства применений в контексте полного периода). -/
theorem os_shift (p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (hn : n < p)
    (i : ℕ) : os_d p b (b * n % p) i = os_d p b n (i + 1) := by
  have hrr : os_r p b (b * n % p) i = os_r p b n (i + 1) := by
    unfold os_r
    calc
      ((b * n % p) * b ^ i) % p = ((b * n) * b ^ i) % p := by
        exact os_mul_mod_left (b * n) (b ^ i) p
      _ = (n * b ^ (i + 1)) % p := by
        apply congrArg (fun x : ℕ => x % p)
        rw [Nat.pow_succ]
        ring
  calc
    os_d p b (b * n % p) i = (b * os_r p b (b * n % p) i) / p := rfl
    _ = (b * os_r p b n (i + 1)) / p := by rw [hrr]
    _ = os_d p b n (i + 1) := rfl

-- ============================================================
-- 4. (желательно) МНОГОКРАТНЫЙ СДВИГ: b^s · n % p даёт сдвиг на s
-- ============================================================

/-- Итерация Леммы A: os_d p b (b^s · n % p) i = os_d p b n (i+s)
(s-кратное умножение числителя на b сдвигает цифры на s позиций;
индукция по s: база — os_r_mod_eq, шаг — os_shift + pow_succ). -/
theorem os_shift_multi (p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hn : n < p) : ∀ s i : ℕ, os_d p b (b ^ s * n % p) i = os_d p b n (i + s) := by
  have hpz : 0 < p := by
    exact lt_trans (by decide : 0 < 1) (Nat.Prime.one_lt (Fact.out : p.Prime))
  intro s
  induction s with
  | zero =>
      intro i
      have hb0 : b ^ 0 * n % p = n % p := by simp
      have hmod : os_d p b (n % p) i = os_d p b n i := by
        unfold os_d
        rw [os_r_mod_eq p b n i]
      rw [hb0, hmod, Nat.add_zero]
  | succ s ih =>
      intro i
      have hb : b ^ (s + 1) * n % p = b * (b ^ s * n % p) % p := by
        calc
          b ^ (s + 1) * n % p = (b * (b ^ s * n)) % p := by
            apply congrArg (fun x : ℕ => x % p)
            rw [Nat.pow_succ]
            ring
          _ = b * (b ^ s * n % p) % p := (os_mul_mod_right b (b ^ s * n) p).symm
      have hlt : b ^ s * n % p < p := Nat.mod_lt (b ^ s * n) hpz
      have hsh := os_shift p b (b ^ s * n % p) hcop hlt i
      have hih := ih (i + 1)
      have harg : (i + 1) + s = i + (s + 1) := by omega
      calc
        os_d p b (b ^ (s + 1) * n % p) i
            = os_d p b (b * (b ^ s * n % p) % p) i := by rw [hb]
        _ = os_d p b (b ^ s * n % p) (i + 1) := hsh
        _ = os_d p b n ((i + 1) + s) := hih
        _ = os_d p b n (i + (s + 1)) := by rw [harg]

end OrbitShift
