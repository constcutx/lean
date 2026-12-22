import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

-- ============================================================
-- conv_s3.lean — ШАГ S3 свёртки Эйзенштейна–Лерха (conv_plan.md, §1 S3):
--   X = E, где X := Σ_{i<p−1} sgn(i)·d_i (знакопеременная сумма цифр периода,
--   T = p−1) и E := Σ_{x∈Icc 1 (p−1)} (x/p)·⌊b·x/p⌋ (свёртка через символ
--   Лежандра 13z и биекцию i ↦ r_i = b^i mod p).
--
-- АБСТРАКТНАЯ МОДЕЛЬ (см. conv_plan.md §1 S3, §4 риск R1; обход B): даны
--   p : ℕ (простое), b : ℕ, цифры d : ℕ → ℕ, остатки r : ℕ → ℕ
-- с гипотезами:
--   H1 (s3_longdiv): деление в столбик — b·r_i = d_i·p + r_{i+1}, r_{i+1} < p
--                    для i < p−1 (конкретно: d_i = ⌊b·r_i/p⌋, r_{i+1} = (b·r_i)%p);
--   H2 (s3_z13):     13z в ℤ-форме — sgn i = (r_i/p) для i < p−1
--                    (конкретная реализация — x_alt_hminus.lean, res-a);
--   H3 (s3_bijection): r — биекция range (p−1) ↔ Icc 1 (p−1) (полный период).
-- Тогда X = E — чистая переиндексация суммы (биекция по H3) + подстановка
-- цифр d_i = ⌊b·r_i/p⌋ из H1 и знаков sgn i = (r_i/p) из H2.
--
-- САМОДОСТАТОЧНОСТЬ: import Mathlib (никаких импортов своих файлов).
-- Стиль: x_alt_finset.lean (всё в ℕ/ℤ, Finset-суммы, без ZMod).
-- Леммы: s3_nat_div_eq (вспомогательная арифметика деления),
--        s3_digit_div / s3_digit_div_of_longdiv  (d_i = ⌊b·r_i/p⌋, см. NL-дубль),
--        s3_sum_bij_rests (4a: переиндексация по биекции r),
--        s3_summand_rewrite (4b: подстановка 13z + цифр под суммой),
--        s3_main (4c: X = E).
-- ============================================================

noncomputable section

open scoped BigOperators

namespace ConvS3

-- ============================================================
-- 1. МОДЕЛЬ: определения X, E и гипотез H1–H3
-- ============================================================

/-- Знак: sgn i = (−1)^i (в ℤ). -/
def s3_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

/-- X = Σ_{i<p−1} sgn(i)·d_i — знакопеременная сумма цифр полного периода. -/
def s3_X (p : ℕ) (d : ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range (p - 1), s3_sgn i * (d i : ℤ)

/-- E = Σ_{x∈Icc 1 (p−1)} (x/p)·⌊b·x/p⌋ — свёртка (сумма Эйзенштейна). -/
def s3_E (p b : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.Icc 1 (p - 1), legendreSym p (x : ℤ) * ((b * x / p : ℕ) : ℤ)

/-- H1: длинное деление: b·r_i = d_i·p + r_{i+1}, остаток r_{i+1} < p (i < p−1). -/
def s3_longdiv (p b : ℕ) (d r : ℕ → ℕ) : Prop :=
  ∀ i, i < p - 1 → b * r i = d i * p + r (i + 1) ∧ r (i + 1) < p

/-- H2 (13z, ℤ-форма): sgn i = (r_i/p) для i < p−1
(в конкретной модели r_i = b^i mod p это 13z; здесь — гипотеза модели). -/
def s3_z13 (p : ℕ) [Fact p.Prime] (r : ℕ → ℕ) : Prop :=
  ∀ i, i < p - 1 → s3_sgn i = legendreSym p (r i : ℤ)

/-- H3: r — биекция range (p−1) ↔ Icc 1 (p−1): образ лежит в Icc,
r инъективна на i < p−1 и сюръективна на Icc 1 (p−1). -/
def s3_bijection (p : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i, i < p - 1 → r i ∈ Finset.Icc 1 (p - 1)) ∧
    (∀ ⦃i j : ℕ⦄, i < p - 1 → j < p - 1 → r i = r j → i = j) ∧
      (∀ x, x ∈ Finset.Icc 1 (p - 1) → ∃ i, i < p - 1 ∧ r i = x)

/-- X разворачивается в сумму по range (p−1). -/
theorem s3_X_def (p : ℕ) (d : ℕ → ℕ) :
    s3_X p d = ∑ i ∈ Finset.range (p - 1), s3_sgn i * (d i : ℤ) :=
  rfl

/-- E разворачивается в сумму по Icc 1 (p−1). -/
theorem s3_E_def (p b : ℕ) [Fact p.Prime] :
    s3_E p b =
      ∑ x ∈ Finset.Icc 1 (p - 1),
        legendreSym p (x : ℤ) * ((b * x / p : ℕ) : ℤ) :=
  rfl

-- ============================================================
-- 2. ЦИФРА = ЦЕЛАЯ ЧАСТЬ: d_i = ⌊b·r_i/p⌋ из H1
--    (дубль вывода res-f1/digits_rests: Nat-деление; самодостаточно)
-- ============================================================

/-- Вспомогательная арифметика: если m = q·d + s и s < d, то m/d = q
(Nat-деление). Выводится из Nat.div_eq_of_lt_le. -/
theorem s3_nat_div_eq {m q d s : ℕ} (hs : s < d) (h : m = q * d + s) :
    m / d = q := by
  apply Nat.div_eq_of_lt_le (m := m) (n := d) (k := q)
  · rw [h]
    exact Nat.le_add_right (q * d) s
  · rw [h]
    rw [Nat.add_mul, one_mul]
    omega

/-- d_i = (b·r_i)/p (Nat-деление) из одного уравнения «деления в столбик». -/
theorem s3_digit_div {p b : ℕ} {d r : ℕ → ℕ} {i : ℕ}
    (h1 : b * r i = d i * p + r (i + 1)) (hrem : r (i + 1) < p) :
    d i = b * r i / p := by
  exact (s3_nat_div_eq (m := b * r i) (q := d i) (d := p)
    (s := r (i + 1)) hrem h1).symm

/-- Версия s3_digit_div с гипотезой H1 (s3_longdiv) целиком. -/
theorem s3_digit_div_of_longdiv {p b : ℕ} {d r : ℕ → ℕ} {i : ℕ}
    (h1 : s3_longdiv p b d r) (hi : i < p - 1) :
    d i = b * r i / p := by
  exact s3_digit_div (h1 i hi).1 (h1 i hi).2

-- ============================================================
-- 3. (4a) ПЕРЕИНДЕКСАЦИЯ: Σ_{i<p−1} F(r_i) = Σ_{x∈Icc 1 (p−1)} F(x)
--    (Finset.sum_bij; биекция i ↦ r_i задана гипотезами hmap/hinj/hsurj)
-- ============================================================

theorem s3_sum_bij_rests {p : ℕ} {r : ℕ → ℕ} (F : ℕ → ℤ)
    (hmap : ∀ i, i < p - 1 → r i ∈ Finset.Icc 1 (p - 1))
    (hinj : ∀ ⦃i j : ℕ⦄, i < p - 1 → j < p - 1 → r i = r j → i = j)
    (hsurj : ∀ x, x ∈ Finset.Icc 1 (p - 1) → ∃ i, i < p - 1 ∧ r i = x) :
    (∑ i ∈ Finset.range (p - 1), F (r i)) = ∑ x ∈ Finset.Icc 1 (p - 1), F x := by
  exact Finset.sum_bij (s := Finset.range (p - 1)) (t := Finset.Icc 1 (p - 1))
    (f := fun i : ℕ => F (r i)) (g := F) (fun a ha => r a)
    (by
      intro a ha
      exact hmap a (Finset.mem_range.mp ha))
    (by
      intro a₁ ha₁ a₂ ha₂ h
      exact hinj (Finset.mem_range.mp ha₁) (Finset.mem_range.mp ha₂) h)
    (by
      intro x hx
      rcases hsurj x hx with ⟨i, hil, hri⟩
      exact ⟨i, Finset.mem_range.mpr hil, hri⟩)
    (by
      intro a ha
      rfl)

/-- Версия с гипотезой H3 (s3_bijection) целиком. -/
theorem s3_sum_bij_rests_of_bijection {p : ℕ} {r : ℕ → ℕ} (F : ℕ → ℤ)
    (h3 : s3_bijection p r) :
    (∑ i ∈ Finset.range (p - 1), F (r i)) = ∑ x ∈ Finset.Icc 1 (p - 1), F x := by
  rcases h3 with ⟨hmap, hinj, hsurj⟩
  exact s3_sum_bij_rests (p := p) F hmap hinj hsurj

-- ============================================================
-- 4. (4b) ПОДСТАНОВКА ПОД СУММОЙ: sgn i ↦ (r_i/p) (13z) и d_i ↦ ⌊b·r_i/p⌋
-- ============================================================

theorem s3_summand_rewrite {p b : ℕ} [Fact p.Prime] {d r : ℕ → ℕ}
    (h1 : s3_longdiv p b d r) (h2 : s3_z13 p r) :
    (∑ i ∈ Finset.range (p - 1), s3_sgn i * (d i : ℤ))
      = ∑ i ∈ Finset.range (p - 1),
          legendreSym p (r i : ℤ) * ((b * r i / p : ℕ) : ℤ) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i < p - 1 := Finset.mem_range.mp hi
  have hd : d i = b * r i / p := s3_digit_div_of_longdiv h1 hil
  rw [h2 i hil, hd]

-- ============================================================
-- 5. (4c) ГЛАВНАЯ ТЕОРЕМА ШАГА S3: X = E
-- ============================================================

theorem s3_main {p b : ℕ} [Fact p.Prime] {d r : ℕ → ℕ}
    (h1 : s3_longdiv p b d r) (h2 : s3_z13 p r) (h3 : s3_bijection p r) :
    s3_X p d = s3_E p b := by
  unfold s3_X s3_E
  rw [s3_summand_rewrite h1 h2]
  rcases h3 with ⟨hmap, hinj, hsurj⟩
  exact s3_sum_bij_rests (p := p)
    (F := fun x : ℕ => legendreSym p (x : ℤ) * ((b * x / p : ℕ) : ℤ))
    hmap hinj hsurj

-- ============================================================
-- 6. ВАРИАНТЫ С ПЕРЕСТАВЛЕННЫМИ МНОЖИТЕЛЯМИ (для интеграции):
--    x_alt_finset.lean пишет X-слагаемое как (d i) * sgn i, а план
--    conv_plan.md — X = Σ ((b·r_i/p):ℤ) * sgn i; свёртка E в S4 может
--    потребовать порядок ⌊b·x/p⌋ * (x/p). Все варианты равнозначны.
-- ============================================================

/-- X с порядком слагаемых (d_i)·sgn(i) (как в x_alt_finset.lean). -/
theorem s3_X_mul_comm (p : ℕ) (d : ℕ → ℕ) :
    s3_X p d = ∑ i ∈ Finset.range (p - 1), (d i : ℤ) * s3_sgn i := by
  unfold s3_X
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]

/-- E с порядком слагаемых ⌊b·x/p⌋ * (x/p). -/
theorem s3_E_mul_comm (p b : ℕ) [Fact p.Prime] :
    s3_E p b = ∑ x ∈ Finset.Icc 1 (p - 1),
      ((b * x / p : ℕ) : ℤ) * legendreSym p (x : ℤ) := by
  unfold s3_E
  apply Finset.sum_congr rfl
  intro x hx
  rw [mul_comm]

/-- S3 в «порядке x_alt_finset»: X' = Σ (d_i)·sgn(i) равен E' = Σ ⌊b·x/p⌋·(x/p). -/
theorem s3_main_mul_comm {p b : ℕ} [Fact p.Prime] {d r : ℕ → ℕ}
    (h1 : s3_longdiv p b d r) (h2 : s3_z13 p r) (h3 : s3_bijection p r) :
    (∑ i ∈ Finset.range (p - 1), (d i : ℤ) * s3_sgn i)
      = ∑ x ∈ Finset.Icc 1 (p - 1),
          ((b * x / p : ℕ) : ℤ) * legendreSym p (x : ℤ) := by
  calc
    (∑ i ∈ Finset.range (p - 1), (d i : ℤ) * s3_sgn i) = s3_X p d :=
      (s3_X_mul_comm p d).symm
    _ = s3_E p b := s3_main h1 h2 h3
    _ = ∑ x ∈ Finset.Icc 1 (p - 1),
          ((b * x / p : ℕ) : ℤ) * legendreSym p (x : ℤ) :=
      s3_E_mul_comm p b

end ConvS3
