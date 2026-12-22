import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime


-- ============================================================
-- conv_s3_real.lean — СШИВКА абстрактного шага S3 (conv_s3.lean) с
-- КОНКРЕТИКОЙ периода: r_i = b^i mod p (остатки длинного деления 1/p,
-- полный период T = p−1), d_i = (b·r_i)/p (цифры). Волна 3 (res-beta2);
-- conv_plan.md §1 S3 (X = E), §4 R1 (биекции по вычетам), обход B.
--
-- ГИПОТЕЗЫ (для p : ℕ, [Fact p.Prime], b : ℕ):
--   hcop : Nat.Coprime b p;  hord : orderOf (b : ZMod p) = p − 1;
--   hp4 : p % 4 = 3 (нужно только для 13z/знака, §5).
-- ДОКАЗЫВАЕМ (конкретику H1–H3 модели ConvS3):
--   r3_longdiv  (H1): b·r_i = d_i·p + r_{i+1} ∧ r_{i+1} < p для i < p−1;
--   r3_z13      (H2): sgn i = (r_i/p) в ℤ для i < p−1 (13z, через a2_form);
--   r3_bijection(H3): i ↦ r_i — биекция range (p−1) ↔ Icc 1 (p−1);
--   r3_main (ФИНАЛ): s3_X p (r3_d p b) = s3_E p b (применение s3_main).
--
-- САМОДОСТАТОЧНОСТЬ: import Mathlib; namespace ConvS3Real. Копии из
-- conv_s3.lean (ConvS3), conv_batch1.lean (ConvBatch1, cb1), x_13z_int.lean
-- (X13zInt, a2) помечены комментариями-источниками (все rc=0).
-- ============================================================

noncomputable section

open scoped BigOperators

namespace ConvS3Real

-- инстансы Fact/NeZero внутри доказательств — стиль x_13z_int.lean:
set_option linter.style.haveILetI false

-- ============================================================
-- §1. МОДЕЛЬ ШАГА S3 — [копия conv_s3.lean, ConvS3, rc=0]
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

/-- H2 (13z, ℤ-форма): sgn i = (r_i/p) для i < p−1. -/
def s3_z13 (p : ℕ) [Fact p.Prime] (r : ℕ → ℕ) : Prop :=
  ∀ i, i < p - 1 → s3_sgn i = legendreSym p (r i : ℤ)

/-- H3: r — биекция range (p−1) ↔ Icc 1 (p−1): образ лежит в Icc,
r инъективна на i < p−1 и сюръективна на Icc 1 (p−1). -/
def s3_bijection (p : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i, i < p - 1 → r i ∈ Finset.Icc 1 (p - 1)) ∧
    (∀ ⦃i j : ℕ⦄, i < p - 1 → j < p - 1 → r i = r j → i = j) ∧
      (∀ x, x ∈ Finset.Icc 1 (p - 1) → ∃ i, i < p - 1 ∧ r i = x)

-- [копия conv_s3.lean §2] ЦИФРА = ЦЕЛАЯ ЧАСТЬ: d_i = ⌊b·r_i/p⌋ из H1

/-- Вспомогательная арифметика: если m = q·d + s и s < d, то m/d = q. -/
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

-- [копия conv_s3.lean §3] (4a) ПЕРЕИНДЕКСАЦИЯ: Σ_{i<p−1} F(r_i) = Σ_{x∈Icc} F(x)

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

-- [копия conv_s3.lean §4] (4b) ПОДСТАНОВКА ПОД СУММОЙ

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

-- [копия conv_s3.lean §5] (4c) ГЛАВНАЯ ТЕОРЕМА ШАГА S3: X = E (по H1–H3)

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
-- §2. КОНКРЕТИКА ПЕРИОДА: r_i = b^i mod p, d_i = (b·r_i)/p
-- ============================================================

/-- Остатки периода: r_i = b^i mod p (r_0 = 1%p = 1 при 1 < p). -/
def r3_r (p b : ℕ) (i : ℕ) : ℕ := (b ^ i) % p

/-- Цифры «деления в столбик»: d_i = (b·r_i)/p (⌊b·r_i/p⌋ в ℕ). -/
def r3_d (p b : ℕ) (i : ℕ) : ℕ := (b * r3_r p b i) / p

-- ============================================================
-- §3. H1: ДЛИННОЕ ДЕЛЕНИЕ ДЛЯ ОСТАТКОВ ПЕРИОДА (r3_longdiv)
-- ============================================================

/-- Остаток шага: (b·(b^i % p)) % p = b^(i+1) % p
(мультипликативность mod: (b·x)%p = (b·(x%p))%p; pow_succ). -/
theorem r3_mul_mod_next (p b i : ℕ) : (b * (b ^ i % p)) % p = b ^ (i + 1) % p := by
  calc
    (b * (b ^ i % p)) % p = ((b % p) * ((b ^ i % p) % p)) % p := by
      rw [Nat.mul_mod]
    _ = (b % p * (b ^ i % p)) % p := by
      rw [Nat.mod_mod]
    _ = (b * b ^ i) % p := by
      rw [← Nat.mul_mod]
    _ = b ^ (i + 1) % p := by
      apply congrArg (fun x : ℕ => x % p)
      rw [Nat.pow_succ, mul_comm b (b ^ i)]

/-- H1: b·r_i = d_i·p + r_{i+1} ∧ r_{i+1} < p для i < p−1
(Nat.div_add_mod + остаток шага + mod_lt). -/
theorem r3_longdiv (p b : ℕ) (hp : 0 < p) :
    ∀ i, i < p - 1 →
      b * r3_r p b i = r3_d p b i * p + r3_r p b (i + 1) ∧ r3_r p b (i + 1) < p := by
  intro i hi
  constructor
  · -- b·r_i = d_i·p + r_{i+1}
    have hnat := Nat.div_add_mod (b * (b ^ i % p)) p
    -- hnat : p * ((b·(b^i%p))/p) + (b·(b^i%p))%p = b·(b^i%p)
    have hrem : b * (b ^ i % p) % p = b ^ (i + 1) % p := r3_mul_mod_next p b i
    have hnat' : (b * (b ^ i % p)) / p * p + b ^ (i + 1) % p = b * (b ^ i % p) := by
      rw [hrem] at hnat
      simpa [Nat.mul_comm] using hnat
    unfold r3_r r3_d
    exact hnat'.symm
  · -- r_{i+1} < p
    unfold r3_r
    exact Nat.mod_lt (b ^ (i + 1)) hp

/-- Остаток < p (для любого i, 0 < p). -/
theorem r3_r_lt (p b : ℕ) (i : ℕ) (hp : 0 < p) : r3_r p b i < p := by
  simpa [r3_r] using Nat.mod_lt (b ^ i) hp

/-- Остаток r_i ≠ 0: p ∤ b^i (из hcop; Coprime.pow_left + gcd). -/
theorem r3_r_ne_zero (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (i : ℕ) :
    r3_r p b i ≠ 0 := by
  intro hz
  have hpd : p ∣ b ^ i := Nat.dvd_of_mod_eq_zero (by simpa [r3_r] using hz)
  have hc : Nat.Coprime (b ^ i) p := hcop.pow_left i
  have hg : p ∣ Nat.gcd (b ^ i) p := Nat.dvd_gcd hpd (dvd_refl p)
  have hg1 : Nat.gcd (b ^ i) p = 1 := hc.gcd_eq_one
  have hp1 : p = 1 := (Nat.dvd_one.mp (by simpa [hg1] using hg))
  have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  omega

/-- Остаток ≥ 1: r_i ∈ {1, …, p−1} (H3(a), часть 1). -/
theorem r3_r_pos (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (i : ℕ) :
    1 ≤ r3_r p b i := by
  have hpz : 0 < r3_r p b i := Nat.pos_of_ne_zero (r3_r_ne_zero p b hcop i)
  omega

/-- Образ в Icc 1 (p−1): для i < p−1 выполнено r_i ∈ Icc 1 (p−1). -/
theorem r3_map_mem (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    ∀ i, i < p - 1 → r3_r p b i ∈ Finset.Icc 1 (p - 1) := by
  intro i hi
  rw [Finset.mem_Icc]
  constructor
  · exact r3_r_pos p b hcop i
  · have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    have hlt : r3_r p b i < p := r3_r_lt p b i (by omega)
    omega


-- ============================================================
-- §4. ЛЕММА 13z — [копия x_13z_int.lean, X13zInt, rc=0] (имена a2_*)
-- Знак a2_sgn = s3_sgn; ZMod-форма 13z → Int-форма (a2_z13_int) →
-- следствие для свёртки a2_form: a2_sgn i = legendreSym p (a2_rpow p b i),
-- a2_rpow p b i = ((b : ZMod p)^i).val (канонический остаток).
-- ============================================================

/-- a2_sgn i = (−1)^i — знак (копия s3_sgn; совпадает по определению). -/
def a2_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

theorem a2_sgn_succ (i : ℕ) : a2_sgn (i + 1) = -a2_sgn i := by
  unfold a2_sgn
  rw [pow_succ]
  ring

/-- a2_sgn i ∈ {1, −1}. -/
theorem a2_sgn_eq_one_or_neg_one (i : ℕ) : a2_sgn i = 1 ∨ a2_sgn i = -1 := by
  induction i with
  | zero => left; simp [a2_sgn]
  | succ i ih =>
      rcases ih with hi | hi
      · right
        rw [a2_sgn_succ, hi]
      · left
        rw [a2_sgn_succ, hi]
        norm_num

/-- (sgn i : ZMod p) = (−1 : ZMod p)^i (тривиально: sgn = (−1 : ℤ)^i и каст). -/
theorem a2_sgn_zmod (p : ℕ) (i : ℕ) : (a2_sgn i : ZMod p) = (-1 : ZMod p) ^ i := by
  unfold a2_sgn
  rw [Int.cast_pow]
  congr 1
  norm_num

/-- p % 4 = 3 → 2 < p. -/
theorem a2_two_lt_of_mod_four (p : ℕ) (hp4 : p % 4 = 3) : 2 < p := by
  have hpmod : p = 4 * (p / 4) + 3 := by
    calc
      p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
      _ = 4 * (p / 4) + 3 := by rw [hp4]
  have hge : 3 ≤ p := by
    rw [hpmod]
    exact Nat.le_add_left 3 (4 * (p / 4))
  omega

/-- Если x, y ∈ {1, −1} (в ℤ) равны в ZMod p и 2 < p, то x = y в ℤ. -/
theorem a2_eq_of_zmod_eq (p : ℕ) {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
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
theorem a2_one_ne_zero_zmod (p : ℕ) [Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact one_ne_zero

/-- b^{p−1} = 1 для элемента b порядка p−1. -/
theorem a2_pow_order_eq_one (p : ℕ) {b : ZMod p} (hb : orderOf b = p - 1) :
    b ^ (p - 1) = 1 := by
  simpa [hb] using (pow_orderOf_eq_one (x := b))

/-- b^i ≠ 0: b^{p−1} = 1 (p ≥ 2) и 0^n = 0 при n ≥ 1, поэтому b^i ≠ 0. -/
theorem a2_b_pow_ne_zero (p : ℕ) [Fact p.Prime] {b : ZMod p} (hb : orderOf b = p - 1)
    (i : ℕ) : b ^ i ≠ 0 := by
  have hpow1 : b ^ (p - 1) = 1 := a2_pow_order_eq_one p hb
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
  have hone : (1 : ZMod p) ≠ 0 := a2_one_ne_zero_zmod p
  exact hone ((h1.symm.trans h2).symm)

/-- p % 4 = 3 → p = 2·(p/2) + 1 (p нечётно). -/
theorem a2_odd_pow_half (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : p = 2 * (p / 2) + 1 := by
  have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
  rw [Nat.odd_of_mod_four_eq_three hp4] at hdm
  exact hdm.symm

/-- Для примитивного корня b (порядок p−1) и p ≡ 3 (mod 4):
b^{p/2} = b^{(p−1)/2} = −1 (единственный элемент порядка 2 — это −1). -/
theorem a2_pow_half_eq_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) : b ^ (p / 2) = -1 := by
  have hpdef : p = 2 * (p / 2) + 1 := a2_odd_pow_half p hp4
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
theorem a2_z13_quadraticChar (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) :
    ((-1 : ZMod p) ^ i) = (quadraticChar (ZMod p) (b ^ i) : ZMod p) := by
  have hy := a2_pow_half_eq_neg_one p hp4 hb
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
theorem a2_z13_zmod (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) {r : ℤ} (hr : (r : ZMod p) = b ^ i) :
    ((-1 : ZMod p) ^ i) = (legendreSym p r : ZMod p) := by
  unfold legendreSym
  rw [hr]
  exact a2_z13_quadraticChar p hp4 hb i


/-- Лемма 13z в ℤ: p простое, p % 4 = 3, b : ZMod p — примитивный корень
(orderOf b = p−1), r : ℤ с (r : ZMod p) = b^i. Тогда sgn i = (r/p)
(РАВЕНСТВО В ℤ; обе стороны лежат в {−1, 1}). -/
theorem a2_z13_int (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) {r : ℤ} (hr : (r : ZMod p) = b ^ i) :
    a2_sgn i = legendreSym p r := by
  have hneq : (r : ZMod p) ≠ 0 := by
    rw [hr]
    exact a2_b_pow_ne_zero p hb i
  have hz : (a2_sgn i : ZMod p) = (legendreSym p r : ZMod p) := by
    calc
      (a2_sgn i : ZMod p) = (-1 : ZMod p) ^ i := a2_sgn_zmod p i
      _ = (legendreSym p r : ZMod p) := a2_z13_zmod p hp4 hb i hr
  have hx : a2_sgn i = 1 ∨ a2_sgn i = -1 := a2_sgn_eq_one_or_neg_one i
  have hy : legendreSym p r = 1 ∨ legendreSym p r = -1 := legendreSym.eq_one_or_neg_one p hneq
  have hgt : 2 < p := a2_two_lt_of_mod_four p hp4
  exact a2_eq_of_zmod_eq p hx hy hgt hz

/-- Канонический представитель b^i mod p: r_i = (b^i).val (0 ≤ r_i < p). -/
def a2_rpow (p : ℕ) (b : ZMod p) (i : ℕ) : ℤ := ((b ^ i).val : ℤ)

/-- (a2_rpow p b i : ZMod p) = b^i (val — представитель класса). -/
theorem a2_rpow_zmod (p : ℕ) [NeZero p] (b : ZMod p) (i : ℕ) :
    (a2_rpow p b i : ZMod p) = b ^ i := by
  unfold a2_rpow
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val (b ^ i)

/-- Следствие 13z для свёртки: sgn i = (r_i/p), r_i = (b^i).val. -/
theorem a2_form (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) : a2_sgn i = legendreSym p (a2_rpow p b i) := by
  letI : NeZero p := ⟨by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega⟩
  exact a2_z13_int (p := p) (hp4 := hp4) (hb := hb) (i := i) (r := a2_rpow p b i)
    (a2_rpow_zmod p b i)

-- ============================================================
-- §5. H2 (13z ДЛЯ r_i = b^i % p): r3_z13
-- ============================================================

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p).
[копия conv_batch1.lean cb1_zmod_mod_natCast, rc=0] -/
lemma r3_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- Мост: a2_rpow p (b : ZMod p) i = (r3_r p b i : ℤ), т.е.
((b : ZMod p)^i).val = (b^i : ℕ) % p = r3_r (каст в ℤ).
(цепочка: (↑b)^i = ↑(b^i) [Nat.cast_pow], val = x%p [ZMod.val_natCast]). -/
theorem r3_a2_rpow_eq (p b : ℕ) [Fact p.Prime] (i : ℕ) :
    a2_rpow p (b : ZMod p) i = (r3_r p b i : ℤ) := by
  unfold a2_rpow r3_r
  rw [← Nat.cast_pow]
  rw [ZMod.val_natCast]

/-- H2: 13z для остатков периода: sgn i = (r_i/p) для i < p−1
(через a2_form; r_i = (b^i).val = b^i % p, мост r3_a2_rpow_eq). -/
theorem r3_z13 (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hord : orderOf (b : ZMod p) = p - 1) :
    ∀ i, i < p - 1 → s3_sgn i = legendreSym p (r3_r p b i : ℤ) := by
  intro i hi
  calc
    s3_sgn i = a2_sgn i := rfl
    _ = legendreSym p (a2_rpow p (b : ZMod p) i) :=
      a2_form p hp4 (b := (b : ZMod p)) hord i
    _ = legendreSym p (r3_r p b i : ℤ) := by rw [r3_a2_rpow_eq p b i]


-- ============================================================
-- §6. H3: БИЕКЦИЯ i ↦ r_i НА range (p−1) ↔ Icc 1 (p−1)
-- ============================================================

/-- Инъективность степеней примитивного корня: из (↑b)^i = (↑b)^j
и i, j < p−1 следует i = j (порядок p−1 делит i−j по модулю p−1).
[копия conv_batch1.lean cb1_zmod_pow_inj, rc=0; аргумент 7 ≤ p не нужен] -/
theorem r3_zmod_pow_inj (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) {i j : ℕ} (hi : i < p - 1) (hj : j < p - 1)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    omega
  have hcong : i ≡ j [MOD p - 1] := by
    simpa [hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность остатков в < -форме (H3(б)): r_i = r_j и i, j < p−1 → i = j. -/
theorem r3_hinj_lt (p b : ℕ) [Fact p.Prime] (hord : orderOf (b : ZMod p) = p - 1)
    {i j : ℕ} (hi : i < p - 1) (hj : j < p - 1) (h : r3_r p b i = r3_r p b j) : i = j := by
  have hz0 : ((b ^ i % p : ℕ) : ZMod p) = ((b ^ j % p : ℕ) : ZMod p) := by
    exact congrArg (fun x : ℕ => (x : ZMod p)) (by simpa [r3_r] using h)
  have hz1 : ((b ^ i : ℕ) : ZMod p) = ((b ^ j : ℕ) : ZMod p) := by
    simpa [r3_zmod_mod_natCast] using hz0
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa using hz1
  exact r3_zmod_pow_inj p b hord hi hj hpow

/-- Set.InjOn-форма (для кардинальностей Finset): инъективна на range (p−1). -/
theorem r3_injOn (p b : ℕ) [Fact p.Prime] (hord : orderOf (b : ZMod p) = p - 1) :
    Set.InjOn (fun i : ℕ => r3_r p b i) (Finset.range (p - 1) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < p - 1 := by simpa using hi
  have hj' : j < p - 1 := by simpa using hj
  exact r3_hinj_lt p b hord hi' hj' h

/-- Сюръективность (H3(в)): всякий x ∈ Icc 1 (p−1) есть r_i для i < p−1.
Доказательство по мощности: образ S инъективного отображения range (p−1)
имеет card p−1 и лежит в Icc 1 (p−1), у которого card тоже p−1 ⟹ S = Icc. -/
theorem r3_surj_mem (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    ∀ x, x ∈ Finset.Icc 1 (p - 1) → ∃ i, i < p - 1 ∧ r3_r p b i = x := by
  classical
  intro x hx
  let S : Finset ℕ := (Finset.range (p - 1)).image (fun i : ℕ => r3_r p b i)
  have hSsub : S ⊆ Finset.Icc 1 (p - 1) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    exact r3_map_mem p b hcop a (Finset.mem_range.mp ha)
  have hcardS : S.card = p - 1 := by
    unfold S
    exact (Finset.card_image_of_injOn (r3_injOn p b hord)).trans (Finset.card_range (p - 1))
  have hcardI : (Finset.Icc 1 (p - 1)).card = p - 1 := by
    rw [Nat.card_Icc]
    omega
  have hEq : S = Finset.Icc 1 (p - 1) := by
    exact Finset.eq_of_subset_of_card_le hSsub (by rw [hcardI, hcardS])
  have hxS : x ∈ S := by
    simpa [hEq] using hx
  rw [Finset.mem_image] at hxS
  rcases hxS with ⟨a, ha, rfl⟩
  exact ⟨a, Finset.mem_range.mp ha, rfl⟩

/-- H3 целиком (в терминах модели s3_bijection): (а) образ в Icc,
(б) инъективность, (в) сюръективность. -/
theorem r3_bijection (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    s3_bijection p (r3_r p b) := by
  constructor
  · -- (а) r_i ∈ Icc 1 (p−1) для i < p−1
    intro i hi
    exact r3_map_mem p b hcop i hi
  · constructor
    · -- (б) инъективность
      intro i j hi hj h
      exact r3_hinj_lt p b hord hi hj h
    · -- (в) сюръективность
      intro x hx
      exact r3_surj_mem p b hcop hord x hx


-- ============================================================
-- §7. ФИНАЛ: СШИВКА — применяем s3_main с конкретными r3_r/r3_d и H1–H3
-- ============================================================

/-- ФИНАЛ ШАГА S3 (конкретика): X = Σ_i sgn(i)·d_i = E = Σ_x (x/p)·⌊b·x/p⌋
для остатков/цифр полного периода r_i = b^i mod p, d_i = (b·r_i)/p.
Гипотезы: p простое, p ≡ 3 (mod 4), b взаимно просто с p,
b — примитивный корень по модулю p (orderOf = p−1). -/
theorem r3_main (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    s3_X p (r3_d p b) = s3_E p b := by
  have hp : 0 < p := by
    exact lt_trans (by decide : 0 < 1) (Nat.Prime.one_lt (Fact.out : p.Prime))
  exact s3_main (p := p) (b := b) (d := r3_d p b) (r := r3_r p b)
    (r3_longdiv p b hp) (r3_z13 p b hp4 hord) (r3_bijection p b hcop hord)

end ConvS3Real