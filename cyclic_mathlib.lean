import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.OrderOfElement

-- ============================================================
-- cyclic_mathlib.lean — теоремы с Mathlib (07.09)
-- Требует: lean_test с Mathlib (lake build Mathlib.NumberTheory.Fermat)
-- ============================================================

-- ТЕОРЕМА 25 (Ферма для 10): 10^(p-1) ≡ 1 (mod p)
theorem fermat10 {p : ℕ} [Fact p.Prime] (h10 : (10 : ZMod p) ≠ 0) :
    (10 : ZMod p) ^ (p - 1) = 1 := by
  exact ZMod.pow_card_sub_one_eq_one h10

-- СЛЕДСТВИЕ: ord_p(10) | p-1
theorem orderOf_10_dvd {p : ℕ} [Fact p.Prime] (h10 : (10 : ZMod p) ≠ 0) :
    orderOf (10 : ZMod p) ∣ p - 1 := by
  exact orderOf_dvd_of_pow_eq_one (fermat10 (p := p) h10)

-- ЛЕММА: (10/p) = 1 ⟺ 10 квадрат mod p
theorem legendre10_sq {p : ℕ} [Fact p.Prime] (h10nz : (10 : ZMod p) ≠ 0) :
    legendreSym p 10 = 1 ↔ IsSquare (10 : ZMod p) := by
  have h10z : ((10 : ℤ) : ZMod p) ≠ 0 := by
    simpa using h10nz
  simpa using (legendreSym.eq_one_iff (p := p) (a := 10) h10z)

-- ТЕОРЕМА I (12ll): d | (p-1)/ord ⟺ 10^((p-1)/d) = 1
theorem dvd_div_iff_sym {p d ord : ℕ} (hd : d ≠ 0)
    (h1 : ord ∣ p - 1) (h2 : d ∣ p - 1) :
    d ∣ (p - 1) / ord ↔ ord ∣ (p - 1) / d := by
  have hleft : d ∣ (p - 1) / ord ↔ ord * d ∣ p - 1 := by
    exact Nat.dvd_div_iff_mul_dvd h1
  have hright : ord ∣ (p - 1) / d ↔ d * ord ∣ p - 1 := by
    exact Nat.dvd_div_iff_mul_dvd h2
  constructor
  · intro hdvd
    rw [hleft] at hdvd
    rw [Nat.mul_comm ord d] at hdvd
    exact (hright).mpr hdvd
  · intro hordv
    rw [hright] at hordv
    rw [Nat.mul_comm d ord] at hordv
    exact (hleft).mpr hordv

theorem theorem_I {p d : ℕ} [Fact p.Prime] (h10 : (10 : ZMod p) ≠ 0)
    (hd : d ≠ 0) (h2 : d ∣ p - 1) :
    d ∣ (p - 1) / orderOf (10 : ZMod p) ↔ (10 : ZMod p) ^ ((p - 1) / d) = 1 := by
  have h1 : orderOf (10 : ZMod p) ∣ p - 1 := orderOf_10_dvd h10
  have hsym := dvd_div_iff_sym (p := p) (d := d) (ord := orderOf (10 : ZMod p)) hd h1 h2
  rw [hsym]
  exact orderOf_dvd_iff_pow_eq_one (x := (10 : ZMod p)) (n := (p - 1) / d)
