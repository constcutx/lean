import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2
import zsigmondy_bang3

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

open ZsigmondyBang ZsigmondyBang2 ZsigmondyBang3

namespace ZsigmondyBang5Probe

-- ============================================================
-- A. ZMod 2 helpers
-- ============================================================

lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma zmod2_natCast_of_odd {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  have h : n % 2 = 1 % 2 := by
    rw [show 1 % 2 = 1 by norm_num]
    exact Nat.odd_iff.mp hn
  exact (ZMod.natCast_eq_natCast_iff n 1 2).mpr h

lemma odd_of_not_two_dvd {n : ℕ} (h : ¬ 2 ∣ n) : Odd n := by
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · exact absurd (Nat.dvd_of_mod_eq_zero hm) h
  · exact hm

lemma odd_of_zmod_two {n : ℕ} (h : (n : ZMod 2) = 1) : Odd n := by
  apply odd_of_not_two_dvd
  intro hd
  have h0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr hd
  rw [h] at h0
  exact one_ne_zero h0

-- ============================================================
-- A2. alternating sum identity (over Int) and its cast
-- ============================================================

theorem geom_alt_mul {y p : ℕ} (hpodd : Odd p) :
    (∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i)) * ((y : ℤ) + 1)
      = (y : ℤ) ^ p + 1 := by
  have h := geom_sum₂_mul (y : ℤ) (-1 : ℤ) p
  rw [show (y : ℤ) - (-1) = (y : ℤ) + 1 by ring] at h
  rw [h, Odd.neg_one_pow hpodd]
  ring

lemma alt_cast_int {y p T : ℕ} (hpodd : Odd p) (hT : (y + 1) * T = y ^ p + 1) :
    (T : ℤ) = ∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i) := by
  have hZ := geom_alt_mul (y := y) (p := p) hpodd
  have h1 : (T : ℤ) * ((y : ℤ) + 1) = (y : ℤ) ^ p + 1 := by
    have hTz : ((T * (y + 1) : ℕ) : ℤ) = (T : ℤ) * ((y : ℤ) + 1) := by push_cast; ring
    rw [← hTz, mul_comm T (y + 1), hT]
    push_cast
    ring
  have h2 : ((y : ℤ) + 1) ≠ 0 := by omega
  exact mul_right_cancel₀ h2 (h1.trans hZ.symm)

lemma alt_cast_zmod {y p T : ℕ} {R : Type*} [Ring R]
    (hZ : (T : ℤ) = ∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i)) :
    (T : R) = ∑ i ∈ Finset.range p, (y : R) ^ i * (-1 : R) ^ (p - 1 - i) := by
  calc (T : R) = ((T : ℤ) : R) := by simp
    _ = ((∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i) : ℤ) : R) := by rw [hZ]
    _ = ∑ i ∈ Finset.range p, (y : R) ^ i * (-1 : R) ^ (p - 1 - i) := by
        push_cast
        rfl

-- ============================================================
-- A3. T is odd - two cases
-- ============================================================

lemma zmod_two_eq_one_of_even {y p T : ℕ} (hp : p ≠ 0) (hy : Even y)
    (hT : (y + 1) * T = y ^ p + 1) : (T : ZMod 2) = 1 := by
  have hc : ((y + 1 : ℕ) : ZMod 2) * (T : ZMod 2) = ((y ^ p + 1 : ℕ) : ZMod 2) := by
    rw [← Nat.cast_mul, hT]
  have hy1 : ((y + 1 : ℕ) : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hy
    push_cast
    rw [zmod_two_add_self]
    ring
  have hyp : ((y ^ p : ℕ) : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := hy
    push_cast
    rw [zmod_two_add_self]
    exact zero_pow hp
  rw [hy1, Nat.cast_add, Nat.cast_one, hyp, zero_add] at hc
  simpa using hc

lemma zmod_two_eq_one_of_odd {y p T : ℕ} (hpodd : Odd p) (hy : Odd y)
    (hT : (y + 1) * T = y ^ p + 1) : (T : ZMod 2) = 1 := by
  have hZ := alt_cast_int (y := y) (p := p) (T := T) hpodd hT
  have hcast := alt_cast_zmod (y := y) (p := p) (T := T) (R := ZMod 2) hZ
  have hy1 : (y : ZMod 2) = 1 := zmod2_natCast_of_odd hy
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hcast]
  have hterm : ∀ i ∈ Finset.range p, (y : ZMod 2) ^ i * (-1 : ZMod 2) ^ (p - 1 - i) = 1 := by
    intro i _
    rw [hy1, hneg]
    simp
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact zmod2_natCast_of_odd hpodd

theorem alt_sum_odd {y p T : ℕ} (hpodd : Odd p) (hT : (y + 1) * T = y ^ p + 1) :
    Odd T := by
  apply odd_of_zmod_two
  rcases Nat.even_or_odd y with hy | hy
  · exact zmod_two_eq_one_of_even hpodd.pos.ne' hy hT
  · exact zmod_two_eq_one_of_odd hpodd hy hT

-- ============================================================
-- A4. T > 1 and lower bound
-- ============================================================

lemma one_lt_alt_sum {y p T : ℕ} (hy : 2 ≤ y) (hp : 1 < p)
    (hT : (y + 1) * T = y ^ p + 1) : 1 < T := by
  have hpow : y < y ^ p := by
    calc y = y ^ 1 := (pow_one y).symm
      _ < y ^ p := Nat.pow_lt_pow_right (by omega : 1 < y) hp
  have hmul : (y + 1) * 1 < (y + 1) * T := by
    rw [mul_one, hT]
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

lemma alt_sum_lower_bound {y p T : ℕ} (hy : 1 ≤ y) (hp : 2 ≤ p)
    (hT : (y + 1) * T = y ^ p + 1) : y ^ (p - 2) * (y - 1) ≤ T := by
  have hident : (y + 1) * (y ^ (p - 2) * (y - 1)) + y ^ (p - 2) = y ^ p := by
    have hsq : (y + 1) * (y - 1) + 1 = y ^ 2 := by
      cases y with
      | zero => omega
      | succ k => rw [Nat.succ_sub_one]; ring
    calc (y + 1) * (y ^ (p - 2) * (y - 1)) + y ^ (p - 2)
        = y ^ (p - 2) * ((y + 1) * (y - 1)) + y ^ (p - 2) * 1 := by ring
      _ = y ^ (p - 2) * ((y + 1) * (y - 1) + 1) := by ring
      _ = y ^ (p - 2) * y ^ 2 := by rw [hsq]
      _ = y ^ p := by
          rw [← pow_add]
          congr 1
          omega
  have hmul : (y + 1) * (y ^ (p - 2) * (y - 1)) < (y + 1) * T := by
    rw [hT]
    omega
  exact (Nat.lt_of_mul_lt_mul_left hmul).le

-- ============================================================
-- A5. numerical bounds
-- ============================================================

lemma two_pow_sub_two_gt {p : ℕ} (hp : 5 ≤ p) : p < 2 ^ (p - 2) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 * n < 2 * 2 ^ (n - 2) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
    have h3 : n + 1 ≤ 2 * n := by omega
    have h4 : 2 * 2 ^ (n - 2) = 2 ^ (n + 1 - 2) := by
      rw [show n + 1 - 2 = n - 1 by omega, show n - 1 = n - 2 + 1 by omega, pow_succ]
      ring
    omega

lemma prime_lt_alt_bound {y p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hy : 2 ≤ y)
    (hne : ¬ (y = 2 ∧ p = 3)) : p < y ^ (p - 2) * (y - 1) := by
  have hp3 : p = 3 ∨ 5 ≤ p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk
      have hp2' : 2 ≤ p := hp.two_le
      omega
    rcases (by omega : k = 1 ∨ 2 ≤ k) with h1 | h2
    · left; omega
    · right; omega
  rcases hp3 with rfl | hp5
  · -- p = 3
    have hy3 : 3 ≤ y := by
      have hyne : y ≠ 2 := by
        intro h
        exact hne ⟨h, rfl⟩
      omega
    have hgoal : 3 < y * (y - 1) := by
      have h2 : 2 ≤ y - 1 := by omega
      calc 3 < 3 * 2 := by norm_num
        _ ≤ y * (y - 1) := Nat.mul_le_mul hy3 h2
    rw [show (3 : ℕ) - 2 = 1 by norm_num, pow_one]
    exact hgoal
  · -- p ≥ 5
    have h2p := two_pow_sub_two_gt hp5
    have h1 : 2 ^ (p - 2) ≤ y ^ (p - 2) := Nat.pow_le_pow_left hy _
    have h2 : 1 ≤ y - 1 := by omega
    have h3 : 2 ^ (p - 2) ≤ y ^ (p - 2) * (y - 1) := by
      calc 2 ^ (p - 2) = 2 ^ (p - 2) * 1 := (mul_one _).symm
        _ ≤ y ^ (p - 2) * (y - 1) := Nat.mul_le_mul h1 h2
    omega

-- ============================================================
-- B. LTE for sums
-- ============================================================

theorem padicValNat_pow_add_one {p y : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (hpy : p ∣ y + 1) (hpny : ¬ p ∣ y) :
    padicValNat p (y ^ p + 1) = padicValNat p (y + 1) + 1 := by
  have h := padicValNat.pow_add_pow (p := p) (x := y) (y := 1) hpodd hpy hpny hpodd
  rw [one_pow, padicValNat.self (Fact.out (p := p.Prime)).one_lt] at h
  simpa using h

theorem padicValNat_pow_prime_pow_add_one {p a k : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (ha : 1 < a) (hpa : p ∣ a + 1) :
    padicValNat p (a ^ (p ^ k) + 1) = padicValNat p (a + 1) + k := by
  have hp := Fact.out (p := p.Prime)
  have hpna : ¬ p ∣ a := by
    intro h
    have h1 : p ∣ (a + 1) - a := Nat.dvd_sub hpa h
    rw [show a + 1 - a = 1 by omega] at h1
    exact hp.not_dvd_one h1
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ p ^ k := one_le_pow_of_one_le (by have := hp.two_le; omega)
    have hlt : 1 < a ^ (p ^ k) := by
      calc 1 < a := ha
        _ ≤ a ^ (p ^ k) := le_self_pow (by omega) (pow_pos hp.pos k).ne'
    have hpos : 0 < padicValNat p (a ^ (p ^ k) + 1) := by
      rw [ih]
      have h1 : 1 ≤ padicValNat p (a + 1) := by
        have hne1 : a + 1 ≠ 0 := by omega
        exact (padicValNat_dvd_iff_le (p := p) (a := a + 1) (n := 1) hne1).mp (by simpa using hpa)
      omega
    have hne : a ^ (p ^ k) + 1 ≠ 0 := by
      have hpos1 : 1 ≤ a ^ (p ^ k) := one_le_pow_of_one_le (by omega : 1 ≤ a)
      omega
    have hpy : p ∣ a ^ (p ^ k) + 1 := by
      simpa using (padicValNat_dvd_iff_le (p := p) (a := a ^ (p ^ k) + 1) (n := 1) hne).mpr hpos
    have hpny : ¬ p ∣ a ^ (p ^ k) := by
      intro h'
      have h2 : p ∣ (a ^ (p ^ k) + 1) - a ^ (p ^ k) := Nat.dvd_sub hpy h'
      rw [show a ^ (p ^ k) + 1 - a ^ (p ^ k) = 1 by omega] at h2
      exact hp.not_dvd_one h2
    have hstep := padicValNat_pow_add_one (p := p) (y := a ^ (p ^ k)) hpodd hpy hpny
    have hpow : a ^ (p ^ (k + 1)) + 1 = (a ^ (p ^ k)) ^ p + 1 := by
      rw [show p ^ (k + 1) = p ^ k * p by rw [pow_succ], pow_mul]
    rw [hpow, hstep, ih]
    omega

-- ============================================================
-- C. mod-l congruence
-- ============================================================

lemma alt_sum_modEq_prime {y p T ℓ : ℕ} (hpodd : Odd p)
    (hZ : (T : ℤ) = ∑ i ∈ Finset.range p, (y : ℤ) ^ i * (-1 : ℤ) ^ (p - 1 - i))
    (hy : (y : ZMod ℓ) = -1) : (T : ZMod ℓ) = (p : ZMod ℓ) := by
  have hcast := alt_cast_zmod (y := y) (p := p) (T := T) (R := ZMod ℓ) hZ
  rw [hcast]
  have hterm : ∀ i ∈ Finset.range p, (y : ZMod ℓ) ^ i * (-1 : ZMod ℓ) ^ (p - 1 - i) = 1 := by
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    rw [hy]
    have heven : Even (p - 1) := by
      obtain ⟨k, hk⟩ := hpodd
      exact ⟨k, by omega⟩
    have h1 : (-1 : ZMod ℓ) ^ i * (-1 : ZMod ℓ) ^ (p - 1 - i) = (-1 : ZMod ℓ) ^ (p - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, Even.neg_one_pow heven]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

-- ============================================================
-- D. order layer for n = 2 * p^j
-- ============================================================

theorem orderOf_eq_two_mul_prime_pow {a p j ℓ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 1 ≤ j) (hℓp : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hdiv : ℓ ∣ a ^ (p ^ j) + 1) (hndiv : ¬ ℓ ∣ a ^ (p ^ (j - 1)) + 1) :
    orderOf (a : ZMod ℓ) = 2 * p ^ j := by
  haveI : Fact ℓ.Prime := ⟨hℓp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hapj : (a : ZMod ℓ) ^ (p ^ j) = -1 := by
    have h0 : ((a ^ (p ^ j) + 1 : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff (a ^ (p ^ j) + 1) ℓ).mpr hdiv
    have h1 : (a : ZMod ℓ) ^ (p ^ j) + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_pow] using h0
    linear_combination h1
  have hne : (1 : ZMod ℓ) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod ℓ) = 0 := by
      have h4 : (1 : ZMod ℓ) + 1 = 0 := by linear_combination h
      calc (2 : ZMod ℓ) = 1 + 1 := by ring
        _ = 0 := h4
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact hℓp.ne_one h1
    · exact hℓ2 h1
  set D := orderOf (a : ZMod ℓ) with hD
  have hDdvd : D ∣ 2 * p ^ j := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [mul_comm 2 (p ^ j), pow_mul, hapj, neg_one_sq]
  have hDnotp : ¬ D ∣ p ^ j := by
    intro h
    have h1 : (a : ZMod ℓ) ^ (p ^ j) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hapj] at h1
    exact hne h1.symm
  have hDeven : Even D := by
    by_contra hnot
    have hodd : Odd D := Nat.not_even_iff_odd.mp hnot
    have hcop : D.Coprime 2 := Nat.coprime_two_right.mpr hodd
    have hd : D ∣ (p ^ j) * 2 := by rwa [mul_comm] at hDdvd
    exact hDnotp (hcop.dvd_of_dvd_mul_right hd)
  obtain ⟨d, hd⟩ := hDeven
  have hD2 : D = 2 * d := by omega
  have hdvd2 : 2 * d ∣ 2 * p ^ j := by rw [← hD2]; exact hDdvd
  have hdpow : d ∣ p ^ j := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd2
  obtain ⟨e, hej, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdpow
  have heq : e = j := by
    by_contra hne'
    have he_lt : e < j := by omega
    have hae1 : ((a : ZMod ℓ) ^ (p ^ e)) ^ 2 = 1 := by
      rw [← pow_mul]
      rw [show p ^ e * 2 = 2 * p ^ e by ring, ← hD2]
      exact pow_orderOf_eq_one _
    rw [pow_two] at hae1
    rcases mul_self_eq_one_iff.mp hae1 with h1 | h1
    · have hd_e : D ∣ p ^ e := orderOf_dvd_of_pow_eq_one h1
      rw [hD2] at hd_e
      have hpos : 0 < p ^ e := pow_pos hp.pos e
      have hle := Nat.le_of_dvd hpos hd_e
      have hp_le : p ^ e ≤ p ^ (j - 1) := Nat.pow_le_pow_right (by omega : 0 < p) (by omega)
      have hpow_pos : 1 < p ^ (j - 1) := by
        calc (1 : ℕ) < p := hp.one_lt
          _ ≤ p ^ (j - 1) := le_self_pow (by omega) (by omega)
      omega
    · have h2 : (a : ZMod ℓ) ^ (p ^ (j - 1)) = -1 := by
        rw [show p ^ (j - 1) = p ^ e * p ^ (j - 1 - e) by rw [← pow_add]; congr 1; omega]
        rw [pow_mul, h1]
        exact Odd.neg_one_pow (Odd.pow hpodd)
      have h3 : ℓ ∣ a ^ (p ^ (j - 1)) + 1 := by
        have h0 : ((a ^ (p ^ (j - 1)) + 1 : ℕ) : ZMod ℓ) = 0 := by
          push_cast
          rw [h2]
          ring
        exact (ZMod.natCast_eq_zero_iff (a ^ (p ^ (j - 1)) + 1) ℓ).mp h0
      exact hndiv h3
  rw [hD2, heq]

end ZsigmondyBang5Probe
