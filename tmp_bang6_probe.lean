import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2
import zsigmondy_bang3
import zsigmondy_bang4
import zsigmondy_bang5

namespace ProbeBang6

open ZsigmondyBang ZsigmondyBang2 ZsigmondyBang3 ZsigmondyBang4

#check @Nat.factorization_le_iff_dvd
#check @Nat.factorization_mul
#check @Nat.factorization_def
#check @padicValNat.mul
#check @padicValNat.eq_zero_of_not_dvd
#check @Nat.eight_dvd_sq_sub_one_of_odd
#check @Nat.dvd_prime_pow
#check @Nat.mul_dvd_mul_iff_left
#check @Nat.Coprime.dvd_of_dvd_mul_right
#check @ZMod.natCast_eq_zero_iff
#check @ZMod.natCast_eq_natCast_iff
#check @geom_sum_mul_of_one_le
#check @Nat.modEq_iff_dvd'
#check @ZsigmondyBang2.dvd_sub_one_of_orderOf_dvd
#check @orderOf_dvd_iff_pow_eq_one
#check @orderOf_dvd_of_pow_eq_one
#check @pow_eq_one_of_dvd_sub_one
#check @ZsigmondyBang4.padicValNat_pow_sub_one_of_dvd_sub_one
#check @ZsigmondyBang4.odd_geom_sum
#check @Nat.lt_two_pow_self

/-- Для нечётного `a` и чётного `m`: `8 ∣ a ^ m - 1`. -/
lemma pow_even_odd_sub_one_dvd_eight {a m : ℕ} (ha : Odd a) (hm : Even m) :
    8 ∣ a ^ m - 1 := by
  obtain ⟨t, rfl⟩ := hm
  rw [show a ^ (t + t) = (a ^ t) ^ 2 by rw [pow_add, pow_two]]
  exact Nat.eight_dvd_sq_sub_one_of_odd (k := a ^ t) (ha.pow : Odd (a ^ t))

/-- При `q ≥ 5`: `2 * q ≤ 4 ^ (q - 2)`. -/
lemma two_mul_le_pow_four_sub_two : ∀ q : ℕ, 5 ≤ q → 2 * q ≤ 4 ^ (q - 2) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have h1 : 4 ^ (q + 1 - 2) = 4 * 4 ^ (q - 2) := by
      rw [show q + 1 - 2 = q - 2 + 1 by omega, pow_succ]
      ring
    calc 2 * (q + 1) ≤ 4 * (2 * q) := by omega
      _ ≤ 4 * 4 ^ (q - 2) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (q + 1 - 2) := h1.symm

/-- Числовое ядро: `p * q ≤ a ^ (p ^ (k-1) * (p*q - q - p))` для различных
простых `p, q` (`q` нечётно, `k ≥ 2`, `a ≥ 2`), кроме `(a,p,q,k) = (2,2,3,2)`. -/
lemma pq_le_pow_of_prime_ne {a p q k : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hq2 : q ≠ 2) (hk : 2 ≤ k)
    (hexc : ¬ (a = 2 ∧ p = 2 ∧ q = 3 ∧ k = 2)) :
    p * q ≤ a ^ (p ^ (k - 1) * (p * q - q - p)) := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨j, hj⟩ := hqodd
    omega
  have hk1 : 1 ≤ k - 1 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    have hD : (2 : ℕ) ^ (k - 1) * (2 * q - q - 2) = 2 ^ (k - 1) * (q - 2) := by
      congr 1
      omega
    rw [hD]
    by_cases hq5 : q = 3
    · subst hq5
      have hD1 : 2 ^ (k - 1) * (3 - 2) = 2 ^ (k - 1) * 1 := by congr 1
      rw [hD1, mul_one]
      by_cases hk2 : k = 2
      · subst hk2
        have ha3 : 3 ≤ a := by
          by_contra h
          exact hexc ⟨by omega, rfl, rfl, rfl⟩
        calc 2 * 3 = 6 := by norm_num
          _ ≤ a ^ (2 : ℕ) := by nlinarith [sq_nonneg (a : ℤ)]
          _ = a ^ (2 ^ (2 - 1)) := by norm_num
      · have hk3 : 3 ≤ k := by omega
        have hpow4 : 4 ≤ 2 ^ (k - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 2 * 3 = 6 := by norm_num
          _ ≤ 16 := by norm_num
          _ = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) hpow4
          _ ≤ a ^ (2 ^ (k - 1)) := Nat.pow_le_pow_left ha _
    · have hq5' : 5 ≤ q := by
        obtain ⟨j, hj⟩ := hqodd
        omega
      have hD2 : 2 * (q - 2) ≤ 2 ^ (k - 1) * (q - 2) := by
        have : 2 ≤ 2 ^ (k - 1) := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hk1
        exact Nat.mul_le_mul_right _ this
      calc 2 * q ≤ 4 ^ (q - 2) := two_mul_le_pow_four_sub_two q hq5'
        _ = 2 ^ (2 * (q - 2)) := by
            rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 2 ^ (2 ^ (k - 1) * (q - 2)) := Nat.pow_le_pow_right (by norm_num) hD2
        _ ≤ a ^ (2 ^ (k - 1) * (q - 2)) := Nat.pow_le_pow_left ha _
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
      omega
    -- D ≥ p * q
    have h1 : 2 * q + p ≤ p * q := by
      have h2 : 3 * (q - 1) ≤ p * (q - 1) := Nat.mul_le_mul_right (q - 1) hp3
      have h3 : p * (q - 1) + p = p * q := by
        cases q with
        | zero => omega
        | succ k => rw [Nat.succ_sub_one, Nat.mul_succ]
      have h4 : 2 * q + p ≤ 3 * (q - 1) + p := by omega
      calc 2 * q + p ≤ 3 * (q - 1) + p := h4
        _ ≤ p * (q - 1) + p := by omega
        _ = p * q := h3
    have hd_ge : q ≤ p * q - q - p := by omega
    have hp_le : p ≤ p ^ (k - 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos hk1
    have hD3 : p * q ≤ p ^ (k - 1) * (p * q - q - p) := by
      calc p * q ≤ p * (p * q - q - p) := Nat.mul_le_mul_left p hd_ge
        _ ≤ p ^ (k - 1) * (p * q - q - p) := Nat.mul_le_mul_right _ hp_le
    calc p * q ≤ 2 ^ (p * q) := le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (p ^ (k - 1) * (p * q - q - p)) := Nat.pow_le_pow_right (by norm_num) hD3
      _ ≤ a ^ (p ^ (k - 1) * (p * q - q - p)) := Nat.pow_le_pow_left ha _

/-- Классификация: если `q ∣ e`, `e ∣ p ^ k * q` и `e ∤ p ^ (k-1) * q`, то `e = p ^ k * q`. -/
lemma eq_prime_pow_mul_of_dvd_prime_pow_mul {e p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : 1 ≤ k) (h1 : e ∣ p ^ k * q) (hqe : q ∣ e) (h2 : ¬ e ∣ p ^ (k - 1) * q) :
    e = p ^ k * q := by
  obtain ⟨f, rfl⟩ := hqe
  have hf : f ∣ p ^ k := by
    have h := h1
    rw [mul_comm (p ^ k) q] at h
    exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h
  obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hf
  have hik' : i = k := by
    by_contra hne
    have hi_le : i ≤ k - 1 := by omega
    have hpq : q * p ^ i ∣ p ^ (k - 1) * q := by
      rw [mul_comm (p ^ (k - 1)) q]
      exact Nat.mul_dvd_mul (dvd_refl q) (Nat.pow_dvd_pow p hi_le)
    exact h2 hpq
  subst hik'
  ring

/-- Мини-тест факторизационного перехода: из `A * U = B` и `v_t(A) = 0` следует
равенство кратностей `t` в `U` и `B`. -/
example {U A B t : ℕ} (hW : A * U = B) (hA : A ≠ 0) (hU0 : U ≠ 0)
    (hAt : A.factorization t = 0) : U.factorization t = B.factorization t := by
  have hfac1 := Nat.factorization_mul hA hU0
  rw [hW] at hfac1
  have hpt : B.factorization t = A.factorization t + U.factorization t := by
    rw [hfac1, Finsupp.add_apply]
  omega

/-- Мини-тест перевода LTE в факторизации. -/
example {t q y : ℕ} (ht : t.Prime) (hq : q.Prime)
    (hLTE : padicValNat t (y ^ q - 1) = padicValNat t (y - 1) + padicValNat t q) :
    (y ^ q - 1).factorization t = (y - 1).factorization t + q.factorization t := by
  rw [Nat.factorization_def (y ^ q - 1) ht, Nat.factorization_def (y - 1) ht,
    Nat.factorization_def q ht, hLTE]

end ProbeBang6
