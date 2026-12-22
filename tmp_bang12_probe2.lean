import Mathlib
import zsigmondy_bang11

-- API probe 2 for component 12 (Ш5)

#check @Nat.totient_dvd_of_dvd
#check @Nat.dvd_totient
#check @Nat.lt_pow_self
#check @Finset.mul_prod_erase
#check @Finset.prod_erase
#check @Finset.prod_eq_mul_prod_sdiff_singleton
#check @Nat.totient_prime
#check @Nat.totient_pos
#check @eq_zero_of_zero_dvd
#check @dvd_pow_self
#check @Nat.Prime.odd_of_ne_two
#check @Nat.prime_dvd_prime_iff_eq
#check @Nat.le_of_dvd
#check @IsGreatest
#check @orderOf_dvd_iff_pow_eq_one
#check @Nat.mem_divisors
#check @Nat.divisors
#check @Nat.Prime.two_le
#check @Nat.Prime.not_dvd_one
#check @Even
#check @Nat.even_iff
#check @Nat.odd_iff

-- 1) totient divisibility
example {p n : ℕ} (hp : p.Prime) (h : p ∣ n) : (p - 1) ∣ n.totient := by
  rw [← Nat.totient_prime hp]
  exact Nat.totient_dvd_of_dvd h

-- 2) Nat.lt_pow_self usage
example (p : ℕ) (hp : p.Prime) : p ≤ 2 ^ (p - 1) := by
  calc p = p - 1 + 1 := by rw [Nat.sub_add_cancel hp.one_lt.le]
    _ ≤ 2 ^ (p - 1) := by
        rw [Nat.succ_le]
        exact Nat.lt_pow_self (by norm_num : 1 < 2)

-- 3) IsGreatest projections
example (s : Set ℕ) (a : ℕ) (h : IsGreatest s a) : a ∈ s := h.1
example (s : Set ℕ) (a : ℕ) (h : IsGreatest s a) : ∀ b ∈ s, b ≤ a := h.2

-- 4) padicValInt prime pow rewrite
example (p β : ℕ) [Fact p.Prime] : padicValInt p (((p : ℤ)) ^ β) = β := by
  rw [← Nat.cast_pow, padicValInt.of_nat, padicValNat.prime_pow]

-- 5) prime factors
example {p n : ℕ} (h : p ∈ n.primeFactors) : Nat.Prime p ∧ p ∣ n ∧ n ≠ 0 :=
  Nat.mem_primeFactors.mp h

-- 6) erase / prod manipulation
example (n : ℕ) (hn0 : n ≠ 0) (f : ℕ → ℤ) :
    f 1 * ∏ d ∈ n.divisors.erase 1, f d = ∏ d ∈ n.divisors, f d := by
  exact Finset.mul_prod_erase n.divisors f (Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩)

-- 7) ZMod 2: a = 1 from Odd a
example (a : ℤ) (ha : Odd a) : (a : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := ha
  rw [hk]
  push_cast
  norm_num

-- 8) orderOf_dvd_of_pow_eq_one and le
example (p k : ℕ) (a : ℤ) (hk0 : k ≠ 0) (hak : (a : ZMod p) ^ k = 1) :
    orderOf (a : ZMod p) ≤ k :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (orderOf_dvd_of_pow_eq_one hak)

-- 9) dvd_mul resolve
example (q p v d : ℕ) (hqp : Nat.Prime q) (hp : Nat.Prime p) (hne : q ≠ p)
    (h : q ∣ p ^ v * d) : q ∣ d := by
  have hqpow : ¬ q ∣ p ^ v := fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hd))
  exact (hqp.dvd_mul.mp h).resolve_left hqpow

-- 10) zify / pow chain for eq_two
example (a p n : ℕ) (ha : 2 ≤ a) (hle : 2 ≤ a - 1) (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    (2 : ℤ) ^ (p - 1) ≤ ((a : ℤ) - 1) ^ n.totient := by
  have h1 : (2 : ℤ) ^ (p - 1) ≤ ((a : ℤ) - 1) ^ (p - 1) := by
    apply pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2)
    omega
  have h2 : ((a : ℤ) - 1) ^ (p - 1) ≤ ((a : ℤ) - 1) ^ n.totient := by
    apply pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ (a : ℤ) - 1)
    rw [← Nat.totient_prime hp]
    exact Nat.le_of_dvd (Nat.totient_pos hn) (Nat.totient_dvd_of_dvd hpn)
  linarith

-- 11) int cast to ZMod and push_cast
example (a : ℤ) : (((a ^ 2 : ℤ)) : ZMod 2) = ((a : ℤ) : ZMod 2) ^ 2 := by
  push_cast
  rfl

-- 12) Odd of power
example (a : ℤ) (ha : Odd a) (m : ℕ) : Odd (a ^ m) := ha.pow

-- 13) Even destruct and m + m
example (n : ℕ) (h : Even n) : ∃ m, n = m * 2 := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by omega⟩

-- 14) ZMod 2 eval: x^2 = x lemma
example : ∀ x : ZMod 2, x ^ 2 = x := by
  intro x
  fin_cases x <;> rfl

-- 15) Even/odd pow two
example (v : ℕ) (h : 2 ^ v = 6) : False := by
  rcases Nat.even_or_odd v with hv | hv
  · obtain ⟨k, hk⟩ := hv
    rw [hk, pow_add, pow_mul] at h
    -- 2^v = 6 impossible
    omega
  · sorry
