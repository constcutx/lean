import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2

open ZsigmondyBang

namespace ZsigmondyBang3Probe

-- 1. geometric sum over {0,1}
example (x : ℕ) : (∑ i ∈ ({0, 1} : Finset ℕ), x ^ i) = x + 1 := by
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

-- 2. estimate x + 1 <= sum
example (x n : ℕ) (hn : 2 ≤ n) : x + 1 ≤ ∑ i ∈ Finset.range n, x ^ i := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => x ^ i) hsub
    (fun i _ _ => Nat.zero_le (x ^ i))
  have hpair : (∑ i ∈ ({0, 1} : Finset ℕ), x ^ i) = x + 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [hpair] at hle
  exact hle

-- 3a. positivity of a^n - 1
example (a n : ℕ) (ha : 2 ≤ a) (hn : 1 ≤ n) : 0 < a ^ n - 1 := by
  have h2 : 2 ≤ a ^ n := by
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega : 0 < a) hn
  omega

-- 3b. strict monotonicity of a^n - 1
example (a m n : ℕ) (ha : 2 ≤ a) (hmn : m < n) : a ^ m - 1 < a ^ n - 1 := by
  have h1 : 1 ≤ a ^ m := one_le_pow_of_one_le (by omega)
  have h : a ^ m < a ^ n := Nat.pow_lt_pow_right (by omega : 1 < a) hmn
  omega

-- 4. LTE single step (y = 1)
example {p x : ℕ} [Fact p.Prime] (hp1 : Odd p) (hx : 1 < x) (hpx : p ∣ x - 1)
    (hpnx : ¬ p ∣ x) : padicValNat p (x ^ p - 1) = padicValNat p (x - 1) + 1 := by
  have hp := Fact.out (p := p.Prime)
  have h := padicValNat.pow_sub_pow (p := p) (x := x) (y := 1) hp1 hx hpx hpnx
    (n := p) hp.ne_zero
  rw [padicValNat.self hp.one_lt] at h
  simpa using h

-- 5. dvd_prime_pow
example {p i m : ℕ} (hp : p.Prime) (h : i ∣ p ^ m) : ∃ k ≤ m, i = p ^ k :=
  (Nat.dvd_prime_pow hp).mp h

-- 6. eq_two_or_odd'
example {p : ℕ} (hp : p.Prime) : p = 2 ∨ Odd p := hp.eq_two_or_odd'

-- 7. norm_num prime checks
example : Nat.Prime 757 := by norm_num
example : Nat.Prime 601 := by norm_num
example : Nat.Prime 2593 := by norm_num
example : Nat.Prime 727 := by norm_num
example : Nat.Prime 109 := by norm_num
example : Nat.Prime 262657 := by norm_num

-- 8. divisibility norm_num + padicValNat via dvd_iff_le
example : 3 ^ 3 ∣ (4 ^ 9 - 1 : ℕ) := by norm_num
example : ¬ 3 ^ 4 ∣ (4 ^ 9 - 1 : ℕ) := by norm_num
example : padicValNat 3 (4 ^ 9 - 1) = 3 := by
  have h1 : 3 ^ 3 ∣ (4 ^ 9 - 1 : ℕ) := by norm_num
  have h2 : ¬ 3 ^ 4 ∣ (4 ^ 9 - 1 : ℕ) := by norm_num
  have hne : (4 ^ 9 - 1 : ℕ) ≠ 0 := by norm_num
  have h3 : 3 ≤ padicValNat 3 (4 ^ 9 - 1) := (padicValNat_dvd_iff_le hne).mp h1
  have h4 : ¬ 4 ≤ padicValNat 3 (4 ^ 9 - 1) :=
    fun h => h2 ((padicValNat_dvd_iff_le hne).mpr h)
  omega

-- 9. padicValNat.prime_pow
example {p n : ℕ} [Fact p.Prime] : padicValNat p (p ^ n) = n := padicValNat.prime_pow n

-- 10. le_self_pow / one_lt_pow names
example (a n : ℕ) (ha : 1 ≤ a) (hn : n ≠ 0) : a ≤ a ^ n := le_self_pow ha hn
example (a n : ℕ) (ha : 1 < a) (hn : n ≠ 0) : 1 < a ^ n := one_lt_pow' ha hn

-- 11. order bridge pieces from pilot
example {a n q : ℕ} (ha : 1 ≤ a) (h : q ∣ a ^ n - 1) :
    orderOf (a : ZMod q) ∣ n :=
  orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_dvd_sub_one ha h)

-- 12. hxpow style variants
example (a p k : ℕ) (hk : 1 ≤ k) : (a ^ (p ^ (k - 1))) ^ p = a ^ (p ^ k) := by
  rw [← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega]

example (a p k : ℕ) (hk : 1 ≤ k) : (a ^ (p ^ (k - 1))) ^ p = a ^ (p ^ k) := by
  have hexp : p ^ (k - 1) * p = p ^ k := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  rw [← pow_mul, hexp]

example (a p k : ℕ) (hk : 1 ≤ k) : (a ^ (p ^ (k - 1))) ^ p = a ^ (p ^ k) := by
  have hexp : p ^ (k - 1) * p = p ^ k := by
    calc p ^ (k - 1) * p = p ^ (k - 1) * p ^ 1 := by rw [pow_one]
      _ = p ^ (k - 1 + 1) := by rw [← pow_add]
      _ = p ^ k := by congr 1; omega
  rw [← pow_mul, hexp]

end ZsigmondyBang3Probe
