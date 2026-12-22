import Mathlib

example (i j : ℕ) (hcon : ¬ j + 2 ≤ i) (hjle : j ≤ i) : i - 1 ≤ j := by omega

example (i j : ℕ) (h : i ≤ j + 1) : i - 1 ≤ j := by omega

example (i j : ℕ) (h : ¬ j + 2 ≤ i) : i ≤ j + 1 := by omega

example (i j : ℕ) (h : j + 2 ≤ i) : j ≤ i := by omega

example (i : ℕ) (hi : 1 ≤ i) (hne : i ≠ 1) : 2 ≤ i := by omega

example (i j : ℕ) (h : 2 ≤ i - j) : i - j ≠ 1 := by omega

example (i j : ℕ) (h : j + 2 ≤ i) : 2 ≤ i - j := by omega

#check @Nat.sub_le_iff_le_add
#check @Nat.sub_le_iff_le_add'
#check @one_lt_two

example (p k : ℕ) (hp : p.Prime) (F : ℕ → ℤ) :
    (∑ d ∈ (p ^ k).divisors, F d) = ∑ t ∈ Finset.range (k + 1), F (p ^ t) := by
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
