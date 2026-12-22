import Mathlib

example (i t : ℕ) (h : t < i - 1) : t + 2 ≤ i := by omega

example (i t : ℕ) (h : t < i - 1) : i - t ≠ 0 := by omega

example (i t : ℕ) (h : t < i - 1) : i - t ≠ 1 := by omega

example (i t : ℕ) (h : t + 2 ≤ i) : i - t ≠ 0 := by omega

example (i t : ℕ) (h : t + 2 ≤ i) : i - t ≠ 1 := by omega

example (i j : ℕ) (h : j + 2 ≤ i) : 2 ≤ i - j := by
  have h2j : 2 + j ≤ i := by omega
  exact Nat.le_sub_of_add_le h2j

#check @Nat.lt_sub_iff_add_lt
#check @Nat.sub_eq_zero_iff_le
#check @Nat.sub_eq_iff_eq_add
#check @ite_eq_left
#check @ite_eq_right

def sterneckTerm (p i t : ℕ) : ℤ := ((p ^ t : ℕ) : ℤ) * (3 : ℤ)

example (p i t : ℕ) : sterneckTerm p i t = ((p ^ t : ℕ) : ℤ) * 3 := by rw [sterneckTerm]

example (i j : ℕ) (hj : j + 2 ≤ i) : ∃ j' ≤ i, j' = j := ⟨j, by omega, rfl⟩
