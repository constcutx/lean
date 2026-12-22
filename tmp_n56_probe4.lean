import Mathlib

#check @Nat.Prime.two_le
#check @Nat.le_sub_of_add_le
#check @Nat.le_sub_iff_add_le
#check @Function.Embedding.coeFn_mk

example (i j : ℕ) (hj : j ≤ i - 2) : i - j ≠ 1 := by omega

example (i j : ℕ) (hj : j + 2 ≤ i) : i - j ≠ 1 := by omega

example (p i m j : ℕ) (h1 : ¬ p ^ i ∣ m) (h2 : ¬ p ^ (i - 1) ∣ m) (hj : j ≤ i - 2) :
    i - j ≠ 1 := by omega

example (p i m j : ℕ) (h1 : ¬ p ^ i ∣ m) (h2 : ¬ p ^ (i - 1) ∣ m) (hj : j ≤ i - 2) :
    2 ≤ i - j := by omega

example (i j : ℕ) (h : j ≤ i) : j + 1 ≤ i + 1 := by omega

example (p i : ℕ) (G : ℕ → ℤ) (hp : p.Prime) :
    (∑ x ∈ Finset.map (⟨fun x => p ^ x, fun a b h => Nat.pow_right_injective hp.two_le h⟩ :
        ℕ ↪ ℕ) (Finset.range (i + 1)), G (p ^ x)) =
      (∑ t ∈ Finset.range (i + 1), G (p ^ t)) := by
  rw [Finset.sum_map]
  change (∑ t ∈ Finset.range (i + 1), G (p ^ t)) =
    (∑ t ∈ Finset.range (i + 1), G (p ^ t))
  rfl

example (m a b : ℕ) (ha1 : a.gcd m * (a / a.gcd m) = a)
    (hb1 : b.gcd m * (b / b.gcd m) = b) :
    a * b = (a / a.gcd m) * (b / b.gcd m) * (a.gcd m * b.gcd m) := by
  calc a * b = (a.gcd m * (a / a.gcd m)) * (b.gcd m * (b / b.gcd m)) := by
        rw [ha1, hb1]
    _ = (a / a.gcd m) * (b / b.gcd m) * (a.gcd m * b.gcd m) := by ring
