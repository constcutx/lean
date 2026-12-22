import Mathlib
import variance_th2

noncomputable section

open scoped BigOperators

namespace VarianceProbe6

def G : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], 3 < p → p % 4 = 1 → orderOf (3 : ZMod p) = (p - 1) / 2 → p = p

-- variant A: tactic intro (does it skip the instance binder?)
example (h : G) : ∀ (p : ℕ) [Fact (Nat.Prime p)], 3 < p → p % 4 = 1 →
    orderOf (3 : ZMod p) = (p - 1) / 2 → p = p := by
  intro p hp3 hp4 hord
  exact h p hp3 hp4 hord

-- variant B: lambda binding the instance explicitly
example (h : G) : ∀ (p : ℕ) [Fact (Nat.Prime p)], 3 < p → p % 4 = 1 →
    orderOf (3 : ZMod p) = (p - 1) / 2 → p = p :=
  fun p hp3 hp4 hord => h p hp3 hp4 hord

end VarianceProbe6
