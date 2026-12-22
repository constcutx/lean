import Mathlib
import variance_th2

noncomputable section

open scoped BigOperators

namespace VarianceProbe7

-- kernel decide on quadraticChar values
example : (quadraticChar (ZMod 3) (2 : ZMod 3) : ℤ) = -1 := by decide

-- kernel decide on the integer character sum for p=37, b=3 (110 terms)
example :
    (∑ k ∈ (Finset.Icc 1 (37 * 3 - 1) : Finset ℕ),
        (quadraticChar (ZMod 37) (k : ZMod 37) * quadraticChar (ZMod 3) (k : ZMod 3))
          * (k : ℤ)) = -888 := by decide

end VarianceProbe7
