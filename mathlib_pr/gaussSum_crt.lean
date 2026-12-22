/-
Copyright (c) 2026 WMW contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WMW contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Multiplicativity of Gauss sums under the Chinese remainder theorem

For coprime natural numbers `m` and `n` the Chinese remainder theorem gives a ring
isomorphism `ZMod (m * n) ≃+* ZMod m × ZMod n`. Via the two projections, a pair of
multiplicative characters `χ₁ : MulChar (ZMod m) R'`, `χ₂ : MulChar (ZMod n) R'` and a
pair of additive characters `ψ₁ : AddChar (ZMod m) R'`, `ψ₂ : AddChar (ZMod n) R'` can be
combined into characters of `ZMod (m * n)`, and the corresponding Gauss sum is the
product of the Gauss sums of the factors:

`τ(χ₁ ⊗ χ₂, ψ₁ ⊗ ψ₂) = τ(χ₁, ψ₁) * τ(χ₂, ψ₂)`.

No additional assumption (such as quadraticity) on the characters is needed. This is the
classical CRT decomposition of Gauss sums.

## Main definitions

* `MulChar.compMonoidHom`: the pullback of a multiplicative character along a monoid
  homomorphism (`MulChar.ringHomComp` composes on the target, not on the domain).
* `ZMod.crtFst`, `ZMod.crtSnd`: the projections `ZMod (m * n) →+* ZMod m` and
  `ZMod (m * n) →+* ZMod n` induced by `ZMod.chineseRemainder`.
* `ZMod.crtStdAddChar`: the CRT product of the standard additive characters.

## Main results

* `gaussSum_crt`: the Gauss sum of a CRT product of characters is the product of the
  Gauss sums.
* `gaussSum_crt_stdAddChar`: the same for the standard additive characters, using that
  the CRT product of the standard additive characters of `ZMod m` and `ZMod n` is the
  standard additive character of `ZMod (m * n)` shifted by `m + n`.
* `MulChar.IsQuadratic.compMonoidHom`, `MulChar.IsQuadratic.mul`: quadraticity is
  preserved by pullback along a monoid homomorphism and by products.

## References

* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53,
  Section 3.1.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace MulChar

section CompMonoidHom

variable {R S : Type*} [CommMonoid R] [CommMonoid S]
variable {R' : Type*} [CommMonoidWithZero R']

/-- Pull back a multiplicative character along a monoid homomorphism: `compMonoidHom χ f`
is the multiplicative character sending a unit `x` to `χ (f x)` and a non-unit to `0`.
This is the domain-side analogue of `MulChar.ringHomComp`; it generalizes
`MulChar.domRestrict` (the case where `f` is the inclusion of a submonoid). -/
noncomputable def compMonoidHom (χ : MulChar S R') (f : R →* S) : MulChar R R' :=
  ofUnitHom (χ.toUnitHom.comp (Units.map f))

/-- The pullback of a multiplicative character along a monoid homomorphism, evaluated
on a unit: `compMonoidHom χ f x = χ (f x)`. -/
@[simp]
lemma compMonoidHom_apply_coe (χ : MulChar S R') (f : R →* S) (x : Rˣ) :
    χ.compMonoidHom f (x : R) = χ (f x) := by
  rw [compMonoidHom, ofUnitHom_coe, MonoidHom.comp_apply, coe_toUnitHom, Units.coe_map]

/-- `compMonoidHom` evaluated on a unit of the source: `χ.compMonoidHom f x = χ (f x)`. -/
lemma compMonoidHom_apply_of_isUnit (χ : MulChar S R') (f : R →* S) {x : R} (hx : IsUnit x) :
    χ.compMonoidHom f x = χ (f x) := by
  rw [← hx.unit_spec]
  exact compMonoidHom_apply_coe χ f hx.unit

/-- The pullback of a multiplicative character vanishes on non-units. -/
lemma compMonoidHom_apply_of_not_isUnit (χ : MulChar S R') (f : R →* S) {x : R}
    (hx : ¬ IsUnit x) : χ.compMonoidHom f x = 0 :=
  MulChar.map_nonunit _ hx

end CompMonoidHom

section IsQuadratic

variable {R S : Type*} [CommMonoid R] [CommMonoid S] {R' : Type*} [CommRing R']

/-- Pulling back a quadratic multiplicative character along a monoid homomorphism gives a
quadratic multiplicative character. -/
theorem IsQuadratic.compMonoidHom {χ : MulChar S R'} (hχ : χ.IsQuadratic) (f : R →* S) :
    (χ.compMonoidHom f).IsQuadratic := by
  classical
  intro x
  by_cases hx : IsUnit x
  · rw [compMonoidHom_apply_of_isUnit _ _ hx]
    exact hχ (f x)
  · rw [compMonoidHom_apply_of_not_isUnit _ _ hx]
    exact Or.inl rfl

/-- The product of two quadratic multiplicative characters is quadratic. -/
theorem IsQuadratic.mul {χ φ : MulChar R R'} (hχ : χ.IsQuadratic) (hφ : φ.IsQuadratic) :
    (χ * φ).IsQuadratic := by
  intro x
  rw [MulChar.coeToFun_mul, Pi.mul_apply]
  rcases hχ x with h | h | h <;> rcases hφ x with h' | h' | h' <;> rw [h, h'] <;> simp

end IsQuadratic

end MulChar

namespace ZMod

variable {m n : ℕ}

/-- The first projection of the Chinese remainder theorem, as a ring homomorphism
`ZMod (m * n) →+* ZMod m`. -/
def crtFst (h : m.Coprime n) : ZMod (m * n) →+* ZMod m :=
  (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom

/-- The second projection of the Chinese remainder theorem, as a ring homomorphism
`ZMod (m * n) →+* ZMod n`. -/
def crtSnd (h : m.Coprime n) : ZMod (m * n) →+* ZMod n :=
  (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom

/-- `crtFst` commutes with the casts of natural numbers. -/
lemma crtFst_natCast (h : m.Coprime n) (k : ℕ) :
    crtFst h ((k : ℕ) : ZMod (m * n)) = ((k : ℕ) : ZMod m) :=
  map_natCast (crtFst h) k

/-- `crtSnd` commutes with the casts of natural numbers. -/
lemma crtSnd_natCast (h : m.Coprime n) (k : ℕ) :
    crtSnd h ((k : ℕ) : ZMod (m * n)) = ((k : ℕ) : ZMod n) :=
  map_natCast (crtSnd h) k

end ZMod

/-- **Multiplicativity of Gauss sums under the Chinese remainder theorem.** For coprime
`m` and `n`, the Gauss sum on `ZMod (m * n)` of the characters obtained by pulling back
`χ₁, χ₂` and `ψ₁, ψ₂` along the two CRT projections equals the product of the Gauss sums
`τ(χ₁, ψ₁)` and `τ(χ₂, ψ₂)`. -/
theorem gaussSum_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    {R' : Type*} [CommRing R']
    (χ₁ : MulChar (ZMod m) R') (χ₂ : MulChar (ZMod n) R')
    (ψ₁ : AddChar (ZMod m) R') (ψ₂ : AddChar (ZMod n) R') :
    gaussSum (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
        χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom)
      (ψ₁.compAddMonoidHom (ZMod.crtFst h).toAddMonoidHom *
        ψ₂.compAddMonoidHom (ZMod.crtSnd h).toAddMonoidHom)
    = gaussSum χ₁ ψ₁ * gaussSum χ₂ ψ₂ := by
  classical
  let e := (ZMod.chineseRemainder h).toEquiv
  let F : ZMod (m * n) → R' := fun a =>
    (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
      χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom) a *
    (ψ₁.compAddMonoidHom (ZMod.crtFst h).toAddMonoidHom *
      ψ₂.compAddMonoidHom (ZMod.crtSnd h).toAddMonoidHom) a
  have hfst : ∀ x : ZMod m × ZMod n, ZMod.crtFst h (e.symm x) = x.1 := by
    intro x
    show RingHom.fst (ZMod m) (ZMod n) ((ZMod.chineseRemainder h) (e.symm x)) = x.1
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  have hsnd : ∀ x : ZMod m × ZMod n, ZMod.crtSnd h (e.symm x) = x.2 := by
    intro x
    show RingHom.snd (ZMod m) (ZMod n) ((ZMod.chineseRemainder h) (e.symm x)) = x.2
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  have hunit : ∀ x : ZMod m × ZMod n, IsUnit (e.symm x) ↔ IsUnit x := by
    intro x
    constructor
    · intro hx
      have h2 : IsUnit ((ZMod.chineseRemainder h) (e.symm x)) :=
        hx.map (ZMod.chineseRemainder h).toRingHom.toMonoidHom
      rwa [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x] at h2
    · intro hx
      exact hx.map (ZMod.chineseRemainder h).symm.toRingHom.toMonoidHom
  have hχ : ∀ x : ZMod m × ZMod n,
      (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
        χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom) (e.symm x)
        = χ₁ x.1 * χ₂ x.2 := by
    intro x
    rw [MulChar.coeToFun_mul, Pi.mul_apply]
    by_cases h1 : IsUnit x.1
    · by_cases h2 : IsUnit x.2
      · have hx : IsUnit x := Prod.isUnit_iff.mpr ⟨h1, h2⟩
        have hx' : IsUnit (e.symm x) := (hunit x).mpr hx
        rw [MulChar.compMonoidHom_apply_of_isUnit (χ := χ₁)
              (f := (ZMod.crtFst h).toMonoidHom) (x := e.symm x) hx',
          MulChar.compMonoidHom_apply_of_isUnit (χ := χ₂)
              (f := (ZMod.crtSnd h).toMonoidHom) (x := e.symm x) hx']
        change χ₁ (ZMod.crtFst h (e.symm x)) * χ₂ (ZMod.crtSnd h (e.symm x)) = χ₁ x.1 * χ₂ x.2
        rw [hfst x, hsnd x]
      · have hx : ¬ IsUnit x := fun hh => h2 (Prod.isUnit_iff.mp hh).2
        have hx' : ¬ IsUnit (e.symm x) := fun hh => hx ((hunit x).mp hh)
        rw [MulChar.compMonoidHom_apply_of_not_isUnit (χ := χ₁)
              (f := (ZMod.crtFst h).toMonoidHom) (x := e.symm x) hx']
        rw [MulChar.compMonoidHom_apply_of_not_isUnit (χ := χ₂)
              (f := (ZMod.crtSnd h).toMonoidHom) (x := e.symm x) hx']
        rw [MulChar.map_nonunit χ₂ h2]
        ring
    · have hx : ¬ IsUnit x := fun hh => h1 (Prod.isUnit_iff.mp hh).1
      have hx' : ¬ IsUnit (e.symm x) := fun hh => hx ((hunit x).mp hh)
      rw [MulChar.compMonoidHom_apply_of_not_isUnit (χ := χ₁)
            (f := (ZMod.crtFst h).toMonoidHom) (x := e.symm x) hx']
      rw [MulChar.map_nonunit χ₁ h1]
      ring
  have hψ : ∀ x : ZMod m × ZMod n,
      (ψ₁.compAddMonoidHom (ZMod.crtFst h).toAddMonoidHom *
        ψ₂.compAddMonoidHom (ZMod.crtSnd h).toAddMonoidHom) (e.symm x)
        = ψ₁ x.1 * ψ₂ x.2 := by
    intro x
    rw [AddChar.mul_apply, AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply]
    change ψ₁ (ZMod.crtFst h (e.symm x)) * ψ₂ (ZMod.crtSnd h (e.symm x)) = ψ₁ x.1 * ψ₂ x.2
    rw [hfst x, hsnd x]
  have hsum : (∑ a : ZMod (m * n), F a) = ∑ x : ZMod m × ZMod n, F (e.symm x) := by
    have h := Equiv.sum_comp e (fun x : ZMod m × ZMod n => F (e.symm x))
    simpa only [Equiv.symm_apply_apply] using h
  rw [gaussSum, gaussSum, gaussSum]
  change (∑ a : ZMod (m * n), F a) =
    (∑ i : ZMod m, χ₁ i * ψ₁ i) * (∑ j : ZMod n, χ₂ j * ψ₂ j)
  rw [hsum, Fintype.sum_prod_type]
  trans (∑ i : ZMod m, ∑ j : ZMod n, (χ₁ i * ψ₁ i) * (χ₂ j * ψ₂ j))
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    show (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
          χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom) (e.symm (i, j)) *
        (ψ₁.compAddMonoidHom (ZMod.crtFst h).toAddMonoidHom *
          ψ₂.compAddMonoidHom (ZMod.crtSnd h).toAddMonoidHom) (e.symm (i, j)) =
      (χ₁ i * ψ₁ i) * (χ₂ j * ψ₂ j)
    rw [hχ (i, j), hψ (i, j)]
    ring
  · exact (Finset.sum_mul_sum (s := Finset.univ) (t := Finset.univ)
      (f := fun i : ZMod m => χ₁ i * ψ₁ i)
      (g := fun j : ZMod n => χ₂ j * ψ₂ j)).symm

/-! ## The CRT product of the standard additive characters -/

namespace AddChar

/-- Two additive characters on `ZMod n` are equal if and only if they agree at `1`. -/
theorem zmod_char_eq_iff {n : ℕ} [NeZero n] {C : Type*} [CommMonoid C]
    (ψ φ : AddChar (ZMod n) C) : ψ = φ ↔ ψ 1 = φ 1 := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  ext a
  have ha : a = a.val • (1 : ZMod n) := by
    rw [nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_zmod_val a).symm
  rw [ha, map_nsmul_eq_pow, map_nsmul_eq_pow, h]

end AddChar

namespace Nat

/-- If `m` and `n` are coprime, then `m + n` is coprime to `m * n`. -/
lemma Coprime.add_mul {m n : ℕ} (h : m.Coprime n) : (m + n).Coprime (m * n) := by
  rw [Nat.coprime_mul_iff_right]
  exact ⟨Nat.coprime_self_add_left.mpr h.symm, Nat.coprime_add_self_left.mpr h⟩

end Nat

namespace ZMod

/-- The value of the standard additive character of `ZMod N` at `1`. -/
lemma stdAddChar_one (N : ℕ) [NeZero N] :
    (stdAddChar (N := N)) (1 : ZMod N) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) := by
  rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp,
    ZMod.stdAddChar_coe (N := N) (j := 1)]
  congr 1
  norm_num

/-- The CRT product `ψ_m ⊗ ψ_n` of the standard additive characters of `ZMod m` and
`ZMod n`, viewed as an additive character of `ZMod (m * n)`. -/
noncomputable def crtStdAddChar {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    AddChar (ZMod (m * n)) ℂ :=
  (stdAddChar (N := m)).compAddMonoidHom (crtFst h).toAddMonoidHom *
    (stdAddChar (N := n)).compAddMonoidHom (crtSnd h).toAddMonoidHom

/-- Auxiliary arithmetic of the exponents: `1 / m + 1 / n = (m + n) / (m * n)`. -/
private lemma exp_arith (m n : ℕ) [NeZero m] [NeZero n] :
    2 * (Real.pi : ℂ) * Complex.I / (m : ℂ) + 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) + (n : ℂ)) / ((m : ℂ) * (n : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  ring

/-- The CRT product of the standard additive characters is the standard additive
character of `ZMod (m * n)` shifted by `m + n` (since `1/m + 1/n = (m + n)/(m * n)`). -/
lemma crtStdAddChar_eq_mulShift {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    crtStdAddChar h = (stdAddChar (N := m * n)).mulShift
      ((ZMod.unitOfCoprime (m + n) h.add_mul : (ZMod (m * n))ˣ) :
        ZMod (m * n)) := by
  rw [AddChar.zmod_char_eq_iff]
  simp only [crtStdAddChar, AddChar.mul_apply, AddChar.compAddMonoidHom_apply,
    AddChar.mulShift_apply, mul_one]
  rw [show (crtFst h).toAddMonoidHom 1 = (1 : ZMod m) from map_one (crtFst h),
    show (crtSnd h).toAddMonoidHom 1 = (1 : ZMod n) from map_one (crtSnd h),
    stdAddChar_one m, stdAddChar_one n,
    ZMod.coe_unitOfCoprime (m + n) h.add_mul]
  rw [show ((m + n : ℕ) : ZMod (m * n)) = (((m + n : ℕ) : ℤ) : ZMod (m * n)) by simp]
  rw [ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  exact exp_arith m n

end ZMod

/-- **CRT multiplicativity of Gauss sums for the standard additive characters.** For
coprime `m` and `n`, writing `χ₁ ⊗ χ₂` for the product of the pullbacks of `χ₁` and
`χ₂` along the CRT projections,

`τ(χ₁ ⊗ χ₂, ζ_{mn}) = (χ₁ ⊗ χ₂)(m + n) * τ(χ₁, ζ_m) * τ(χ₂, ζ_n)`,

where `ζ_N` denotes the standard additive character of `ZMod N`. -/
theorem gaussSum_crt_stdAddChar {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (χ₁ : MulChar (ZMod m) ℂ) (χ₂ : MulChar (ZMod n) ℂ) :
    gaussSum (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
        χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom)
      (ZMod.stdAddChar (N := m * n)) =
    (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
        χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom)
      ((ZMod.unitOfCoprime (m + n) h.add_mul : (ZMod (m * n))ˣ) :
        ZMod (m * n)) *
      (gaussSum χ₁ (ZMod.stdAddChar (N := m)) *
        gaussSum χ₂ (ZMod.stdAddChar (N := n))) := by
  have hψ : ZMod.crtStdAddChar h = (ZMod.stdAddChar (N := m * n)).mulShift
      ((ZMod.unitOfCoprime (m + n) h.add_mul : (ZMod (m * n))ˣ) :
        ZMod (m * n)) :=
    ZMod.crtStdAddChar_eq_mulShift h
  have hcrt : gaussSum (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
        χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom) (ZMod.crtStdAddChar h) =
      gaussSum χ₁ (ZMod.stdAddChar (N := m)) *
        gaussSum χ₂ (ZMod.stdAddChar (N := n)) := by
    simpa [ZMod.crtStdAddChar] using
      gaussSum_crt h χ₁ χ₂ (ZMod.stdAddChar (N := m)) (ZMod.stdAddChar (N := n))
  have hmul := gaussSum_mulShift (χ₁.compMonoidHom (ZMod.crtFst h).toMonoidHom *
        χ₂.compMonoidHom (ZMod.crtSnd h).toMonoidHom)
      (ZMod.stdAddChar (N := m * n))
      (ZMod.unitOfCoprime (m + n) h.add_mul)
  rw [← hmul]
  congr 1
  rw [← hψ]
  exact hcrt
