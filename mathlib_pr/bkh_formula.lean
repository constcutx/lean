/-
Copyright (c) 2026 WMW contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WMW contributors
-/
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import dedekind_start

/-!
# The Barkan–Hickerson–Knuth formula

For coprime naturals `0 < a < b`, the Barkan–Hickerson–Knuth formula (1977) expresses the
Dedekind sum `s(a, b)` through the continued fraction expansion `a / b = [0; a₁, …, aₙ]`
(with `n` odd) and the inverse `a*` of `a` modulo `b`:

`12 * s(a, b) = T(a, b) + (a + a*) / b - 3`,

where `T(a, b) = a₁ - a₂ + a₃ - ⋯ + aₙ` is the alternating sum of the partial quotients
(taken with `n` odd).

## Main definitions

* `BKH.dsum`: the Dedekind sum on natural arguments (from PR-II).
* `BKH.cfDigits`: the partial quotients of `a / b` (Euclidean algorithm).
* `BKH.altSum`, `BKH.Tcf`: the alternating sum `T(a, b)` with the odd-length convention.
* `BKH.invMod`: the inverse `a*` of `a` modulo `b`.
* `BKH.bkhRHS`, `BKH.BHKClaim`: the right hand side and the statement of the formula.

## Main results

* `BKH.Tcf_rec`: `T(a, b) + T(b % a, a) = b / a + 2` (Euclidean recursion).
* `BKH.invMod_rec`: `a * a*_b + b * (b % a)*_a = a * b + 1` (Euclidean recursion).
* `BKH.dsum_step`: `12 * s(a, b) = -12 * s(b % a, a) - 3 + (a ^ 2 + b ^ 2 + 1) / (a * b)`.
* `BKH.BHKClaim_all`: the Barkan–Hickerson–Knuth formula for all `0 < a < b` with
  `Nat.Coprime a b`.
* `BKH.BHK_explicit`, `BKH.BHK_explicit_div`: the formula in unfolded and divided forms.

## References

* Ph. Barkan, C. R. Acad. Sci. Paris 284 (1977), A923–A926.
* D. Hickerson, J. reine angew. Math. 290 (1977), 113–116.
* D. E. Knuth, Acta Arith. 33 (1977), 297–325.
* K. Girstmair, arXiv:1501.00655 (2015) — a modern application and statement of the
  formula (with the odd-length convention used here).

## Implementation notes

The convention on the continued fraction expansion is essential: the alternating sum
`T(a, b)` must be taken in odd length (`T_odd = T_canon + 2` for the canonical
even-length expansion), see `Tcf`.

This file is the PR-III draft of the mathlib port, see `ath/docs/PR_BKH_PREP.md` and
`ath/docs/PR3_SUBMISSION.md`. It deliberately depends on `dedekind_start` (PR-II),
which provides the Dedekind sum and its reciprocity law. **PR-III must only be opened
after PR-II has been merged.** The mathlib imports above are already the planned final
set: the two `RingTheory` modules provide `Int.isCoprime_iff_nat_coprime` and
`IsCoprime.mul_dvd`, and the tactics cover `field_simp`, `linear_combination`,
`linarith`/`nlinarith`, `norm_num`, `push_cast`/`exact_mod_cast`, `omega` and `ring`.
After PR-II merges, replace the last import by the corresponding
`Mathlib.NumberTheory.DedekindSum.*` modules, rename `DedekindStart.dedekindSum*` to
`DedekindSum.dedekindSum*` and switch the file to the `module` / `public import` style
(not possible while `dedekind_start` is not a module).

Possible follow-ups (to be settled in the upstream discussion):

* `invMod` could be expressed through the inverse in `ZMod b` instead of `Nat.gcdA`;
* a bridge from `cfDigits` to the mathlib continued fractions API
  (`GenContFract.of`, `IntFractPair.stream`) can be added on top of the current
  Euclidean recursion;
* `dsum` is a thin ℕ-argument wrapper around the PR-II definition.
-/

namespace BKH

/-! ## Dedekind sums (from PR-II) -/

/-- The Dedekind sum `s(a, b)` on natural arguments. In this draft it is a thin wrapper
around `DedekindStart.dedekindSum`, the object of PR-II; after that PR is merged this is
the corresponding mathlib definition. -/
def dsum (a b : ℕ) : ℚ := DedekindStart.dedekindSum (a : ℤ) (b : ℤ)

/-- `s(1, b) = (b - 1) * (b - 2) / (12 * b)` (from PR-II; the lemma is
`DedekindSum.dedekindSum_one_left` in the current PR-II draft). -/
theorem dsum_one (b : ℕ) :
    dsum 1 b = ((b : ℚ) - 1) * ((b : ℚ) - 2) / (12 * (b : ℚ)) := by
  rw [dsum, Nat.cast_one]
  exact DedekindStart.dedekindSum_basic b

/-! ## Continued fraction digits and the alternating sum `T` -/

/-- The partial quotients of the continued fraction of `a / b`, computed by the
Euclidean algorithm: `cfDigits 0 b = []` and
`cfDigits (a + 1) b = b / (a + 1) :: cfDigits (b % (a + 1)) (a + 1)`. -/
def cfDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | a + 1, b => b / (a + 1) :: cfDigits (b % (a + 1)) (a + 1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt _ (by omega)

/-- Auxiliary alternating sum of a list of naturals:
`altSumAux true [d₁, …, dₙ] = d₁ - d₂ + d₃ - …` (first sign `+`). -/
def altSumAux : Bool → List ℕ → ℤ
  | _, [] => 0
  | true, x :: xs => (x : ℤ) + altSumAux false xs
  | false, x :: xs => -(x : ℤ) + altSumAux true xs

/-- `altSum l = Σ_j (-1)^{j-1} l_j` (first sign `+`). -/
def altSum (l : List ℕ) : ℤ := altSumAux true l

/-- `T(a, b)`: the alternating sum of the partial quotients of `a / b`, in the **odd**
length convention of the Barkan–Hickerson–Knuth formula. If the canonical list of
`cfDigits a b` has even length, the last digit is split (`aₙ ↦ aₙ - 1, 1`), which
increases the alternating sum by `2`; hence the correction term `+ 2` below. -/
def Tcf (a b : ℕ) : ℤ :=
  let l := cfDigits a b
  if l.length % 2 = 1 then altSum l else altSum l + 2

/-! ## The inverse `a*` of `a` modulo `b` -/

/-- `invMod a b = a*` — the least nonnegative inverse of `a` modulo `b`, computed from
the Bézout coefficient `Nat.gcdA`. For `Nat.Coprime a b` it lies in `(0, b)`,
see `invMod_spec`. -/
def invMod (a b : ℕ) : ℤ := a.gcdA b % (b : ℤ)

/-! ## The statement of the formula -/

/-- The right hand side of the Barkan–Hickerson–Knuth formula:
`T(a, b) + (a + a*) / b - 3`. -/
def bkhRHS (a b : ℕ) : ℚ :=
  (Tcf a b : ℚ) + ((((a : ℤ) + invMod a b) : ℤ) : ℚ) / (b : ℚ) - 3

/-- The Barkan–Hickerson–Knuth formula: `12 * s(a, b) = T(a, b) + (a + a*) / b - 3`
for `0 < a < b` with `Nat.Coprime a b`; see `BHKClaim_all`. -/
def BHKClaim (a b : ℕ) : Prop := 12 * dsum a b = bkhRHS a b

/-! ## Base case `a = 1` -/

/-- `T(1, b) = b`: the expansion `1 / b = [b]` has a single (odd-length) partial
quotient. -/
theorem Tcf_one (b : ℕ) : Tcf 1 b = (b : ℤ) := by
  have h : cfDigits 1 b = [b] := by simp [cfDigits, Nat.mod_one]
  simp [Tcf, h, altSum, altSumAux]

/-- The formula for `a = 1` (then `a* = 1`): `12 * s(1, b) = b + 2 / b - 3`. -/
theorem BHK_one (b : ℕ) (hb : 1 ≤ b) :
    12 * dsum 1 b = (Tcf 1 b : ℚ) + (((1 : ℤ) + 1 : ℤ) : ℚ) / (b : ℚ) - 3 := by
  have hT : Tcf 1 b = (b : ℤ) := Tcf_one b
  rw [dsum_one b, hT]
  push_cast
  have hb0 : ((b : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 by omega)
  field_simp [hb0]
  ring

/-! ## Recursion of the continued fraction digits -/

/-- Main recursion of the digits along the Euclidean step:
`cfDigits a b = b / a :: cfDigits (b % a) a` for `0 < a`. -/
lemma cfDigits_eq_cons (a b : ℕ) (ha : 0 < a) :
    cfDigits a b = b / a :: cfDigits (b % a) a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [cfDigits]

/-! ## Recursion of `T` -/

/-- Sign inversion when the starting position is flipped:
`altSumAux b l = -altSumAux (!b) l`. -/
lemma altSumAux_neg (b : Bool) (l : List ℕ) : altSumAux b l = -altSumAux (!b) l := by
  induction l generalizing b with
  | nil => cases b <;> simp [altSumAux]
  | cons x xs ih =>
      cases b
      · have h : altSumAux false xs = -altSumAux true xs := by simpa using ih false
        simp only [Bool.not_false, altSumAux, h]
        ring
      · have h : altSumAux true xs = -altSumAux false xs := by simpa using ih true
        simp only [Bool.not_true, altSumAux, h]
        ring

/-- Recursion of the alternating sum on the head:
`altSum (x :: xs) = x - altSum xs`. -/
lemma altSum_cons (x : ℕ) (xs : List ℕ) : altSum (x :: xs) = (x : ℤ) - altSum xs := by
  have h : altSumAux false xs = -altSumAux true xs := by simpa using altSumAux_neg false xs
  unfold altSum
  simp only [altSumAux, h]
  ring

/-- `T` as a function of the list of digits (a twin of `Tcf`, convenient for the
recursion). -/
def TcfL (l : List ℕ) : ℤ := if l.length % 2 = 1 then altSum l else altSum l + 2

/-- `Tcf a b` is `TcfL` applied to the digit list `cfDigits a b` (definitional). -/
lemma Tcf_eq_TcfL (a b : ℕ) : Tcf a b = TcfL (cfDigits a b) := rfl

/-- Recursion of `TcfL` on the head of the list: `TcfL (q :: L) + TcfL L = q + 2`
(in particular `TcfL (q :: L) = q + 2 - TcfL L`). -/
lemma TcfL_cons (q : ℕ) (L : List ℕ) : TcfL (q :: L) + TcfL L = (q : ℤ) + 2 := by
  have hlen : (q :: L).length % 2 = (L.length % 2 + 1) % 2 := by
    rw [List.length_cons, Nat.add_mod]
  unfold TcfL
  rw [hlen]
  rcases Nat.mod_two_eq_zero_or_one L.length with h | h
  · rw [h]
    norm_num
    rw [altSum_cons]
    ring
  · rw [h]
    norm_num
    rw [altSum_cons]
    ring

/-- **Recursion of `T`**: `T(a, b) + T(b % a, a) = b / a + 2` for `0 < a` (any `b`). -/
lemma Tcf_rec (a b : ℕ) (ha : 0 < a) :
    Tcf a b + Tcf (b % a) a = ((b / a : ℕ) : ℤ) + 2 := by
  have hdig := cfDigits_eq_cons a b ha
  have h1 : Tcf a b = TcfL (b / a :: cfDigits (b % a) a) := by rw [Tcf_eq_TcfL, hdig]
  have h2 : Tcf (b % a) a = TcfL (cfDigits (b % a) a) := Tcf_eq_TcfL _ _
  rw [h1, h2]
  exact TcfL_cons _ _

/-! ## The inverse `a*` and its Euclidean recursion -/

/-- `b` does not divide `invMod a b` when `gcd(a, b) = 1` and `b ≥ 2`: otherwise
`1 = a * gcdA + b * gcdB` implies `b ∣ 1`. -/
lemma invMod_ne_zero (a b : ℕ) (hcop : Nat.Coprime a b) (hb : 2 ≤ b) :
    invMod a b ≠ 0 := by
  intro h0
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hg : (1 : ℤ) = (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have hdvd : (b : ℤ) ∣ a.gcdA b := Int.dvd_of_emod_eq_zero h0
  have hb1 : (b : ℤ) ∣ 1 := by
    rw [hg]
    exact dvd_add (dvd_mul_of_dvd_right hdvd (a : ℤ)) (dvd_mul_right (b : ℤ) (a.gcdB b))
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) hb1
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  omega

/-- Specification of `invMod`: `b ∣ a * a* - 1` when `gcd(a, b) = 1`. -/
lemma invMod_dvd (a b : ℕ) (hcop : Nat.Coprime a b) :
    (b : ℤ) ∣ (a : ℤ) * invMod a b - 1 := by
  have hg : (1 : ℤ) = (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have h1 : (b : ℤ) ∣ (a : ℤ) * a.gcdA b - 1 := ⟨-(a.gcdB b), by linarith [hg]⟩
  have hdec : a.gcdA b = (b : ℤ) * (a.gcdA b / (b : ℤ)) + a.gcdA b % (b : ℤ) := by
    linarith [Int.mul_ediv_add_emod (a.gcdA b) (b : ℤ)]
  have h2 : (b : ℤ) ∣ (a : ℤ) * a.gcdA b - (a : ℤ) * (a.gcdA b % (b : ℤ)) := by
    have hsub : (b : ℤ) ∣ a.gcdA b - a.gcdA b % (b : ℤ) :=
      ⟨a.gcdA b / (b : ℤ), by linarith [hdec]⟩
    have := dvd_mul_of_dvd_right hsub (a : ℤ)
    simpa [mul_sub] using this
  have h3 : (b : ℤ) ∣ (a : ℤ) * (a.gcdA b % (b : ℤ)) - 1 := by
    have := Int.dvd_sub h1 h2
    have he : ((a : ℤ) * a.gcdA b - 1)
        - ((a : ℤ) * a.gcdA b - (a : ℤ) * (a.gcdA b % (b : ℤ)))
        = (a : ℤ) * (a.gcdA b % (b : ℤ)) - 1 := by ring
    rwa [he] at this
  exact h3

/-- Full specification of `invMod`: `0 < a* < b` and `b ∣ a * a* - 1`. -/
lemma invMod_spec (a b : ℕ) (hcop : Nat.Coprime a b) (hb : 2 ≤ b) :
    0 < invMod a b ∧ invMod a b < (b : ℤ) ∧ (b : ℤ) ∣ (a : ℤ) * invMod a b - 1 := by
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  exact ⟨lt_of_le_of_ne (Int.emod_nonneg _ (ne_of_gt hbI))
      (Ne.symm (invMod_ne_zero a b hcop hb)),
    Int.emod_lt_of_pos _ hbI, invMod_dvd a b hcop⟩

/-- `invMod 1 b = 1` for `b ≥ 2` (the base case of the induction for `BHKClaim_all`). -/
lemma invMod_one (b : ℕ) (hb : 2 ≤ b) : invMod 1 b = 1 := by
  have hcop : Nat.Coprime 1 b := Nat.coprime_one_left b
  obtain ⟨hpos, hlt, hspec⟩ := invMod_spec 1 b hcop hb
  have hdvd : (b : ℤ) ∣ (1 : ℤ) * invMod 1 b - 1 := hspec
  have hdvd' : (b : ℤ) ∣ invMod 1 b - 1 := by simpa using hdvd
  obtain ⟨k, hk⟩ := hdvd'
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hlow : (0 : ℤ) ≤ invMod 1 b - 1 := by omega
  have hhigh : invMod 1 b - 1 < (b : ℤ) := by omega
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hneg | hz | hpos'
    · nlinarith [hk, hlow, hbI, hneg]
    · exact hz
    · nlinarith [hk, hhigh, hbI, hpos']
  rw [hk0, mul_zero] at hk
  omega

/-- **Recursion of the inverse**: `a * a*_b + b * (b % a)*_a = a * b + 1`
for `gcd(a, b) = 1` and `2 ≤ a < b`. -/
lemma invMod_rec (a b : ℕ) (hcop : Nat.Coprime a b) (ha : 2 ≤ a) (hb : a < b) :
    (a : ℤ) * invMod a b + (b : ℤ) * invMod (b % a) a = (a : ℤ) * (b : ℤ) + 1 := by
  have hb2 : 2 ≤ b := by omega
  have hbI : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨hxpos, hxlt, hxspec⟩ := invMod_spec a b hcop hb2
  have hcop' : Nat.Coprime (b % a) a := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec a b, hcop.gcd_eq_one]
  have hrpos : 0 < b % a := by
    rcases Nat.eq_zero_or_pos (b % a) with h | h
    · exfalso
      have hd : a ∣ b := Nat.dvd_of_mod_eq_zero h
      have h1 : a ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl a) hd
        rwa [hcop.gcd_eq_one] at this
      have h2 : a = 1 := Nat.dvd_one.mp h1
      omega
    · exact h
  obtain ⟨hypos, hylt, hyspec⟩ := invMod_spec (b % a) a hcop' ha
  have hrlt : b % a < a := Nat.mod_lt _ (by omega)
  set N : ℤ := (a : ℤ) * invMod a b + (b : ℤ) * invMod (b % a) a with hN
  have hbdv : (b : ℤ) ∣ N - 1 := by
    have h : (b : ℤ) ∣ ((a : ℤ) * invMod a b - 1) + (b : ℤ) * invMod (b % a) a :=
      dvd_add hxspec (dvd_mul_right _ _)
    have he : ((a : ℤ) * invMod a b - 1) + (b : ℤ) * invMod (b % a) a = N - 1 := by
      rw [hN]; ring
    rwa [he] at h
  have hadv : (a : ℤ) ∣ N - 1 := by
    have hdiff : (a : ℤ) ∣ (b : ℤ) - ((b % a : ℕ) : ℤ) := by
      refine ⟨(b / a : ℕ), ?_⟩
      have hcast : ((b : ℤ)) = (a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod b a).symm
      linarith [hcast]
    have hbrid : (a : ℤ) ∣ (b : ℤ) * invMod (b % a) a
        - ((b % a : ℕ) : ℤ) * invMod (b % a) a := by
      have := dvd_mul_of_dvd_right hdiff (invMod (b % a) a)
      simpa [mul_sub, mul_comm] using this
    have hyspec' : (a : ℤ) ∣ ((b % a : ℕ) : ℤ) * invMod (b % a) a - 1 := hyspec
    have hsum2 := Int.dvd_add hbrid hyspec'
    have he2 : ((b : ℤ) * invMod (b % a) a - ((b % a : ℕ) : ℤ) * invMod (b % a) a)
        + (((b % a : ℕ) : ℤ) * invMod (b % a) a - 1)
        = (b : ℤ) * invMod (b % a) a - 1 := by ring
    have hby : (a : ℤ) ∣ (b : ℤ) * invMod (b % a) a - 1 := by
      rwa [he2] at hsum2
    have h : (a : ℤ) ∣ (a : ℤ) * invMod a b + ((b : ℤ) * invMod (b % a) a - 1) :=
      dvd_add (dvd_mul_right (a : ℤ) (invMod a b)) hby
    have he : (a : ℤ) * invMod a b + ((b : ℤ) * invMod (b % a) a - 1) = N - 1 := by
      rw [hN]; ring
    rwa [he] at h
  have hcopz : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hcop
  have hAb : ((a : ℤ) * (b : ℤ)) ∣ N - 1 := IsCoprime.mul_dvd hcopz hadv hbdv
  have hNpos : 1 ≤ N - 1 := by
    have h1 : (1 : ℤ) ≤ invMod a b := by omega
    have h2 : (1 : ℤ) ≤ invMod (b % a) a := by omega
    have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hb2' : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb2
    have hNge : (2 : ℤ) ≤ N := by rw [hN]; nlinarith
    rw [hN]
    omega
  have hNlt : N - 1 < 2 * ((a : ℤ) * (b : ℤ)) := by
    have haI : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (show 0 < a from by omega)
    have hx : (a : ℤ) * invMod a b < (a : ℤ) * (b : ℤ) :=
      mul_lt_mul_of_pos_left hxlt haI
    have hy : (b : ℤ) * invMod (b % a) a < (b : ℤ) * (a : ℤ) :=
      mul_lt_mul_of_pos_left hylt hbI
    have hNl : N < 2 * ((a : ℤ) * (b : ℤ)) := by rw [hN]; linarith
    linarith
  obtain ⟨k, hk⟩ := hAb
  have habpos : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by nlinarith [hbI]
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k ≤ 0 := by omega
    have hle : (a : ℤ) * (b : ℤ) * k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt habpos) hk0'
    rw [← hk] at hle
    omega
  have hklt : k < 2 := by
    have h2 : (a : ℤ) * (b : ℤ) * k < (a : ℤ) * (b : ℤ) * 2 := by
      rw [← hk]
      linarith [hNlt]
    nlinarith [h2]
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  rw [hN] at hk
  linarith [hk]

/-! ## Recursion of the Dedekind sum (through PR-II reciprocity) -/

/-- **Recursion of the Dedekind sum** along the Euclidean step, a consequence of the
reciprocity law `s(a, b) + s(b, a) = -1/4 + (a ^ 2 + b ^ 2 + 1) / (12 * a * b)` and the
periodicity `s(b, a) = s(b % a, a)`:
`12 * s(a, b) = -12 * s(b % a, a) - 3 + (a ^ 2 + b ^ 2 + 1) / (a * b)`. -/
theorem dsum_step (a b : ℕ) (ha : 0 < a) (hb : a < b) (hcop : Nat.Coprime a b) :
    12 * dsum a b = -12 * dsum (b % a) a - 3
      + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ)) := by
  have hb0 : 0 < b := lt_trans ha hb
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb0)
  have hcopz : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hcop
  have hrec := DedekindStart.dedekindSum_reciprocity (a : ℤ) (b : ℤ)
    (by exact_mod_cast ha) (by exact_mod_cast hb0) hcopz
  have hper : DedekindStart.dedekindSum (b : ℤ) (a : ℤ)
      = DedekindStart.dedekindSum ((b % a : ℕ) : ℤ) (a : ℤ) := by
    rw [Int.natCast_emod b a]
    exact (DedekindStart.dedekindSum_mod (b : ℤ) (a : ℤ)).symm
  rw [hper] at hrec
  have h3 : (12 : ℚ) * (DedekindStart.dedekindSum (a : ℤ) (b : ℤ)
        + DedekindStart.dedekindSum ((b % a : ℕ) : ℤ) (a : ℤ))
      = -3 + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ)) := by
    rw [hrec]
    field_simp [haq, hbq]
    push_cast
    ring
  simp only [dsum]
  linarith [h3]

/-! ## The main theorem

The proof is a strong induction on `b` with the Euclidean step `(a, b) ↦ (b % a, a)`:
the three recursions `Tcf_rec`, `invMod_rec` and `dsum_step` above reduce the formula for
`(a, b)` to the formula for `(b % a, a)` plus elementary algebra, and the base case
`a = 1` is `BHK_one`. -/

/-- **Barkan–Hickerson–Knuth formula**: `12 * s(a, b) = T(a, b) + (a + a*) / b - 3`
for all naturals `0 < a < b` with `gcd(a, b) = 1`. -/
theorem BHKClaim_all (a b : ℕ) (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b) :
    BHKClaim a b := by
  revert a
  refine Nat.strong_induction_on b ?_
  intro b ih a ha hab hcop
  rcases eq_or_lt_of_le (show 1 ≤ a from ha) with h1 | ha2
  · -- base case: `a = 1`
    have hb1 : 1 ≤ b := by omega
    have hb2 : 2 ≤ b := by omega
    rw [← h1]
    unfold BHKClaim bkhRHS
    rw [invMod_one b hb2]
    simpa using BHK_one b hb1
  · -- step: `2 ≤ a < b`, pass to `(b % a, a)`
    have ha2' : 2 ≤ a := by omega
    have hb0 : 0 < b := lt_trans ha hab
    have hcop' : Nat.Coprime (b % a) a := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec a b, hcop.gcd_eq_one]
    have hrpos : 0 < b % a := by
      rcases Nat.eq_zero_or_pos (b % a) with h | h
      · exfalso
        have hd : a ∣ b := Nat.dvd_of_mod_eq_zero h
        have h1 : a ∣ 1 := by
          have := Nat.dvd_gcd (dvd_refl a) hd
          rwa [hcop.gcd_eq_one] at this
        have h2 : a = 1 := Nat.dvd_one.mp h1
        omega
      · exact h
    have hrlt : b % a < a := Nat.mod_lt _ (by omega)
    have hIH : BHKClaim (b % a) a := ih a hab (b % a) hrpos hrlt hcop'
    have hstep := dsum_step a b ha hab hcop
    have hT := Tcf_rec a b ha
    have hC := invMod_rec a b hcop ha2' hab
    set q : ℕ := b / a with hq
    set r : ℕ := b % a with hr
    unfold BHKClaim bkhRHS at hIH ⊢
    push_cast at hIH
    push_cast at ⊢
    -- notation: `q = b / a`, `r = b % a`, `x = invMod a b`, `y = invMod r a`
    have hA : 12 * dsum a b
        = -(Tcf r a : ℚ) - (((r : ℚ) + (invMod r a : ℚ)) / (a : ℚ))
          + ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ)) := by
      linarith [hstep, hIH]
    have hB : (Tcf a b : ℚ) = (q : ℚ) + 2 - (Tcf r a : ℚ) := by
      have hz : Tcf a b = (q : ℤ) + 2 - Tcf r a := by linarith [hT]
      have h := congrArg (fun z : ℤ => (z : ℚ)) hz
      push_cast at h
      exact h
    have hCq : (a : ℚ) * (invMod a b : ℚ) + (b : ℚ) * (invMod r a : ℚ)
        = (a : ℚ) * (b : ℚ) + 1 := by
      have h := congrArg (fun z : ℤ => (z : ℚ)) hC
      push_cast at h
      linarith
    have hdivq : (a : ℚ) * (q : ℚ) + (r : ℚ) = (b : ℚ) := by
      have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.div_add_mod b a)
      push_cast at h
      simpa only [← hq, ← hr] using h
    have hK : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1) / ((a : ℚ) * (b : ℚ))
        = (q : ℚ) - 1 + ((a : ℚ) + (invMod a b : ℚ)) / (b : ℚ)
          + (((r : ℚ) + (invMod r a : ℚ)) / (a : ℚ)) := by
      have haq : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb0)
      have hnum : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + 1
          = (q : ℚ) * ((a : ℚ) * (b : ℚ)) - (a : ℚ) * (b : ℚ)
            + (a : ℚ) * ((a : ℚ) + (invMod a b : ℚ))
            + (b : ℚ) * ((r : ℚ) + (invMod r a : ℚ)) := by
        linear_combination -hCq - (b : ℚ) * hdivq
      rw [hnum]
      field_simp [haq, hbq]
      try ring
    linarith [hA, hB, hK]

/-- BHK in unfolded form: `12 * s(a, b) = T(a, b) + (a + a*) / b - 3`. -/
theorem BHK_explicit (a b : ℕ) (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b) :
    12 * dsum a b
      = (Tcf a b : ℚ) + ((((a : ℤ) + invMod a b : ℤ)) : ℚ) / (b : ℚ) - 3 := by
  simpa only [BHKClaim, bkhRHS] using BHKClaim_all a b ha hab hcop

/-- BHK solved for the Dedekind sum:
`s(a, b) = (T(a, b) + (a + a*) / b - 3) / 12`. -/
theorem BHK_explicit_div (a b : ℕ) (ha : 0 < a) (hab : a < b) (hcop : Nat.Coprime a b) :
    dsum a b
      = ((Tcf a b : ℚ) + ((((a : ℤ) + invMod a b : ℤ)) : ℚ) / (b : ℚ) - 3) / 12 := by
  have h := BHK_explicit a b ha hab hcop
  linarith

end BKH
