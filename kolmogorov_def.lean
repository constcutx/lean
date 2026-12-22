/-
  kolmogorov_def.lean — Wave 1: Kolmogorov complexity in Lean 4 (on top of Mathlib).

  MAIN DEFINITIONS
  * `Kolmogorov.codeBits` : a prefix-free binary encoding of `Nat.Partrec.Code`
    (3-bit tag per constructor, then the subcodes).
  * `Kolmogorov.progLen` : bit length of the encoding.
  * `Kolmogorov.K`      : plain Kolmogorov complexity of a natural number:
        K x = sInf { L | ∃ c, progLen c = L ∧ c.eval 0 = Part.some x }.
  * `Kolmogorov.Kstr`   : the same for strings (via an injective string coding).

  MAIN RESULTS (all fully proved; no unfinished proofs or extra assumptions)
  * `K_le_progLen`       : a program of length L computing x gives K x ≤ L.
  * `eval_comp_some`     : composition of codes computes composition of functions.
  * `K_comp_le`          : K y ≤ progLen (comp cf cg) for y = f(x).
  * `K_le_K_add`         : K (f x) ≤ K x + progLen cf + 3 for a code cf of f.
  * `K_le_K_add_of_computable` : if f is computable, then ∃ C, ∀ x, K (f x) ≤ K x + C.
  * `K_le_const_code`, `K_le_six_mul_add_three` : explicit programs for a constant.
  * `K_pair_le`          : K (Nat.pair x y) ≤ K x + K y + 3.
  * `K_le_K_pair_left/right` : projections (monotonicity for pairing).
  * `strCode_injective`, `Kstr` : string version.
-/

import Mathlib

namespace Kolmogorov

open Nat.Partrec

-- ============================================================
-- §1. Bit encoding of programs and its length
-- ============================================================

/-- Prefix-free binary encoding of `Nat.Partrec.Code`.
Each of the 8 constructors is encoded by a 3-bit tag; the subcodes follow
in prefix order. Hence the encoding of a program is a bitstring and its
length is exactly the number of bits. -/
def codeBits : Nat.Partrec.Code → List Bool
  | .zero => [false, false, false]
  | .succ => [false, false, true]
  | .left => [false, true, false]
  | .right => [false, true, true]
  | .pair f g => [true, false, false] ++ codeBits f ++ codeBits g
  | .comp f g => [true, false, true] ++ codeBits f ++ codeBits g
  | .prec f g => [true, true, false] ++ codeBits f ++ codeBits g
  | .rfind' f => [true, true, true] ++ codeBits f

/-- Length of a program: the number of bits in its binary encoding `codeBits`. -/
def progLen (c : Nat.Partrec.Code) : ℕ := (codeBits c).length

@[simp] theorem progLen_zero : progLen .zero = 3 := rfl
@[simp] theorem progLen_succ : progLen .succ = 3 := rfl
@[simp] theorem progLen_left : progLen .left = 3 := rfl
@[simp] theorem progLen_right : progLen .right = 3 := rfl

theorem progLen_pair (f g : Nat.Partrec.Code) :
    progLen (.pair f g) = progLen f + progLen g + 3 := by
  simp [progLen, codeBits]

theorem progLen_comp (f g : Nat.Partrec.Code) :
    progLen (.comp f g) = progLen f + progLen g + 3 := by
  simp [progLen, codeBits]

theorem progLen_prec (f g : Nat.Partrec.Code) :
    progLen (.prec f g) = progLen f + progLen g + 3 := by
  simp [progLen, codeBits]

theorem progLen_rfind' (f : Nat.Partrec.Code) :
    progLen (.rfind' f) = progLen f + 3 := by
  simp [progLen, codeBits]

/-- Every constructor adds exactly 3 bits of tag overhead. -/
theorem progLen_pos (c : Nat.Partrec.Code) : 0 < progLen c := by
  cases c <;> simp [progLen, codeBits]

-- ============================================================
-- §2. Kolmogorov complexity of natural numbers
-- ============================================================

/-- The set of lengths of programs computing `x` from the fixed input `0`. -/
def KSet (x : ℕ) : Set ℕ :=
  { L | ∃ c : Nat.Partrec.Code, progLen c = L ∧ c.eval 0 = Part.some x }

theorem KSet_nonempty (x : ℕ) : (KSet x).Nonempty :=
  ⟨progLen (Nat.Partrec.Code.const x), Nat.Partrec.Code.const x, rfl,
    Nat.Partrec.Code.eval_const x 0⟩

/-- Plain Kolmogorov complexity of a natural number `x`:
the minimal bit length of a program (a `Nat.Partrec.Code`) that outputs `x`
when run on input `0`. -/
noncomputable def K (x : ℕ) : ℕ := sInf (KSet x)

/-- If a program of bit length `L` computes `x`, then `K x ≤ L`. -/
theorem K_le_progLen {x L : ℕ} {c : Nat.Partrec.Code}
    (hc : c.eval 0 = Part.some x) (hL : progLen c = L) : K x ≤ L := by
  subst hL
  exact Nat.sInf_le ⟨c, rfl, hc⟩

/-- `K x` is attained by an actual program. -/
theorem K_spec (x : ℕ) :
    ∃ c : Nat.Partrec.Code, progLen c = K x ∧ c.eval 0 = Part.some x :=
  Nat.sInf_mem (KSet_nonempty x)

/-- A program for `x` of length `progLen (Code.const x)`. -/
theorem K_le_const_code (x : ℕ) : K x ≤ progLen (Nat.Partrec.Code.const x) :=
  K_le_progLen (Nat.Partrec.Code.eval_const x 0) rfl

/-- Explicit program for `x`: `progLen (Code.const x) = 6 * x + 3`. -/
theorem progLen_const (x : ℕ) : progLen (Nat.Partrec.Code.const x) = 6 * x + 3 := by
  induction x with
  | zero => simp [Nat.Partrec.Code.const, progLen, codeBits]
  | succ n ih =>
      have h : Nat.Partrec.Code.const (n + 1) =
          Nat.Partrec.Code.comp Nat.Partrec.Code.succ (Nat.Partrec.Code.const n) := rfl
      rw [h, progLen_comp, progLen_succ, ih]
      omega

theorem progLen_const_le (x : ℕ) : progLen (Nat.Partrec.Code.const x) ≤ 6 * x + 3 :=
  (progLen_const x).le

/-- Explicit upper bound `K x ≤ 6 x + 3` (a unary constant program). -/
theorem K_le_six_mul_add_three (x : ℕ) : K x ≤ 6 * x + 3 :=
  le_trans (K_le_const_code x) (progLen_const_le x)

/-- The identity code has bit length 9. -/
theorem progLen_id : progLen Nat.Partrec.Code.id = 9 := by
  simp [Nat.Partrec.Code.id, progLen_pair, progLen_left, progLen_right]

/-- Padding lemma: if `L` is the length of some program for `x`, then so is `L + 12`
(compose with the identity code). -/
theorem KSet_add_twelve {x L : ℕ} (h : L ∈ KSet x) : L + 12 ∈ KSet x := by
  obtain ⟨c, hlen, hc⟩ := h
  refine ⟨Nat.Partrec.Code.comp c Nat.Partrec.Code.id, ?_, ?_⟩
  · rw [progLen_comp, hlen, progLen_id]
  · show (Nat.Partrec.Code.eval Nat.Partrec.Code.id 0).bind
        (fun a => Nat.Partrec.Code.eval c a) = Part.some x
    rw [Nat.Partrec.Code.eval_id, Part.bind_some, hc]

/-- The set of program lengths for `x` is unbounded. -/
theorem KSet_unbounded (x : ℕ) : ∀ N : ℕ, ∃ L ∈ KSet x, N ≤ L := by
  intro N
  have hbase : (6 * x + 3) ∈ KSet x :=
    ⟨Nat.Partrec.Code.const x, progLen_const x, Nat.Partrec.Code.eval_const x 0⟩
  have hpad : ∀ n : ℕ, (6 * x + 3 + 12 * n) ∈ KSet x := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
        have h := KSet_add_twelve ih
        have he : 6 * x + 3 + 12 * (n + 1) = (6 * x + 3 + 12 * n) + 12 := by omega
        rw [he]
        exact h
  refine ⟨6 * x + 3 + 12 * N, hpad N, ?_⟩
  omega

-- ============================================================
-- §3. Evaluation helpers for composition and pairing
-- ============================================================

/-- `comp` computes composition: if `cg` outputs `x` and `cf` outputs `y` on `x`,
then `comp cf cg` outputs `y` on the same input. -/
theorem eval_comp_some (cf cg : Nat.Partrec.Code) (n x y : ℕ)
    (hcg : cg.eval n = Part.some x) (hcf : cf.eval x = Part.some y) :
    (Nat.Partrec.Code.comp cf cg).eval n = Part.some y := by
  show (cg.eval n).bind (fun a => cf.eval a) = Part.some y
  rw [hcg, Part.bind_some]
  exact hcf

/-- `pair` computes `Nat.pair` componentwise. -/
theorem eval_pair_some (cf cg : Nat.Partrec.Code) (n x y : ℕ)
    (hcf : cf.eval n = Part.some x) (hcg : cg.eval n = Part.some y) :
    (Nat.Partrec.Code.pair cf cg).eval n = Part.some (Nat.pair x y) := by
  show (Nat.pair <$> cf.eval n <*> cg.eval n) = Part.some (Nat.pair x y)
  rw [hcf, hcg]
  show (Nat.pair <$> (Part.some x : Part ℕ) <*> (Part.some y : Part ℕ)) =
    Part.some (Nat.pair x y)
  show (Part.some x).bind (fun a => (Part.some y).map (fun b => Nat.pair a b)) =
    Part.some (Nat.pair x y)
  simp

theorem eval_left (n : ℕ) : Nat.Partrec.Code.left.eval n = Part.some n.unpair.1 := rfl
theorem eval_right (n : ℕ) : Nat.Partrec.Code.right.eval n = Part.some n.unpair.2 := rfl

-- ============================================================
-- §4. Monotonicity / composition inequalities
-- ============================================================

/-- Composition inequality with explicit code lengths:
if `cg` computes `x` and `cf` computes `y` on `x`, then
`K y ≤ progLen cg + progLen cf + 3`. -/
theorem K_comp_le (cf cg : Nat.Partrec.Code) (x y : ℕ)
    (hcg : cg.eval 0 = Part.some x) (hcf : cf.eval x = Part.some y) :
    K y ≤ progLen cg + progLen cf + 3 := by
  have h := K_le_progLen (eval_comp_some cf cg 0 x y hcg hcf) (progLen_comp cf cg)
  omega

/-- **Monotonicity / composition**: if `cf` is a program for a function `f`,
then `K (f x) ≤ K x + progLen cf + 3`. The additive constant is the length
of the program for `f` (plus 3 bits for the composition tag). -/
theorem K_le_K_add {cf : Nat.Partrec.Code} {f : ℕ → ℕ}
    (hf : ∀ x, cf.eval x = Part.some (f x)) (x : ℕ) :
    K (f x) ≤ K x + progLen cf + 3 := by
  obtain ⟨cg, hlen, hcg⟩ := K_spec x
  have h := K_comp_le cf cg x (f x) hcg (hf x)
  omega

/-- **Explicit program lemma**: for a *given* function `f` with a *given* code `cf`,
the constant in `K (f x) ≤ K x + C` is `progLen cf + 3`. -/
theorem K_le_K_add_explicit (cf : Nat.Partrec.Code) (f : ℕ → ℕ)
    (hf : ∀ x, cf.eval x = Part.some (f x)) (x : ℕ) :
    K (f x) ≤ K x + (progLen cf + 3) := by
  have h := K_le_K_add hf x
  omega

/-- If `f : ℕ → ℕ` is computable, then its Kolmogorov complexity is
`K (f x) ≤ K x + C` for a constant `C` independent of `x`. -/
theorem K_le_K_add_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ C : ℕ, ∀ x, K (f x) ≤ K x + C := by
  have hpart : Nat.Partrec (f : ℕ →. ℕ) := Partrec.nat_iff.mp hf
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hpart
  refine ⟨progLen cf + 3, fun x => ?_⟩
  apply K_le_K_add_explicit cf f ?_ x
  intro n
  rw [hcf]
  exact PFun.coe_val f n

/-- Same statement for a partial recursive function: if `f x = some y` and `f` is
computed by a code `cf`, then `K y ≤ K x + progLen cf + 3`. -/
theorem K_le_K_add_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ C : ℕ, ∀ x y, y ∈ f x → K y ≤ K x + C := by
  obtain ⟨cf, rfl⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨progLen cf + 3, fun x y hxy => ?_⟩
  obtain ⟨cg, hlen, hcg⟩ := K_spec x
  have hcf : cf.eval x = Part.some y := Part.eq_some_iff.mpr hxy
  have h := K_comp_le cf cg x y hcg hcf
  omega

-- ============================================================
-- §5. Pairing: subadditivity and projection
-- ============================================================

/-- Subadditivity for `Nat.pair`: `K (pair x y) ≤ K x + K y + 3`. -/
theorem K_pair_le (x y : ℕ) : K (Nat.pair x y) ≤ K x + K y + 3 := by
  obtain ⟨cx, hxl, hx⟩ := K_spec x
  obtain ⟨cy, hyl, hy⟩ := K_spec y
  have heval := eval_pair_some cx cy 0 x y hx hy
  have h := K_le_progLen heval (by rw [progLen_pair, hxl, hyl])
  omega

/-- Projection (left): `K x ≤ K (pair x y) + 6`. -/
theorem K_le_K_pair_left (x y : ℕ) : K x ≤ K (Nat.pair x y) + 6 := by
  obtain ⟨cp, hpl, hp⟩ := K_spec (Nat.pair x y)
  have hleft : Nat.Partrec.Code.left.eval (Nat.pair x y) = Part.some x := by
    rw [eval_left, Nat.unpair_pair]
  have h := K_comp_le Nat.Partrec.Code.left cp (Nat.pair x y) x hp hleft
  rw [progLen_left] at h
  omega

/-- Projection (right): `K y ≤ K (pair x y) + 6`. -/
theorem K_le_K_pair_right (x y : ℕ) : K y ≤ K (Nat.pair x y) + 6 := by
  obtain ⟨cp, hpl, hp⟩ := K_spec (Nat.pair x y)
  have hright : Nat.Partrec.Code.right.eval (Nat.pair x y) = Part.some y := by
    rw [eval_right, Nat.unpair_pair]
  have h := K_comp_le Nat.Partrec.Code.right cp (Nat.pair x y) y hp hright
  rw [progLen_right] at h
  omega

-- ============================================================
-- §6. Strings
-- ============================================================

/-- Coding of a string as a natural number, using character codes and
Mathlib's `Encodable` encoding of lists of naturals. -/
def strCode (s : String) : ℕ :=
  Encodable.encode (s.toList.map Char.toNat)

theorem strCode_injective : Function.Injective strCode := by
  intro s t h
  have h1 : s.toList.map Char.toNat = t.toList.map Char.toNat :=
    Encodable.encode_injective h
  have hmap : Function.Injective (fun l : List Char => l.map Char.toNat) := by
    rw [List.map_injective_iff]
    intro a b hab
    exact Char.toNat_inj.mp hab
  exact String.toList_injective (hmap h1)

/-- Kolmogorov complexity of a string. -/
noncomputable def Kstr (s : String) : ℕ := K (strCode s)

/-- For strings: a program outputting the code of `s` bounds `Kstr s`. -/
theorem Kstr_le_progLen {s : String} {c : Nat.Partrec.Code}
    (hc : c.eval 0 = Part.some (strCode s)) : Kstr s ≤ progLen c :=
  K_le_progLen hc rfl

/-- Explicit program for a string `s` (the constant program for `strCode s`). -/
theorem Kstr_le_const_code (s : String) :
    Kstr s ≤ progLen (Nat.Partrec.Code.const (strCode s)) :=
  K_le_const_code (strCode s)

/-- The empty string is computed by the constant program for `strCode ""`. -/
theorem Kstr_empty : Kstr "" = K (strCode "") := rfl

/-!
## TODO (not formalized in wave 1)

* **Optimality / invariance.** We defined `K` relative to the fixed universal
  evaluator `Nat.Partrec.Code.eval`. Full machine-independent optimality
  (`K_U x ≤ K_M x + O(1)` for every reasonable machine `M`, via an optimal
  universal machine) is not proved here. This needs a formal notion of
  "machine" and a compiler from machine codes to `Nat.Partrec.Code`, plus the
  overhead bound for the compiler. TODO for a later wave.
* **Sharper explicit bound.** `K x ≤ 6*x+3` is the unary constant-program bound.
  A binary/sqrt decomposition of `Nat.pair` should give `K x ≤ O(log x)`; this
  is not formalized yet.
* **Decoding/injectivity of `codeBits`.** The 3-bit-tag encoding is designed
  prefix-free; its injectivity/decoder is not proved (only length equations
  are used in the results above). TODO if needed for the article.
-/

end Kolmogorov
