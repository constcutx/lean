import WitnessP23
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

open scoped Polynomial NumberField
open Polynomial

noncomputable section

namespace WitnessP23

-- =====================================================================
-- ШАГ KD-1: minpoly ℤ (omega23_int) = pZ23 = X² - X + 6
-- =====================================================================

/-- целая версия минимального многочлена omega23 -/
abbrev pZ23 : ℤ[X] := X ^ 2 - X + (6 : ℤ[X])

lemma pZ23_natDegree : pZ23.natDegree = 2 := by
  unfold pZ23
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (6 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (6 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (6 : ℤ[X]) = X ^ 2 + (-X + (6 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (6 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ23_monic : pZ23.Monic := by
  unfold Monic leadingCoeff
  rw [pZ23_natDegree]
  norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]

/-- aeval θ pZ23 = 0 в кольце целых -/
lemma aeval_theta_pZ23 : Polynomial.aeval (omega23_int : 𝓞 K23) pZ23 = 0 := by
  have hsub : (omega23_int : 𝓞 K23) ^ 2 - omega23_int + (6 : 𝓞 K23) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega23_sq_sub
  simpa [pZ23, Polynomial.aeval_def] using hsub

/-- θ = omega23_int цел над ℤ -/
lemma isIntegral_theta23 : IsIntegral ℤ (omega23_int : 𝓞 K23) := by
  exact ⟨pZ23, pZ23_monic, aeval_theta_pZ23⟩

/-- minpoly ℚ ω = f23 -/
lemma minpolyQ_omega23 : minpoly ℚ (omega23 : K23) = f23 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K23) (x := omega23) (p := f23)
    f23_irreducible aeval_omega23_f23 f23_monic).symm

/-- minpoly ℤ omega23_int = pZ23 -/
lemma minpolyZ_omega23 : minpoly ℤ (omega23_int : 𝓞 K23) = pZ23 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K23) ℚ K23
    (s := omega23_int) isIntegral_theta23
  have hmap : (minpoly ℤ (omega23_int : 𝓞 K23)).map (algebraMap ℤ ℚ) = f23 := by
    simpa [minpolyQ_omega23] using hfl.symm
  have hpZmap : pZ23.map (algebraMap ℤ ℚ) = f23 := by
    simp [pZ23, f23]
  have hmapeq : (minpoly ℤ (omega23_int : 𝓞 K23)).map (algebraMap ℤ ℚ) =
      pZ23.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega23_int : 𝓞 K23)).map (algebraMap ℤ ℚ) = f23 := hmap
      _ = pZ23.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ KD-2: exponent(ω) = 1 (𝓞 K23 = ℤ[ω]), 2 ∤ exponent, 3 ∤ exponent
-- =====================================================================

/-- ℤ[omega23_int] = ⊤ -/
lemma adjoinZ_top_theta23 : Algebra.adjoin ℤ ({omega23_int} : Set (𝓞 K23)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis23_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K23) := Algebra.adjoin ℤ ({omega23_int} : Set (𝓞 K23))
  have hSt : omega23_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega23_int)
  have hScalar (k : ℤ) : (k : 𝓞 K23) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega23_one : RingOfIntegers.exponent (omega23_int : 𝓞 K23) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega23_int)).mpr adjoinZ_top_theta23

/-- 2 не делит exponent ω -/
lemma hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  norm_num

/-- 3 не делит exponent ω -/
lemma hp3 : ¬ (3 : ℕ) ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  norm_num

-- =====================================================================
-- ШАГ KD-3: факторизация pZ23 mod 2 = X·(X+1) в (ZMod 2)[X]
-- =====================================================================

/-- первый линейный фактор mod 2 -/
abbrev q2a : (ZMod 2)[X] := X

/-- второй линейный фактор mod 2 -/
abbrev q2b : (ZMod 2)[X] := X + 1

lemma q2a_natDegree : q2a.natDegree = 1 := by
  rw [q2a]
  exact Polynomial.natDegree_X

lemma q2b_natDegree : q2b.natDegree = 1 := by
  rw [q2b]
  exact Polynomial.natDegree_X_add_C (1 : ZMod 2)

lemma q2a_monic : q2a.Monic := by
  rw [q2a]
  exact Polynomial.monic_X

lemma q2b_monic : q2b.Monic := by
  rw [q2b]
  exact Polynomial.monic_X_add_C (1 : ZMod 2)

lemma q2a_ne_zero : q2a ≠ 0 := q2a_monic.ne_zero

lemma q2b_ne_zero : q2b ≠ 0 := q2b_monic.ne_zero

lemma q2a_irreducible : Irreducible (q2a : (ZMod 2)[X]) := by
  rw [q2a]
  exact Polynomial.irreducible_X

/-- X + 1 = X - C (-1) — линейный множитель mod 2 -/
lemma q2b_eq_sub : (q2b : (ZMod 2)[X]) = X - C (-1 : ZMod 2) := by
  rw [q2b]
  rw [sub_eq_add_neg]
  congr 1
  rw [Polynomial.C_neg, neg_neg]
  rw [Polynomial.C_1]

lemma q2b_irreducible : Irreducible (q2b : (ZMod 2)[X]) := by
  rw [q2b_eq_sub]
  exact Polynomial.irreducible_X_sub_C (-1 : ZMod 2)

lemma rhs2_coeff0 : (X ^ 2 + X : (ZMod 2)[X]).coeff 0 = 0 := by
  rw [Polynomial.coeff_add, coeff_X_pow, coeff_X]
  simp

lemma rhs2_coeff1 : (X ^ 2 + X : (ZMod 2)[X]).coeff 1 = 1 := by
  rw [Polynomial.coeff_add, coeff_X_pow, coeff_X]
  simp

lemma rhs2_coeff2 : (X ^ 2 + X : (ZMod 2)[X]).coeff 2 = 1 := by
  rw [Polynomial.coeff_add, coeff_X_pow, coeff_X]
  simp

lemma rhs2_natDegree : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X)]
  · exact hdegX2
  · rw [Polynomial.natDegree_X]
    norm_num

/-- pZ23 mod 2 = X·(X+1) -/
lemma pZ23_mod2 : map (Int.castRingHom (ZMod 2)) pZ23 = q2a * q2b := by
  have hmul : q2a * q2b = X ^ 2 + X := by
    rw [q2a, q2b]
    ring
  rw [hmul]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [rhs2_coeff0]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [rhs2_coeff1]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn2 : n = 2
  · subst n
    rw [rhs2_coeff2]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ23.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ23_natDegree]; omega)
    have hz2 : (X ^ 2 + X : (ZMod 2)[X]).coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rhs2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2a ∈ monicFactorsMod ω 2 -/
lemma q2a_mem_monicFactors : q2a ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
  change q2a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q2a_ne_zero q2b_ne_zero)]
  exact ⟨q2a_irreducible, q2a_monic, ⟨q2b, rfl⟩⟩

/-- q2b ∈ monicFactorsMod ω 2 -/
lemma q2b_mem_monicFactors : q2b ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
  change q2b ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q2a_ne_zero q2b_ne_zero)]
  exact ⟨q2b_irreducible, q2b_monic, ⟨q2a, by rw [mul_comm]⟩⟩

-- =====================================================================
-- ШАГ KD-4: факторизация pZ23 mod 3 = X·(X-1) в (ZMod 3)[X]
-- =====================================================================

/-- первый линейный фактор mod 3 -/
abbrev q3a : (ZMod 3)[X] := X

/-- второй линейный фактор mod 3 -/
abbrev q3b : (ZMod 3)[X] := X - 1

lemma q3a_natDegree : q3a.natDegree = 1 := by
  rw [q3a]
  exact Polynomial.natDegree_X

lemma q3b_natDegree : q3b.natDegree = 1 := by
  rw [q3b]
  exact Polynomial.natDegree_X_sub_C (1 : ZMod 3)

lemma q3a_monic : q3a.Monic := by
  rw [q3a]
  exact Polynomial.monic_X

lemma q3b_monic : q3b.Monic := by
  rw [q3b]
  exact Polynomial.monic_X_sub_C (1 : ZMod 3)

lemma q3a_ne_zero : q3a ≠ 0 := q3a_monic.ne_zero

lemma q3b_ne_zero : q3b ≠ 0 := q3b_monic.ne_zero

lemma q3a_irreducible : Irreducible (q3a : (ZMod 3)[X]) := by
  rw [q3a]
  exact Polynomial.irreducible_X

lemma q3b_irreducible : Irreducible (q3b : (ZMod 3)[X]) := by
  rw [q3b]
  exact Polynomial.irreducible_X_sub_C (1 : ZMod 3)

lemma rhs3_coeff0 : (X ^ 2 - X : (ZMod 3)[X]).coeff 0 = 0 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_coeff1 : (X ^ 2 - X : (ZMod 3)[X]).coeff 1 = -1 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_coeff2 : (X ^ 2 - X : (ZMod 3)[X]).coeff 2 = 1 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_natDegree : (X ^ 2 - X : (ZMod 3)[X]).natDegree = 2 := by
  have hdegX2 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 3)))
  rw [show X ^ 2 - X = X ^ 2 + (-X : (ZMod 3)[X]) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X : (ZMod 3)[X]))]
  · exact hdegX2
  · rw [hdegX2, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    norm_num

/-- pZ23 mod 3 = X·(X-1) -/
lemma pZ23_mod3 : map (Int.castRingHom (ZMod 3)) pZ23 = q3a * q3b := by
  have hmul : q3a * q3b = X ^ 2 - X := by
    rw [q3a, q3b]
    ring
  rw [hmul]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [rhs3_coeff0]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [rhs3_coeff1]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [rhs3_coeff2]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ23.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ23_natDegree]; omega)
    have hz2 : (X ^ 2 - X : (ZMod 3)[X]).coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rhs3_natDegree]; omega)
    simp [hz1, hz2]

/-- q3a ∈ monicFactorsMod ω 3 -/
lemma q3a_mem_monicFactors : q3a ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 3 := by
  change q3a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q3a_ne_zero q3b_ne_zero)]
  exact ⟨q3a_irreducible, q3a_monic, ⟨q3b, rfl⟩⟩

/-- q3b ∈ monicFactorsMod ω 3 -/
lemma q3b_mem_monicFactors : q3b ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 3 := by
  change q3b ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q3a_ne_zero q3b_ne_zero)]
  exact ⟨q3b_irreducible, q3b_monic, ⟨q3a, by rw [mul_comm]⟩⟩

-- =====================================================================
-- ШАГ KD-5: простые идеалы над (2): P2KD (фактор X) и Pbar2KD (X+1)
-- =====================================================================

/-- простой идеал над (2), отвечающий фактору X (Kummer-Dedekind) -/
def P2KD : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 2) hp2).symm
    ⟨q2a, q2a_mem_monicFactors⟩

/-- простой идеал над (2), отвечающий фактору X+1 (Kummer-Dedekind) -/
def Pbar2KD : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 2) hp2).symm
    ⟨q2b, q2b_mem_monicFactors⟩

lemma P2KD_isPrime : ((P2KD : Ideal (𝓞 K23)).IsPrime) := P2KD.2.1

lemma Pbar2KD_isPrime : ((Pbar2KD : Ideal (𝓞 K23)).IsPrime) := Pbar2KD.2.1

lemma P2KD_inertia : ((P2KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := q2a) q2a_mem_monicFactors
  rw [q2a_natDegree] at h'
  simpa [P2KD] using h'

lemma Pbar2KD_inertia : ((Pbar2KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := q2b) q2b_mem_monicFactors
  rw [q2b_natDegree] at h'
  simpa [Pbar2KD] using h'

lemma P2KD_norm : Ideal.absNorm ((P2KD : Ideal (𝓞 K23))) = 2 := by
  rw [← Ideal.pow_inertiaDeg (p := 2) (P := (P2KD : Ideal (𝓞 K23)))]
  rw [P2KD_inertia]
  norm_num

lemma Pbar2KD_norm : Ideal.absNorm ((Pbar2KD : Ideal (𝓞 K23))) = 2 := by
  rw [← Ideal.pow_inertiaDeg (p := 2) (P := (Pbar2KD : Ideal (𝓞 K23)))]
  rw [Pbar2KD_inertia]
  norm_num

-- =====================================================================
-- ШАГ KD-6: простые идеалы над (3): Q3KD (фактор X) и Q3bKD (X-1)
-- =====================================================================

/-- простой идеал над (3), отвечающий фактору X -/
def Q3KD : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 3) hp3).symm
    ⟨q3a, q3a_mem_monicFactors⟩

/-- простой идеал над (3), отвечающий фактору X-1 -/
def Q3bKD : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 3) hp3).symm
    ⟨q3b, q3b_mem_monicFactors⟩

lemma Q3KD_isPrime : ((Q3KD : Ideal (𝓞 K23)).IsPrime) := Q3KD.2.1

lemma Q3bKD_isPrime : ((Q3bKD : Ideal (𝓞 K23)).IsPrime) := Q3bKD.2.1

lemma Q3KD_inertia : ((Q3KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 3) hp3 (Q := q3a) q3a_mem_monicFactors
  rw [q3a_natDegree] at h'
  simpa [Q3KD] using h'

lemma Q3bKD_inertia : ((Q3bKD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 3) hp3 (Q := q3b) q3b_mem_monicFactors
  rw [q3b_natDegree] at h'
  simpa [Q3bKD] using h'

lemma Q3KD_norm : Ideal.absNorm ((Q3KD : Ideal (𝓞 K23))) = 3 := by
  rw [← Ideal.pow_inertiaDeg (p := 3) (P := (Q3KD : Ideal (𝓞 K23)))]
  rw [Q3KD_inertia]
  norm_num

lemma Q3bKD_norm : Ideal.absNorm ((Q3bKD : Ideal (𝓞 K23))) = 3 := by
  rw [← Ideal.pow_inertiaDeg (p := 3) (P := (Q3bKD : Ideal (𝓞 K23)))]
  rw [Q3bKD_inertia]
  norm_num

-- =====================================================================
-- ШАГ KD-7: равенства с «ручными» идеалами P2, Pbar2 из witness_p23
-- =====================================================================

/-- KD-идеал над (2) для фактора X равен span {(2 : 𝓞 K23), omega23_int} = P2 -/
lemma P2KD_eq_P2 : (P2KD : Ideal (𝓞 K23)) = P2 := by
  have hmem : (Polynomial.map (Int.castRingHom (ZMod 2)) (X : ℤ[X])) ∈
      RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
    simpa [q2a, Polynomial.map_X] using q2a_mem_monicFactors
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := (X : ℤ[X])) hmem
  have haeval : Polynomial.aeval (omega23_int : 𝓞 K23) (X : ℤ[X]) = omega23_int := by
    rw [Polynomial.aeval_def]
    simp
  have hpair : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm ⟨q2a, q2a_mem_monicFactors⟩ =
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 2)) (X : ℤ[X]), hmem⟩ := by
    congr 1
    apply Subtype.ext
    simp [q2a, Polynomial.map_X]
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
      (θ := omega23_int) (p := 2) hp2).symm ⟨q2a, q2a_mem_monicFactors⟩ : Ideal (𝓞 K23)) = P2
  rw [hpair, hspan, haeval]
  rfl

/-- равенство span {(2), ω + 1} = Pbar2 -/
lemma span_two_omega_add_one_eq_Pbar2 :
    Ideal.span ({(2 : 𝓞 K23), omega23_int + 1} : Set (𝓞 K23)) = Pbar2 := by
  unfold Pbar2
  ext x
  constructor
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨r, s, hrx⟩
    refine Ideal.mem_span_pair.mpr ⟨r + s, -s, ?_⟩
    rw [← hrx]
    ring
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨r, s, hrx⟩
    refine Ideal.mem_span_pair.mpr ⟨r + s, -s, ?_⟩
    rw [← hrx]
    ring

/-- KD-идеал над (2) для фактора X+1 равен span {(2), 1 - ω} = Pbar2 -/
lemma Pbar2KD_eq_Pbar2 : (Pbar2KD : Ideal (𝓞 K23)) = Pbar2 := by
  have hmem : (Polynomial.map (Int.castRingHom (ZMod 2)) (X + 1 : ℤ[X])) ∈
      RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
    simpa [q2b, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one] using q2b_mem_monicFactors
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := (X + 1 : ℤ[X])) hmem
  have haeval : Polynomial.aeval (omega23_int : 𝓞 K23) (X + 1 : ℤ[X]) = omega23_int + 1 := by
    rw [Polynomial.aeval_def]
    simp
  have hpair : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm ⟨q2b, q2b_mem_monicFactors⟩ =
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 2)) (X + 1 : ℤ[X]), hmem⟩ := by
    congr 1
    apply Subtype.ext
    simp [q2b, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
      (θ := omega23_int) (p := 2) hp2).symm ⟨q2b, q2b_mem_monicFactors⟩ : Ideal (𝓞 K23)) = Pbar2
  rw [hpair, hspan, haeval]
  exact span_two_omega_add_one_eq_Pbar2

-- =====================================================================
-- ШАГ KD-8: перенос фактов на «ручные» идеалы P2, Pbar2
-- =====================================================================

/-- P2 = (2, ω) прост -/
lemma P2_isPrime : (P2 : Ideal (𝓞 K23)).IsPrime := by
  rw [← P2KD_eq_P2]
  exact P2KD.2.1

/-- P̄2 = (2, 1 - ω) прост -/
lemma Pbar2_isPrime : (Pbar2 : Ideal (𝓞 K23)).IsPrime := by
  rw [← Pbar2KD_eq_Pbar2]
  exact Pbar2KD.2.1

/-- P2 лежит над (2) -/
lemma P2_liesOver_two : (P2 : Ideal (𝓞 K23)).LiesOver (Ideal.span {(2 : ℤ)}) := by
  rw [← P2KD_eq_P2]
  exact P2KD.2.2

/-- P̄2 лежит над (2) -/
lemma Pbar2_liesOver_two : (Pbar2 : Ideal (𝓞 K23)).LiesOver (Ideal.span {(2 : ℤ)}) := by
  rw [← Pbar2KD_eq_Pbar2]
  exact Pbar2KD.2.2

/-- absNorm P2 = 2 -/
lemma P2_absNorm_two : Ideal.absNorm P2 = 2 := by
  rw [← P2KD_eq_P2]
  exact P2KD_norm

/-- absNorm P̄2 = 2 -/
lemma Pbar2_absNorm_two : Ideal.absNorm Pbar2 = 2 := by
  rw [← Pbar2KD_eq_Pbar2]
  exact Pbar2KD_norm

/-- P2 ∈ простые над (2) -/
lemma P2_mem_primesOver_two : P2 ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) := by
  exact ⟨P2_isPrime, P2_liesOver_two⟩

/-- P̄2 ∈ простые над (2) -/
lemma Pbar2_mem_primesOver_two : Pbar2 ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) := by
  exact ⟨Pbar2_isPrime, Pbar2_liesOver_two⟩

end WitnessP23
