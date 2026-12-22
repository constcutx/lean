import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Real.Pi.Bounds

open scoped Polynomial NumberField Real
open Polynomial

noncomputable section

namespace WitnessP19

/-- f19 = X^2 - X + 5 : минимальный многочлен omega = (1+sqrt(-19))/2 -/
abbrev f19 : ℚ[X] := X ^ 2 - X + 5

lemma f19_natDegree : f19.natDegree = 2 := by
  unfold f19
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (5 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (5 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (5 : ℚ[X]) = X ^ 2 + (-X + (5 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (5 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f19_eval_ne_zero (x : ℚ) : f19.eval x ≠ 0 := by
  intro h
  simp [f19] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f19_ne_zero : f19 ≠ 0 := by
  intro h
  have hnd := f19_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f19_irreducible : Irreducible f19 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f19_natDegree]
    norm_num
  · intro x hx
    exact f19_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f19) := ⟨f19_irreducible⟩

/-- K19 = Q(omega), omega = (1+sqrt(-19))/2 -/
abbrev K19 : Type := AdjoinRoot f19

/-- omega19 : корень f19 в K19 -/
abbrev omega19 : K19 := AdjoinRoot.root f19

lemma omega19_sq_sub : omega19 ^ 2 - omega19 + (5 : K19) = 0 := by
  have h := AdjoinRoot.eval₂_root f19
  simpa [f19, omega19] using h

lemma omega19_isIntegral : IsIntegral ℤ (omega19 : K19) := by
  refine ⟨X ^ 2 - X + (5 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 5 : ℤ[X])
    have hnd : (X ^ 2 - X + (5 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (5 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (5 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (5 : ℤ[X]) = X ^ 2 + (-X + (5 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (5 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega19 (X^2 - X + 5 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K19) omega19 (X ^ 2 - X + (5 : ℤ[X])) = 0
    simp [omega19_sq_sub]

/-- omega19 как элемент кольца целых -/
def omega19_int : 𝓞 K19 := ⟨omega19, omega19_isIntegral⟩

@[simp] lemma coe_omega19_int : (omega19_int : K19) = omega19 := rfl

lemma finrank_K19 : Module.finrank ℚ K19 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f19) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f19) f19_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f19_natDegree

-- =====================================================================
-- Шаг: (1, omega19) — ℤ-базис 𝓞 K19. Подготовительные леммы.
-- =====================================================================

lemma f19_monic : f19.Monic := by
  unfold f19 Monic leadingCoeff
  rw [f19_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f19_nextCoeff : f19.nextCoeff = (-1 : ℚ) := by
  unfold f19 Polynomial.nextCoeff
  rw [f19_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega19^2 = omega19 - 5 -/
lemma omega19_sq : omega19 ^ 2 = omega19 - (5 : K19) := by
  apply eq_sub_of_add_eq
  calc
    omega19 ^ 2 + 5 = (omega19 ^ 2 - omega19 + 5) + omega19 := by ring
    _ = omega19 := by rw [omega19_sq_sub, zero_add]

/-- 1 - omega19 — второй корень f19 -/
lemma conj19_root : (1 - omega19) ^ 2 - (1 - omega19) + (5 : K19) = 0 := by
  calc
    (1 - omega19) ^ 2 - (1 - omega19) + 5 = omega19 ^ 2 - omega19 + 5 := by ring
    _ = 0 := omega19_sq_sub

/-- (2*omega19 - 1)^2 = -19 -/
lemma two_omega19_sub_one_sq : (2 * omega19 - 1) ^ 2 = (-19 : K19) := by
  calc
    (2 * omega19 - 1) ^ 2 = 4 * omega19 ^ 2 - 4 * omega19 + 1 := by ring
    _ = 4 * (omega19 - 5) - 4 * omega19 + 1 := by rw [omega19_sq]
    _ = -19 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace19_one : Algebra.trace ℚ K19 (1 : K19) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K19) (x := (1 : ℚ))
  rw [show algebraMap ℚ K19 (1 : ℚ) = (1 : K19) by simp] at h
  rw [finrank_K19] at h
  norm_num at h
  exact h

/-- 1 - omega19 — корень f19 (условие для подъёма sigma) -/
lemma sigma19_root_condition : f19.eval₂ (algebraMap ℚ K19) (1 - omega19) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega19) f19 = (1 - omega19) ^ 2 - (1 - omega19) + (5 : K19) := by
      simp [f19]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj19_root

/-- нетривиальный автоморфизм колец K19: sigma(omega19) = 1 - omega19 -/
noncomputable def sigma19 : K19 →+* K19 :=
  AdjoinRoot.lift (algebraMap ℚ K19) (1 - omega19) sigma19_root_condition

@[simp] lemma sigma19_omega : sigma19 omega19 = 1 - omega19 := by
  simp [sigma19, omega19]

lemma sigma19_sq_omega : sigma19 (sigma19 omega19) = omega19 := by
  calc
    sigma19 (sigma19 omega19) = sigma19 (1 - omega19) := by rw [sigma19_omega]
    _ = 1 - (1 - omega19) := by simp [sigma19_omega]
    _ = omega19 := by ring

/-- произведение сопряжённых: omega19·(1-omega19) = 5 (норма omega19) -/
lemma omega19_mul_conj : omega19 * (1 - omega19) = (5 : K19) := by
  calc
    omega19 * (1 - omega19) = omega19 - omega19 ^ 2 := by ring
    _ = omega19 - (omega19 - 5) := by rw [omega19_sq]
    _ = 5 := by ring

-- =====================================================================
-- След omega19 = 1 через PowerBasis.trace_gen_eq_nextCoeff_minpoly
-- =====================================================================

/-- след omega19 равен 1 -/
lemma omega19_trace : Algebra.trace ℚ K19 omega19 = 1 := by
  let pb : PowerBasis ℚ K19 := AdjoinRoot.powerBasis (K := ℚ) (f := f19) f19_ne_zero
  have htrace : Algebra.trace ℚ K19 pb.gen = -(minpoly ℚ pb.gen).nextCoeff := by
    exact PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K19) (pb := pb)
  have haeval : Polynomial.aeval omega19 f19 = 0 := by
    calc
      Polynomial.aeval omega19 f19 = omega19 ^ 2 - omega19 + (5 : K19) := by
        simp [f19]
        norm_num [Polynomial.aeval_def]
      _ = 0 := omega19_sq_sub
  have hmin : minpoly ℚ pb.gen = f19 := by
    change minpoly ℚ (AdjoinRoot.root f19) = f19
    exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K19) (x := omega19) (p := f19)
      f19_irreducible haeval f19_monic).symm
  calc
    Algebra.trace ℚ K19 omega19 = Algebra.trace ℚ K19 pb.gen := by congr 1
    _ = -(minpoly ℚ pb.gen).nextCoeff := htrace
    _ = 1 := by
      rw [hmin, f19_nextCoeff]
      norm_num

-- =====================================================================
-- sigma фиксирует ℚ / коммутирует со скалярами / координатная запись
-- =====================================================================

/-- sigma фиксирует ℚ -/
lemma sigma19_algebraMap (q : ℚ) :
    sigma19 (algebraMap ℚ K19 q) = algebraMap ℚ K19 q := by
  simpa [sigma19] using
    (AdjoinRoot.lift_of (f := f19) (i := algebraMap ℚ K19) (a := 1 - omega19)
      (h := sigma19_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigma19_smul (q : ℚ) (x : K19) : sigma19 (q • x) = q • sigma19 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K19 => t * sigma19 x) (sigma19_algebraMap q)

/-- sigma координатной записи -/
lemma sigma19_coord (u v : ℚ) :
    sigma19 (u • (1 : K19) + v • omega19) = u • (1 : K19) + v • (1 - omega19) := by
  rw [map_add, sigma19_smul, sigma19_smul]
  rw [map_one, sigma19_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma19_int (y : 𝓞 K19) : 𝓞 K19 :=
  ⟨sigma19 (y : K19), map_isIntegral_int (f := sigma19) y.2⟩

@[simp] lemma coe_sigma19_int (y : 𝓞 K19) : (sigma19_int y : K19) = sigma19 (y : K19) := rfl

-- =====================================================================
-- ℚ-базис (1, omega19) поля K19
-- =====================================================================

/-- PowerBasis K19 над ℚ с генератором omega19 -/
noncomputable def pb19 : PowerBasis ℚ K19 :=
  AdjoinRoot.powerBasis (K := ℚ) (f := f19) f19_ne_zero

lemma pb19_dim : pb19.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f19) f19_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f19_natDegree]

/-- ℚ-базис (1, omega19) поля K19 -/
noncomputable def bQ : Module.Basis (Fin 2) ℚ K19 := pb19.basis.reindex (finCongr pb19_dim)

lemma bQ_apply_zero : bQ 0 = (1 : K19) := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb19_dim).symm (0 : Fin 2) = ⟨0, by rw [pb19_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb19.basis_eq_pow]
  simp

lemma bQ_apply_one : bQ 1 = omega19 := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb19_dim).symm (1 : Fin 2) = ⟨1, by rw [pb19_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb19.basis_eq_pow, pow_one]
  change AdjoinRoot.root f19 = omega19
  rfl

/-- представление любого элемента K19 в базисе (1, ω) -/
lemma coord_two (z : K19) : ∃ u v : ℚ, z = u • (1 : K19) + v • omega19 := by
  refine ⟨bQ.repr z 0, bQ.repr z 1, ?_⟩
  calc
    z = ∑ i : Fin 2, bQ.repr z i • bQ i := (bQ.sum_repr z).symm
    _ = bQ.repr z 0 • bQ 0 + bQ.repr z 1 • bQ 1 := by rw [Fin.sum_univ_two]
    _ = bQ.repr z 0 • (1 : K19) + bQ.repr z 1 • omega19 := by rw [bQ_apply_zero, bQ_apply_one]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K19) + v • omega19 = algebraMap ℚ K19 u + algebraMap ℚ K19 v * omega19 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

-- =====================================================================
-- целость: рациональное, целое над ℤ, является целым
-- =====================================================================

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K19 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K19 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K19) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K19 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K19) = 0 := by
      have h1 := congrArg (algebraMap ℚ K19) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K19).comp (algebraMap ℤ ℚ) = algebraMap ℤ K19 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K19 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K19) (algebraMap ℚ K19 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K19, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K19 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K19 :=
  ⟨algebraMap ℚ K19 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K19) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K19) = algebraMap ℚ K19 (k : ℚ) := rfl

/-- (k : K19) = algebraMap ℚ K19 (k : ℚ), k : ℤ -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K19 (z : ℚ) = (z : K19) := by
  have hT : (algebraMap ℚ K19).comp (algebraMap ℤ ℚ) = algebraMap ℤ K19 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K19) : K19) = (k : K19) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K19) : K19) = (k : K19) := by
  rfl

/-- (int_elem k : 𝓞 K19) = (k : 𝓞 K19) -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K19) := by
  apply Subtype.ext
  change algebraMap ℚ K19 (k : ℚ) = ((k : 𝓞 K19) : K19)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

-- =====================================================================
-- 19v и 19v² целые ⇒ v целое (19 простое)
-- =====================================================================

/-- 19v и 19v² целые ⇒ v целое (19 простое) -/
lemma int_of_mul_sq_int19 {v : ℚ} (h19v : ∃ m : ℤ, (m : ℚ) = 19 * v)
    (h19v2 : ∃ n : ℤ, (n : ℚ) = 19 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h19v with ⟨m, hm⟩
  rcases h19v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((19 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (19 * v) ^ 2 := by rw [hm]
      _ = (19 : ℚ) * (19 * v ^ 2) := by ring
      _ = (19 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((19 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 19 * n := Rat.intCast_injective hqq
  have h19div : (19 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp19 : Nat.Prime 19 := by
    rw [Nat.prime_def_lt]
    constructor
    · norm_num
    · intro d hd hdiv
      interval_cases d <;> simp at hdiv ⊢
  have hdivnat : 19 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp19 m h19div
  have hdivz : (19 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (19 : ℚ) * (k : ℚ) = 19 * v := by
    have hkq' : ((19 * k : ℤ) : ℚ) = 19 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (19 : ℚ) ≠ 0) hkq

-- =====================================================================
-- (v·δ)^2 = -19·v², (v·δ)·δ = -19·v, где δ = 2ω−1
-- =====================================================================

/-- (v·δ)^2 = -19v² -/
lemma coord_sq_nineteen (v : ℚ) :
    (v • (2 * omega19 - 1)) ^ 2 = algebraMap ℚ K19 (-19 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K19 v * (2 * omega19 - 1)) ^ 2 =
        algebraMap ℚ K19 v ^ 2 * (2 * omega19 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K19 (v ^ 2) * (2 * omega19 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K19 (v ^ 2) * (-19 : K19) := by rw [two_omega19_sub_one_sq]
    _ = algebraMap ℚ K19 (v ^ 2) * algebraMap ℚ K19 (-19 : ℚ) := by
      rw [show (-19 : K19) = algebraMap ℚ K19 (-19 : ℚ) by norm_num]
    _ = algebraMap ℚ K19 (v ^ 2 * -19) := by rw [← map_mul]
    _ = algebraMap ℚ K19 (-19 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -19v -/
lemma coord_mul_delta19 (v : ℚ) :
    (v • (2 * omega19 - 1)) * (2 * omega19 - 1) = algebraMap ℚ K19 (-19 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K19 v * (2 * omega19 - 1)) * (2 * omega19 - 1) =
        algebraMap ℚ K19 v * ((2 * omega19 - 1) * (2 * omega19 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K19 v * (2 * omega19 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K19 v * (-19 : K19) := by rw [two_omega19_sub_one_sq]
    _ = algebraMap ℚ K19 v * algebraMap ℚ K19 (-19 : ℚ) := by
      rw [show (-19 : K19) = algebraMap ℚ K19 (-19 : ℚ) by norm_num]
    _ = algebraMap ℚ K19 (-19 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma19_sub_coord (u v : ℚ) :
    (u • (1 : K19) + v • omega19) - sigma19 (u • (1 : K19) + v • omega19) =
      v • (2 * omega19 - 1) := by
  rw [sigma19_coord]
  calc
    (u • (1 : K19) + v • omega19) - (u • (1 : K19) + v • (1 - omega19)) =
        v • omega19 - v • (1 - omega19) := by abel
    _ = v • (omega19 - (1 - omega19)) := by rw [← smul_sub]
    _ = v • (2 * omega19 - 1) := by congr 1; ring

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral19 {x0 : 𝓞 K19} {u v : ℚ}
    (hz : (x0 : K19) = u • (1 : K19) + v • omega19) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K19 := x0 - sigma19_int x0
  let d0 : 𝓞 K19 := (2 : 𝓞 K19) * omega19_int - 1
  have hy : (y0 : K19) = v • (2 * omega19 - 1) := by
    change (x0 : K19) - (sigma19_int x0 : K19) = v • (2 * omega19 - 1)
    change (x0 : K19) - sigma19 (x0 : K19) = v • (2 * omega19 - 1)
    rw [hz, sigma19_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K19) : K19) = algebraMap ℚ K19 (-19 * v ^ 2) := by
    change (y0 : K19) * (y0 : K19) = algebraMap ℚ K19 (-19 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_nineteen v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K19 (-19 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-19 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 19 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K19) : K19) = algebraMap ℚ K19 (-19 * v) := by
    change (y0 : K19) * (2 * omega19 - 1) = algebraMap ℚ K19 (-19 * v)
    rw [hy]
    exact coord_mul_delta19 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K19 (-19 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-19 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 19 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_int19 h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral19 {x0 : 𝓞 K19} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K19) = u • (1 : K19) + v • omega19) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K19 := x0 - int_elem k * omega19_int
  have ht : (t0 : K19) = algebraMap ℚ K19 u := by
    change (x0 : K19) - algebraMap ℚ K19 (k : ℚ) * omega19 = algebraMap ℚ K19 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K19 v = algebraMap ℚ K19 (k : ℚ) :=
      (congrArg (algebraMap ℚ K19) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K19 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω19) — ℤ-порождающая 𝓞 K19: каждый x = a + b·ω19, a,b ∈ ℤ -/
lemma integral_basis19 (x0 : 𝓞 K19) : ∃ a b : ℤ,
    (x0 : K19) = algebraMap ℚ K19 (a : ℚ) + algebraMap ℚ K19 (b : ℚ) * omega19 := by
  rcases coord_two (x0 : K19) with ⟨u, v, hz⟩
  rcases v_integer_of_integral19 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral19 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]

-- =====================================================================
-- след omega19^2 = -9
-- =====================================================================

/-- след omega19^2 равен -9 -/
lemma omega19_sq_trace : Algebra.trace ℚ K19 (omega19 ^ 2) = -9 := by
  have h5 : Algebra.trace ℚ K19 (5 : K19) = 10 := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K19) (x := (5 : ℚ))
    rw [show algebraMap ℚ K19 (5 : ℚ) = (5 : K19) by norm_num] at h
    rw [finrank_K19] at h
    norm_num at h
    exact h
  calc
    Algebra.trace ℚ K19 (omega19 ^ 2) = Algebra.trace ℚ K19 (omega19 - (5 : K19)) := by
      rw [omega19_sq]
    _ = Algebra.trace ℚ K19 omega19 - Algebra.trace ℚ K19 (5 : K19) := by
      rw [map_sub]
    _ = -9 := by
      rw [omega19_trace, h5]
      norm_num

-- =====================================================================
-- (1, omega19) — ℤ-базис 𝓞 K19: явный Basis (Fin 2) ℤ (𝓞 K19)
-- =====================================================================

/-- представление целого в 𝓞-терминах -/
lemma integral_basis19_internal (x0 : 𝓞 K19) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega19_int := by
  rcases integral_basis19 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K19) = (int_elem a : K19) + (int_elem b : K19) * omega19
  rw [hx]
  simp

/-- вектор базиса: i=0 → 1, i=1 → omega19_int -/
def basis19_vec (i : Fin 2) : 𝓞 K19 := if i = 0 then (1 : 𝓞 K19) else omega19_int

@[simp] lemma basis19_vec_zero : basis19_vec 0 = (1 : 𝓞 K19) := by
  simp [basis19_vec]

@[simp] lemma basis19_vec_one : basis19_vec 1 = omega19_int := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [basis19_vec, h]

/-- ℚ-независимость (1, ω) в K19 -/
lemma one_omega_indep_rat (a b : ℚ)
    (h : algebraMap ℚ K19 a + algebraMap ℚ K19 b * omega19 = 0) : a = 0 ∧ b = 0 := by
  let g : Fin 2 → ℚ := fun i => if i = 0 then a else b
  have hg : (∑ i : Fin 2, g i • bQ i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [g, Algebra.smul_def, bQ_apply_zero, bQ_apply_one]
    exact h
  have hlin := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) g hg
  refine ⟨?_, ?_⟩
  · simpa [g] using hlin 0
  · simpa [g] using hlin 1

/-- линейная независимость (1, ω) над ℤ в 𝓞 -/
lemma basis19_linearIndependent : LinearIndependent ℤ basis19_vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hz : (g 0 : 𝓞 K19) + (g 1 : 𝓞 K19) * omega19_int = 0 := by
    simpa [basis19_vec_zero, basis19_vec_one] using hg
  have hzK : ((g 0 : ℤ) : K19) + ((g 1 : ℤ) : K19) * omega19 = 0 := by
    have hzv := congrArg (fun t : 𝓞 K19 => (t : K19)) hz
    simpa [coe_intCast_ringOfIntegers] using hzv
  have hzKq : algebraMap ℚ K19 ((g 0 : ℤ) : ℚ) +
      algebraMap ℚ K19 ((g 1 : ℤ) : ℚ) * omega19 = 0 := by
    rw [← alg_rat_int (g 0), ← alg_rat_int (g 1)] at hzK
    exact hzK
  -- применение ℚ-независимости (1, ω) в K19:
  have hind := one_omega_indep_rat ((g 0 : ℤ) : ℚ) ((g 1 : ℤ) : ℚ) hzKq
  rcases hind with ⟨hga, hgb⟩
  have hg0 : g 0 = 0 := by exact_mod_cast hga
  have hg1 : g 1 = 0 := by exact_mod_cast hgb
  fin_cases i <;> assumption

/-- (1, omega19) порождает 𝓞 K19 как ℤ-модуль -/
lemma basis19_span : ⊤ ≤ Submodule.span ℤ (Set.range basis19_vec) := by
  intro x hx
  rcases integral_basis19_internal x with ⟨a, b, hxab⟩
  rw [hxab]
  rw [int_elem_eq_intCast a, int_elem_eq_intCast b]
  have hva : (a : 𝓞 K19) = a • basis19_vec 0 := by
    simp [basis19_vec_zero]
  have hvb : (b : 𝓞 K19) * omega19_int = b • basis19_vec 1 := by
    simp [basis19_vec_one]
  rw [hva, hvb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

/-- ℤ-базис кольца целых: b19 0 = 1, b19 1 = omega19_int -/
noncomputable def b19 : Module.Basis (Fin 2) ℤ (𝓞 K19) :=
  Module.Basis.mk basis19_linearIndependent basis19_span

lemma b19_apply_zero : b19 0 = (1 : 𝓞 K19) := by
  simpa [b19, basis19_vec_zero] using
    (Module.Basis.coe_mk basis19_linearIndependent basis19_span)

lemma b19_apply_one : b19 1 = omega19_int := by
  simpa [b19, basis19_vec_one] using
    (Module.Basis.coe_mk basis19_linearIndependent basis19_span)

-- =====================================================================
-- дискриминант: локализация ℤ-базиса и вычисление через следы
-- =====================================================================

/-- ℚ-базис K19 из ℤ-базиса 𝓞 (локализация) -/
noncomputable def b19Q : Module.Basis (Fin 2) ℚ K19 :=
  b19.localizationLocalization ℚ (nonZeroDivisors ℤ) K19

lemma b19Q_apply_zero : b19Q 0 = (1 : K19) := by
  rw [b19Q]
  simp [b19_apply_zero]

lemma b19Q_apply_one : b19Q 1 = omega19 := by
  rw [b19Q]
  simp [b19_apply_one]

/-- дискриминант ℚ-базиса b19Q равен -19 -/
lemma b19Q_discr : Algebra.discr ℚ b19Q = (-19 : ℚ) := by
  rw [Algebra.discr_def]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b19Q i) 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b19Q_apply_zero, trace19_one]
  have h01 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b19Q i) 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b19Q_apply_zero, b19Q_apply_one,
      omega19_trace]
  have h10 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b19Q i) 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b19Q_apply_zero, b19Q_apply_one,
      omega19_trace]
  have h11 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b19Q i) 1 1 = -9 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b19Q_apply_one]
    rw [← pow_two]
    exact omega19_sq_trace
  rw [h00, h11, h01, h10]
  norm_num

/-- дискриминант K19 равен -19 -/
lemma discr_K19 : NumberField.discr K19 = (-19 : ℤ) := by
  have hloc : (Algebra.discr ℤ b19 : ℚ) = Algebra.discr ℚ b19Q := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K19)
      (M := nonZeroDivisors ℤ) b19
    simpa [b19Q] using h.symm
  have hcast : ((Algebra.discr ℤ b19) : ℚ) = (-19 : ℚ) := by
    rw [hloc]
    exact b19Q_discr
  have hdiscZ : Algebra.discr ℤ b19 = (-19 : ℤ) := by
    exact_mod_cast hcast
  have heq := NumberField.discr_eq_discr (K := K19) b19
  rw [← heq]
  exact hdiscZ

-- =====================================================================
-- ФИНАЛ (res-ζ3): classNumber K19 = 1 через Galois-версию Минковского.
-- |discr| = 19 > π², но M K19 = (2/π)·√19 < 3: проверить только p = 2;
-- 2 инертен (Kummer–Dedekind): minpoly ℤ ω = X²−X+5, mod 2 = X²+X+1
-- неприводим степени 2 над F₂ ⟹ единственный простой P над (2) имеет
-- inertiaDeg = 2 ⟹ ⌊M K19⌋₊ = 2 < 2² = 4 ⟹ 𝓞 K19 — PID.
-- =====================================================================

/-- X^2 - X + 5 как многочлен над ℤ -/
abbrev pZ19 : ℤ[X] := X ^ 2 - X + (5 : ℤ[X])

/-- X^2 + X + 1 над F₂ (константа в C-форме): (minpoly ℤ ω) mod 2 -/
abbrev q2 : (ZMod 2)[X] := X ^ 2 + X + C (1 : ZMod 2)

-- =====================================================================
-- ШАГ A: nrRealPlaces K19 = 0, nrComplexPlaces K19 = 1 (образец WitnessP7)
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast19 (ρ : K19 →+* ℝ) (n : ℤ) : ρ (n : K19) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K19)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K19: (2·ω−1)² = −19 -/
lemma no_real_embedding19 (φ : K19 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K19 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega19 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega19 - 1))
  have hneg : ρ ((2 * omega19 - 1) ^ 2) = (-19 : ℝ) := by
    rw [two_omega19_sub_one_sq]
    rw [show (-19 : K19) = ((-19 : ℤ) : K19) by norm_num]
    simpa using (ringHom_intCast19 ρ (-19 : ℤ))
  linarith

/-- вещественных комплексных вложений K19 нет -/
instance realEmbedding_empty19 : IsEmpty
    {φ : K19 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding19 φ hφ⟩

/-- у K19 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero19 : NumberField.InfinitePlace.nrRealPlaces K19 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K19)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one19 : NumberField.InfinitePlace.nrComplexPlaces K19 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K19
  rw [nrRealPlaces_zero19, finrank_K19] at h
  omega

-- =====================================================================
-- ШАГ B: граница Минковского M K19 = (2/π)·√19 < 3 ⟹ ⌊M K19⌋₊ ≤ 2
-- =====================================================================

/-- M K19: граница Минковского (r₂ = 1, n = 2, |discr| = 19) -/
abbrev minkowskiM19 : ℝ :=
  (4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K19 *
    ((Nat.factorial (Module.finrank ℚ K19) /
        (Module.finrank ℚ K19) ^ (Module.finrank ℚ K19)) *
      √|NumberField.discr K19|)

/-- M K19 = (2/π)·√19 -/
lemma minkowskiM19_eq : minkowskiM19 = (2 / π) * √(19 : ℝ) := by
  rw [minkowskiM19]
  rw [nrComplexPlaces_one19, finrank_K19, discr_K19]
  norm_num [Nat.factorial]
  ring_nf

/-- M K19 > 0 -/
lemma minkowskiM19_pos : 0 < minkowskiM19 := by
  rw [minkowskiM19_eq]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) ((Real.sqrt_pos).2 (by norm_num))

/-- 9 < π² -/
lemma nine_lt_pi_sq19 : (9 : ℝ) < π ^ 2 := by
  have hp : 0 < π - 3 := sub_pos.mpr Real.pi_gt_three
  have hq : 0 < π + 3 := by linarith
  have hprod : 0 < (π - 3) * (π + 3) := mul_pos hp hq
  nlinarith

/-- M K19 < 3 -/
lemma minkowskiM19_lt_three : minkowskiM19 < 3 := by
  rw [minkowskiM19_eq]
  have hπ : 0 < π := Real.pi_pos
  have hsq : (√(19 : ℝ)) ^ 2 < ((3 / 2 : ℝ) * π) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19), mul_pow]
    nlinarith [nine_lt_pi_sq19]
  have hlt : √(19 : ℝ) < (3 / 2) * π := by
    have h1 := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (le_of_lt ((Real.sqrt_pos).2 (by norm_num))),
      abs_of_nonneg (le_of_lt (mul_pos (by norm_num) hπ))] at h1
    exact h1
  have hlt' : 2 * √(19 : ℝ) < 3 * π := by nlinarith
  rw [show (2 : ℝ) / π * √(19 : ℝ) = (2 * √(19 : ℝ)) / π by ring]
  exact (div_lt_iff₀ hπ).2 hlt'

/-- ⌊M K19⌋₊ ≤ 2 -/
lemma minkowskiM19_floor_le_two : ⌊minkowskiM19⌋₊ ≤ 2 := by
  have hfl3 : ⌊minkowskiM19⌋₊ < 3 :=
    (Nat.floor_lt (le_of_lt minkowskiM19_pos)).2 minkowskiM19_lt_three
  exact Nat.lt_succ_iff.mp hfl3

-- =====================================================================
-- ШАГ C: K19/ℚ — Galois (поле разложения сепарабельного f19)
-- =====================================================================

/-- f19 сепарабелен (характеристика 0) -/
lemma f19_separable : f19.Separable := Irreducible.separable f19_irreducible

/-- aeval ω f19 = 0 -/
lemma aeval_omega19_f19 : Polynomial.aeval (omega19 : K19) f19 = 0 := by
  calc
    Polynomial.aeval (omega19 : K19) f19 = omega19 ^ 2 - omega19 + (5 : K19) := by
      simp [f19]
      norm_num [Polynomial.aeval_def]
    _ = 0 := omega19_sq_sub

/-- ω — корень f19 -/
lemma omega19_rootSet : omega19 ∈ f19.rootSet K19 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f19_ne_zero, aeval_omega19_f19⟩

/-- 1 − ω — корень f19 -/
lemma conj19_rootSet : (1 - omega19 : K19) ∈ f19.rootSet K19 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f19_ne_zero, by
    simpa [Polynomial.aeval_def] using
      (sigma19_root_condition : f19.eval₂ (algebraMap ℚ K19) (1 - omega19) = 0)⟩

/-- K19 = ℚ[ω] -/
lemma omega19_adjoin_top : Algebra.adjoin ℚ ({omega19} : Set K19) = ⊤ := by
  refine Algebra.eq_top_iff.2 ?_
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
      exact (Algebra.adjoin_singleton_eq_range_aeval ℚ omega19).symm ▸
        ⟨p, AdjoinRoot.aeval_eq (R := ℚ) (f := f19) p⟩

/-- разложение f19 над K19 -/
lemma f19_map_eq_prod :
    f19.map (algebraMap ℚ K19) = (X - C (omega19 : K19)) * (X - C (1 - omega19)) := by
  have hL : f19.map (algebraMap ℚ K19) = (X ^ 2 - X + (5 : K19[X])) := by
    simp [f19]
  rw [hL]
  rw [show (5 : K19[X]) = C (5 : K19) by
    rw [show (5 : K19) = ((5 : ℕ) : K19) by norm_num]
    rw [show (5 : K19[X]) = ((5 : ℕ) : K19[X]) by norm_num]
    exact (Polynomial.C_eq_natCast (R := K19) (n := 5)).symm]
  have hsum : ((1 - omega19) + omega19 : K19) = 1 := by ring
  have hfac : (X - C (omega19 : K19)) * (X - C (1 - omega19)) = X ^ 2 - X + C (5 : K19) := by
    rw [show (X - C (omega19 : K19)) * (X - C (1 - omega19)) =
        X * X - X * (C ((1 - omega19) : K19) + C (omega19 : K19)) +
          C (omega19 : K19) * C ((1 - omega19) : K19) by ring]
    rw [← Polynomial.C_add]
    rw [← Polynomial.C_mul]
    rw [hsum, omega19_mul_conj]
    simp
    ring
  exact hfac.symm

/-- f19 — расщепляющий многочлен для K19/ℚ -/
instance f19_IsSplittingField : f19.IsSplittingField ℚ K19 := by
  refine ⟨?_, ?_⟩
  · rw [f19_map_eq_prod]
    exact (Splits.X_sub_C (omega19 : K19)).mul (Splits.X_sub_C (1 - omega19))
  · apply le_antisymm
    · exact le_top
    · have hmono : Algebra.adjoin ℚ ({omega19} : Set K19) ≤ Algebra.adjoin ℚ (f19.rootSet K19) := by
        exact Algebra.adjoin_mono (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact omega19_rootSet)
      rw [← omega19_adjoin_top]
      exact hmono

/-- K19/ℚ — Galois -/
instance : IsGalois ℚ K19 :=
  IsGalois.of_separable_splitting_field (F := ℚ) (E := K19) (p := f19) f19_separable

-- =====================================================================
-- ШАГ D: minpoly ℤ (omega19_int) = pZ19
-- =====================================================================

/-- minpoly ℚ ω = f19 -/
lemma minpolyQ_omega19 : minpoly ℚ (omega19 : K19) = f19 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K19) (x := omega19) (p := f19)
    f19_irreducible aeval_omega19_f19 f19_monic).symm

/-- aeval θ pZ19 = 0 в кольце целых -/
lemma aeval_theta_pZ19 : Polynomial.aeval (omega19_int : 𝓞 K19) pZ19 = 0 := by
  have hsub : (omega19_int : 𝓞 K19) ^ 2 - omega19_int + (5 : 𝓞 K19) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega19_sq_sub
  simpa [pZ19, Polynomial.aeval_def] using hsub

lemma pZ19_natDegree : pZ19.natDegree = 2 := by
  unfold pZ19
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (5 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (5 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (5 : ℤ[X]) = X ^ 2 + (-X + (5 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (5 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ19_monic : pZ19.Monic := by
  unfold Monic leadingCoeff
  rw [pZ19_natDegree]
  norm_num [pZ19, coeff_X_pow, coeff_X, coeff_C]

/-- θ = omega19_int цел над ℤ -/
lemma isIntegral_theta : IsIntegral ℤ (omega19_int : 𝓞 K19) := by
  exact ⟨pZ19, pZ19_monic, aeval_theta_pZ19⟩

/-- minpoly ℤ omega19_int = pZ19 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega19 : minpoly ℤ (omega19_int : 𝓞 K19) = pZ19 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K19) ℚ K19
    (s := omega19_int) isIntegral_theta
  have hmap : (minpoly ℤ (omega19_int : 𝓞 K19)).map (algebraMap ℤ ℚ) = f19 := by
    simpa [minpolyQ_omega19] using hfl.symm
  have hpZmap : pZ19.map (algebraMap ℤ ℚ) = f19 := by
    simp [pZ19, f19]
  have hmapeq : (minpoly ℤ (omega19_int : 𝓞 K19)).map (algebraMap ℤ ℚ) = pZ19.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega19_int : 𝓞 K19)).map (algebraMap ℤ ℚ) = f19 := hmap
      _ = pZ19.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ E: exponent(ω) = 1 (𝓞 K19 = ℤ[ω]), см. integral_basis19_internal
-- =====================================================================

/-- ℤ[omega19_int] = ⊤ -/
lemma adjoinZ_top_theta : Algebra.adjoin ℤ ({omega19_int} : Set (𝓞 K19)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis19_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K19) := Algebra.adjoin ℤ ({omega19_int} : Set (𝓞 K19))
  have hSt : omega19_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega19_int)
  have hScalar (k : ℤ) : (k : 𝓞 K19) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega19_one : RingOfIntegers.exponent (omega19_int : 𝓞 K19) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega19_int)).mpr adjoinZ_top_theta

-- =====================================================================
-- ШАГ F: q2 = X²+X+1 неприводим над F₂; pZ19 mod 2 = q2
-- =====================================================================

lemma q2_natDegree : q2.natDegree = 2 := by
  unfold q2
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  have hdeglin : (X + C (1 : ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 2))]
    · simp
    · simp
  rw [show X ^ 2 + X + C (1 : ZMod 2) = X ^ 2 + (X + C (1 : ZMod 2)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X + C (1 : ZMod 2))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

lemma q2_coeff0 : q2.coeff 0 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff1 : q2.coeff 1 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff2 : q2.coeff 2 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_monic : q2.Monic := by
  unfold Monic leadingCoeff
  rw [q2_natDegree]
  rw [q2_coeff2]

lemma q2_ne_zero : q2 ≠ 0 := q2_monic.ne_zero

/-- q2 не имеет корней в F₂ -/
lemma q2_no_root (x : ZMod 2) : q2.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 2 := ZMod.val_lt x
  interval_cases x.val <;> simp [q2] <;> try decide

lemma q2_irreducible : Irreducible (q2 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q2_natDegree]
    norm_num
  · intro x hx
    exact q2_no_root x (IsRoot.def.mp hx)

/-- pZ19 mod 2 = q2 -/
lemma pZ19_mod2 : map (Int.castRingHom (ZMod 2)) pZ19 = q2 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q2_coeff0]
    norm_num [pZ19, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn1 : n = 1
  · subst n
    rw [q2_coeff1]
    norm_num [pZ19, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [q2_coeff2]
    norm_num [pZ19, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ19.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ19_natDegree]; omega)
    have hz2 : q2.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2 ∈ monicFactorsMod ω 2 -/
lemma q2_mem_monicFactors : q2 ∈ RingOfIntegers.monicFactorsMod (omega19_int : 𝓞 K19) 2 := by
  change q2 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega19_int : 𝓞 K19)))).toFinset
  rw [minpolyZ_omega19]
  rw [pZ19_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q2_ne_zero]
  exact ⟨q2_irreducible, q2_monic, dvd_rfl⟩

-- =====================================================================
-- ШАГ G: Galois-теорема Минковского ⟹ PID ⟹ classNumber = 1
-- =====================================================================

/-- 𝓞 K19 — кольцо главных идеалов -/
lemma ringOfIntegers_PID_galois : IsPrincipalIdealRing (𝓞 K19) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K19) ?_
  intro p hp hpprime
  have hpIcc := Finset.mem_Icc.mp hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hfloor_le2 : ⌊minkowskiM19⌋₊ ≤ 2 := minkowskiM19_floor_le_two
  have hp_le_floor : p ≤ ⌊minkowskiM19⌋₊ := by
    simpa [minkowskiM19] using hpIcc.2
  have hp_le2 : p ≤ 2 := le_trans hp_le_floor hfloor_le2
  interval_cases p
  · exact (Nat.not_prime_one hpprime).elim
  · -- p = 2: Kummer–Dedekind даёт P над (2) с inertiaDeg = 2
    have hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega19_int : 𝓞 K19) := by
      rw [exponent_omega19_one]
      norm_num
    have hQmem2 : q2 ∈ RingOfIntegers.monicFactorsMod (omega19_int : 𝓞 K19) 2 := q2_mem_monicFactors
    let P0 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K19) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K19) (θ := omega19_int) (p := 2) hp2).symm
        ⟨q2, hQmem2⟩
    refine ⟨(P0 : Ideal (𝓞 K19)), P0.2, ?_⟩
    left
    have hfd : ((P0 : Ideal (𝓞 K19)).inertiaDeg ℤ) = 2 := by
      have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K19) (θ := omega19_int) (p := 2) hp2 (Q := q2) hQmem2
      rw [q2_natDegree] at h'
      simpa [P0] using h'
    rw [hfd]
    norm_num
    exact lt_of_le_of_lt hfloor_le2 (by norm_num : (2 : ℕ) < 4)

/-- classNumber K19 = 1 -/
theorem witness19_classNumber_one : NumberField.classNumber K19 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K19)).mpr ringOfIntegers_PID_galois

end WitnessP19
