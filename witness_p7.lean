import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Bounds

open scoped Polynomial NumberField Real
open Polynomial

noncomputable section

namespace WitnessP7

/-- f7 = X^2 - X + 2 : минимальный многочлен omega = (1+sqrt(-7))/2 -/
abbrev f7 : ℚ[X] := X ^ 2 - X + 2

lemma f7_natDegree : f7.natDegree = 2 := by
  unfold f7
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (2 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (2 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (2 : ℚ[X]) = X ^ 2 + (-X + (2 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (2 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f7_eval_ne_zero (x : ℚ) : f7.eval x ≠ 0 := by
  intro h
  simp [f7] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f7_ne_zero : f7 ≠ 0 := by
  intro h
  have hnd := f7_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f7_irreducible : Irreducible f7 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f7_natDegree]
    norm_num
  · intro x hx
    exact f7_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f7) := ⟨f7_irreducible⟩

/-- K7 = Q(omega), omega = (1+sqrt(-7))/2 -/
abbrev K7 : Type := AdjoinRoot f7

/-- omega : корень f7 в K7 -/
abbrev omega : K7 := AdjoinRoot.root f7

lemma omega_sq_sub : omega ^ 2 - omega + (2 : K7) = 0 := by
  have h := AdjoinRoot.eval₂_root f7
  simpa [f7, omega] using h

lemma omega_isIntegral : IsIntegral ℤ (omega : K7) := by
  refine ⟨X ^ 2 - X + (2 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 2 : ℤ[X])
    have hnd : (X ^ 2 - X + (2 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (2 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (2 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (2 : ℤ[X]) = X ^ 2 + (-X + (2 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (2 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega (X^2 - X + 2 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K7) omega (X ^ 2 - X + (2 : ℤ[X])) = 0
    simp [omega_sq_sub]

/-- omega как элемент кольца целых -/
def omega_int : 𝓞 K7 := ⟨omega, omega_isIntegral⟩

@[simp] lemma coe_omega_int : (omega_int : K7) = omega := rfl

lemma finrank_K7 : Module.finrank ℚ K7 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f7) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f7_natDegree

-- =====================================================================
-- Шаг: (1, omega) — ℤ-базис 𝓞 K7. Подготовительные леммы.
-- =====================================================================

lemma f7_monic : f7.Monic := by
  unfold f7 Monic leadingCoeff
  rw [f7_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f7_nextCoeff : f7.nextCoeff = (-1 : ℚ) := by
  unfold f7 Polynomial.nextCoeff
  rw [f7_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega^2 = omega - 2 -/
lemma omega_sq : omega ^ 2 = omega - (2 : K7) := by
  apply eq_sub_of_add_eq
  calc
    omega ^ 2 + 2 = (omega ^ 2 - omega + 2) + omega := by ring
    _ = omega := by rw [omega_sq_sub, zero_add]

/-- 1 - omega — второй корень f7 -/
lemma conj_root : (1 - omega) ^ 2 - (1 - omega) + (2 : K7) = 0 := by
  calc
    (1 - omega) ^ 2 - (1 - omega) + 2 = omega ^ 2 - omega + 2 := by ring
    _ = 0 := omega_sq_sub

/-- (2*omega - 1)^2 = -7 -/
lemma two_omega_sub_one_sq : (2 * omega - 1) ^ 2 = (-7 : K7) := by
  calc
    (2 * omega - 1) ^ 2 = 4 * omega ^ 2 - 4 * omega + 1 := by ring
    _ = 4 * (omega - 2) - 4 * omega + 1 := by rw [omega_sq]
    _ = -7 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace_one : Algebra.trace ℚ K7 (1 : K7) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K7) (x := (1 : ℚ))
  rw [show algebraMap ℚ K7 (1 : ℚ) = (1 : K7) by simp] at h
  rw [finrank_K7] at h
  norm_num at h
  exact h

/-- 1 - omega — корень f7 (условие для подъёма sigma) -/
lemma sigma_root_condition : f7.eval₂ (algebraMap ℚ K7) (1 - omega) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega) f7 = (1 - omega) ^ 2 - (1 - omega) + (2 : K7) := by
      simp [f7]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj_root

/-- нетривиальный автоморфизм колец K7: sigma(omega) = 1 - omega -/
noncomputable def sigmaRing : K7 →+* K7 :=
  AdjoinRoot.lift (algebraMap ℚ K7) (1 - omega) sigma_root_condition

@[simp] lemma sigmaRing_omega : sigmaRing omega = 1 - omega := by
  simp [sigmaRing, omega]

lemma sigmaRing_sq_omega : sigmaRing (sigmaRing omega) = omega := by
  calc
    sigmaRing (sigmaRing omega) = sigmaRing (1 - omega) := by rw [sigmaRing_omega]
    _ = 1 - (1 - omega) := by simp [sigmaRing_omega]
    _ = omega := by ring

/-- произведение сопряжённых: omega·(1-omega) = 2 (норма omega) -/
lemma omega_mul_conj : omega * (1 - omega) = (2 : K7) := by
  calc
    omega * (1 - omega) = omega - omega ^ 2 := by ring
    _ = omega - (omega - 2) := by rw [omega_sq]
    _ = 2 := by ring

-- =====================================================================
-- Трек res-b2: ℤ-базис (1, omega). След, сигма, координаты, ℚ/ℤ.
-- =====================================================================

/-- minpoly ℚ omega = f7 -/
lemma minpoly_omega : minpoly ℚ omega = f7 := by
  have hgen : omega = (AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero).gen := by
    simp [omega]
  rw [hgen]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := f7) f7_monic

/-- след ω = -(следующий коэффициент минимального многочлена) = -(-1) = 1 -/
lemma trace_omega : Algebra.trace ℚ K7 omega = 1 := by
  have hgen : (AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero).gen = omega := by
    simp [omega]
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K7)
    (pb := AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero)
  rw [hgen] at ht
  calc
    Algebra.trace ℚ K7 omega = -(minpoly ℚ omega).nextCoeff := ht
    _ = -f7.nextCoeff := by
      congr 1
      exact congrArg Polynomial.nextCoeff minpoly_omega
    _ = 1 := by rw [f7_nextCoeff]; norm_num

/-- след аддитивен -/
lemma trace_add (x y : K7) :
    Algebra.trace ℚ K7 (x + y) = Algebra.trace ℚ K7 x + Algebra.trace ℚ K7 y := by
  exact map_add (Algebra.trace ℚ K7) x y

/-- след однороден по ℚ-скалярам -/
lemma trace_smul (q : ℚ) (x : K7) :
    Algebra.trace ℚ K7 (q • x) = q • Algebra.trace ℚ K7 x := by
  exact map_smul (Algebra.trace ℚ K7) q x

/-- tr(q·1) = 2q -/
lemma trace_smul_one (q : ℚ) : Algebra.trace ℚ K7 (q • (1 : K7)) = 2 * q := by
  have hq : q • (1 : K7) = algebraMap ℚ K7 q := by
    rw [Algebra.smul_def]
    simp
  rw [hq]
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K7) (x := q)
  rw [finrank_K7] at h
  norm_num at h
  exact h

/-- tr(u·1 + v·ω) = 2u + v -/
lemma trace_coord (u v : ℚ) :
    Algebra.trace ℚ K7 (u • (1 : K7) + v • omega) = 2 * u + v := by
  rw [trace_add, trace_smul_one]
  rw [trace_smul, trace_omega]
  simp [smul_eq_mul]

/-- (целое) как элемент K7: algebraMap(z:ℚ) = (z : K7) -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K7 (z : ℚ) = (z : K7) := by
  have hT : (algebraMap ℚ K7).comp (algebraMap ℤ ℚ) = algebraMap ℤ K7 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- sigma фиксирует ℚ -/
lemma sigmaRing_algebraMap (q : ℚ) :
    sigmaRing (algebraMap ℚ K7 q) = algebraMap ℚ K7 q := by
  simpa [sigmaRing] using
    (AdjoinRoot.lift_of (f := f7) (i := algebraMap ℚ K7) (a := 1 - omega)
      (h := sigma_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigmaRing_smul (q : ℚ) (x : K7) : sigmaRing (q • x) = q • sigmaRing x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K7 => t * sigmaRing x) (sigmaRing_algebraMap q)

/-- sigma координатной записи -/
lemma sigmaRing_coord (u v : ℚ) :
    sigmaRing (u • (1 : K7) + v • omega) = u • (1 : K7) + v • (1 - omega) := by
  rw [map_add, sigmaRing_smul, sigmaRing_smul]
  rw [map_one, sigmaRing_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma_int (y : 𝓞 K7) : 𝓞 K7 :=
  ⟨sigmaRing (y : K7), map_isIntegral_int (f := sigmaRing) y.2⟩

@[simp] lemma coe_sigma_int (y : 𝓞 K7) : (sigma_int y : K7) = sigmaRing (y : K7) := rfl

/-- представление любого элемента K7 в базисе (1, ω) -/
lemma coord_two (z : K7) : ∃ u v : ℚ, z = u • (1 : K7) + v • omega := by
  let pb : PowerBasis ℚ K7 := AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero).dim = 2
    rw [AdjoinRoot.powerBasis_dim, f7_natDegree]
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ K7 := pb.basis.reindex e
  have hb0 : b 0 = (1 : K7) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omega := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root f7 = omega
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc
    z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K7) + b.repr z 1 • omega := by rw [hb0, hb1]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K7) + v • omega = algebraMap ℚ K7 u + algebraMap ℚ K7 v * omega := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K7 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K7 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K7) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K7 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K7) = 0 := by
      have h1 := congrArg (algebraMap ℚ K7) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K7).comp (algebraMap ℤ ℚ) = algebraMap ℤ K7 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K7 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K7) (algebraMap ℚ K7 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K7, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K7 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K7 :=
  ⟨algebraMap ℚ K7 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K7) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K7) = algebraMap ℚ K7 (k : ℚ) := rfl

/-- 7v и 7v² целые ⇒ v целое -/
lemma int_of_mul_sq_int {v : ℚ} (h7v : ∃ m : ℤ, (m : ℚ) = 7 * v)
    (h7v2 : ∃ n : ℤ, (n : ℚ) = 7 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h7v with ⟨m, hm⟩
  rcases h7v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((7 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (7 * v) ^ 2 := by rw [hm]
      _ = (7 : ℚ) * (7 * v ^ 2) := by ring
      _ = (7 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((7 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 7 * n := Rat.intCast_injective hqq
  have h7div : (7 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp7 : Nat.Prime 7 := by
    rw [Nat.prime_def_lt]
    constructor
    · norm_num
    · intro d hd hdiv
      interval_cases d <;> simp at hdiv ⊢
  have hdivnat : 7 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp7 m h7div
  have hdivz : (7 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (7 : ℚ) * (k : ℚ) = 7 * v := by
    have hkq' : ((7 * k : ℤ) : ℚ) = 7 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (7 : ℚ) ≠ 0) hkq

/-- (v·δ)^2 = -7v² -/
lemma coord_sq_seven (v : ℚ) :
    (v • (2 * omega - 1)) ^ 2 = algebraMap ℚ K7 (-7 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K7 v * (2 * omega - 1)) ^ 2 =
        algebraMap ℚ K7 v ^ 2 * (2 * omega - 1) ^ 2 := by ring
    _ = algebraMap ℚ K7 (v ^ 2) * (2 * omega - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K7 (v ^ 2) * (-7 : K7) := by rw [two_omega_sub_one_sq]
    _ = algebraMap ℚ K7 (v ^ 2) * algebraMap ℚ K7 (-7 : ℚ) := by
      rw [show (-7 : K7) = algebraMap ℚ K7 (-7 : ℚ) by
        norm_num]
    _ = algebraMap ℚ K7 (v ^ 2 * -7) := by rw [← map_mul]
    _ = algebraMap ℚ K7 (-7 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -7v -/
lemma coord_mul_delta (v : ℚ) :
    (v • (2 * omega - 1)) * (2 * omega - 1) = algebraMap ℚ K7 (-7 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K7 v * (2 * omega - 1)) * (2 * omega - 1) =
        algebraMap ℚ K7 v * ((2 * omega - 1) * (2 * omega - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K7 v * (2 * omega - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K7 v * (-7 : K7) := by rw [two_omega_sub_one_sq]
    _ = algebraMap ℚ K7 v * algebraMap ℚ K7 (-7 : ℚ) := by
      rw [show (-7 : K7) = algebraMap ℚ K7 (-7 : ℚ) by norm_num]
    _ = algebraMap ℚ K7 (-7 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma_sub_coord (u v : ℚ) :
    (u • (1 : K7) + v • omega) - sigmaRing (u • (1 : K7) + v • omega) =
      v • (2 * omega - 1) := by
  rw [sigmaRing_coord]
  calc
    (u • (1 : K7) + v • omega) - (u • (1 : K7) + v • (1 - omega)) =
        v • omega - v • (1 - omega) := by abel
    _ = v • (omega - (1 - omega)) := by rw [← smul_sub]
    _ = v • (2 * omega - 1) := by congr 1; ring

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral {x0 : 𝓞 K7} {u v : ℚ}
    (hz : (x0 : K7) = u • (1 : K7) + v • omega) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K7 := x0 - sigma_int x0
  let d0 : 𝓞 K7 := (2 : 𝓞 K7) * omega_int - 1
  have hy : (y0 : K7) = v • (2 * omega - 1) := by
    change (x0 : K7) - (sigma_int x0 : K7) = v • (2 * omega - 1)
    change (x0 : K7) - sigmaRing (x0 : K7) = v • (2 * omega - 1)
    rw [hz, sigma_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K7) : K7) = algebraMap ℚ K7 (-7 * v ^ 2) := by
    change (y0 : K7) * (y0 : K7) = algebraMap ℚ K7 (-7 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_seven v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K7 (-7 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-7 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 7 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K7) : K7) = algebraMap ℚ K7 (-7 * v) := by
    change (y0 : K7) * (2 * omega - 1) = algebraMap ℚ K7 (-7 * v)
    rw [hy]
    exact coord_mul_delta v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K7 (-7 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-7 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 7 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_int h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral {x0 : 𝓞 K7} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K7) = u • (1 : K7) + v • omega) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K7 := x0 - int_elem k * omega_int
  have ht : (t0 : K7) = algebraMap ℚ K7 u := by
    change (x0 : K7) - algebraMap ℚ K7 (k : ℚ) * omega = algebraMap ℚ K7 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K7 v = algebraMap ℚ K7 (k : ℚ) :=
      (congrArg (algebraMap ℚ K7) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K7 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω) — ℤ-порождающая 𝓞 K7: каждый x = a + b·ω, a,b ∈ ℤ -/
lemma integral_basis (x0 : 𝓞 K7) : ∃ a b : ℤ,
    (x0 : K7) = algebraMap ℚ K7 (a : ℚ) + algebraMap ℚ K7 (b : ℚ) * omega := by
  rcases coord_two (x0 : K7) with ⟨u, v, hz⟩
  rcases v_integer_of_integral (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]

-- =====================================================================
-- ШАГ 1: ℤ-базис 𝓞 K7: b7 = (1, ω)
-- =====================================================================

/-- 1 цело над ℤ как элемент K7 -/
lemma one_isIntegral : IsIntegral ℤ (1 : K7) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := K7) (x := (1 : ℤ)))

/-- 1 как элемент 𝓞 K7 -/
def Oe0 : 𝓞 K7 := ⟨(1 : K7), one_isIntegral⟩

@[simp] lemma coe_Oe0 : (Oe0 : K7) = 1 := rfl

/-- ℤ-скаляр на 𝓞-элементе при вложении в K7: n•⟨x,h⟩ ↦ algebraMap ℚ (n) * x -/
lemma coe_zsmul (n : ℤ) (x : 𝓞 K7) :
    (((n : ℤ) • x : 𝓞 K7) : K7) = algebraMap ℚ K7 (n : ℚ) * (x : K7) := by
  have hx : IsIntegral ℤ (x : K7) := x.2
  change (((n : ℤ) • (x : 𝓞 K7) : 𝓞 K7) : K7) = algebraMap ℚ K7 (n : ℚ) * (x : K7)
  rw [Algebra.smul_def]
  change ((algebraMap ℤ (𝓞 K7) n * x : 𝓞 K7) : K7) = algebraMap ℚ K7 (n : ℚ) * (x : K7)
  rw [show (algebraMap ℤ (𝓞 K7) n * x : 𝓞 K7) = ⟨algebraMap ℤ K7 n * (x : K7), by
        exact IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := K7) (x := n)) hx⟩ by
      rfl]
  change algebraMap ℤ K7 n * (x : K7) = algebraMap ℚ K7 (n : ℚ) * (x : K7)
  congr 1

/-- ℤ-скаляр на 1 при вложении -/
lemma coe_zsmul_Oe0 (n : ℤ) : (((n : ℤ) • Oe0 : 𝓞 K7) : K7) = algebraMap ℚ K7 (n : ℚ) := by
  rw [coe_zsmul, coe_Oe0, mul_one]

/-- ℤ-скаляр на ω при вложении -/
lemma coe_zsmul_omega (n : ℤ) :
    (((n : ℤ) • omega_int : 𝓞 K7) : K7) = algebraMap ℚ K7 (n : ℚ) * omega := by
  rw [coe_zsmul, coe_omega_int]

/-- ℤ- и ℚ-действия на K7 согласованы: (n:ℤ)•x = (n:ℚ)•x -/
lemma zsmul_eq_rat (n : ℤ) (x : K7) : (n : ℤ) • x = (n : ℚ) • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- вложение 𝓞 K7 → K7 как ℤ-линейное отображение -/
def coeZLin : 𝓞 K7 →ₗ[ℤ] K7 where
  toFun x := (x : K7)
  map_add' := by intro x y; rfl
  map_smul' := by
    intro n x
    rw [coe_zsmul, zsmul_eq_rat, Algebra.smul_def]
    rfl

/-- семейство векторов ℤ-базиса (1, ω) в 𝓞 K7 -/
def b7vec (i : Fin 2) : 𝓞 K7 := ![Oe0, omega_int] i

@[simp] lemma b7vec_zero : b7vec 0 = Oe0 := by simp [b7vec]
@[simp] lemma b7vec_one : b7vec 1 = omega_int := by simp [b7vec]

/-- ℚ-линейная независимость (1, ω) в K7 -/
lemma linIndep_Q_one_omega : LinearIndependent ℚ (fun i : Fin 2 => ![((1 : K7)), omega] i) := by
  let pb : PowerBasis ℚ K7 := AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f7) f7_ne_zero).dim = 2
    rw [AdjoinRoot.powerBasis_dim, f7_natDegree]
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ K7 := pb.basis.reindex e
  have hb0 : b 0 = (1 : K7) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omega := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root f7 = omega
    rfl
  have hfun : (fun i : Fin 2 => ![((1 : K7)), omega] i) = (fun i : Fin 2 => b i) := by
    funext i
    fin_cases i <;> simp [hb0, hb1]
  rw [hfun]
  exact b.linearIndependent

/-- ℚ-соотношение между 1 и ω тривиально -/
lemma q_coord_eq_zero {u v : ℚ} (h : u • (1 : K7) + v • omega = 0) : u = 0 ∧ v = 0 := by
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : K7)), omega] i) i) = 0 := by
    change (∑ i : Fin 2, (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : K7)), omega] i) i) = 0
    rw [Fin.sum_univ_two]
    simpa using h
  have hLI : ∀ (s : Finset (Fin 2)) (g : Fin 2 → ℚ),
      (∑ i ∈ s, g i • (fun i : Fin 2 => ![((1 : K7)), omega] i) i) = 0 →
        ∀ i ∈ s, g i = 0 :=
    (linearIndependent_iff'.1 linIndep_Q_one_omega)
  let g : Fin 2 → ℚ := fun i => ![u, v] i
  have hg0 : g 0 = 0 := hLI Finset.univ g hsum 0 (by simp)
  have hg1 : g 1 = 0 := hLI Finset.univ g hsum 1 (by simp)
  exact ⟨by simpa [g] using hg0, by simpa [g] using hg1⟩

/-- ℤ-соотношение между 1 и ω тривиально -/
lemma z_coord_eq_zero {a b : ℤ} (h : (a : ℤ) • (1 : K7) + (b : ℤ) • omega = 0) :
    a = 0 ∧ b = 0 := by
  have hQ : (a : ℚ) • (1 : K7) + (b : ℚ) • omega = 0 := by
    rw [← zsmul_eq_rat a (1 : K7), ← zsmul_eq_rat b omega]
    exact h
  rcases q_coord_eq_zero hQ with ⟨ha, hb⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- ℤ-линейная независимость семейства (1,ω), смотрящего в K7 -/
lemma linIndep_Z_coe : LinearIndependent ℤ (fun i : Fin 2 => (b7vec i : K7)) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro f g hfg
  have hz : (∑ i : Fin 2, (f - g) i • (b7vec i : K7)) = 0 := by
    have hL : Fintype.linearCombination ℤ (fun i : Fin 2 => (b7vec i : K7)) (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    rw [Fintype.linearCombination_apply] at hL
    exact hL
  rw [Fin.sum_univ_two] at hz
  have hz' : ((f - g) 0 : ℤ) • (1 : K7) + ((f - g) 1 : ℤ) • omega = 0 := by
    simpa [b7vec] using hz
  rcases z_coord_eq_zero hz' with ⟨h0, h1⟩
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h0)
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h1)

/-- (Oe0, omega_int) ℤ-линейно независимы в 𝓞 K7 -/
lemma linIndep_b7vec : LinearIndependent ℤ b7vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzK : ((g 0 : ℤ) • (1 : K7) + (g 1 : ℤ) • omega) = 0 := by
    have hco := congrArg (fun t : 𝓞 K7 => (t : K7)) hg
    simpa [b7vec, coe_Oe0, coe_omega_int] using hco
  rcases z_coord_eq_zero hzK with ⟨h0, h1⟩
  fin_cases i <;> assumption

/-- 𝓞 K7 порождается (Oe0, omega_int) как ℤ-модуль -/
lemma span_b7vec_top : ⊤ ≤ Submodule.span ℤ (Set.range b7vec) := by
  intro x hx
  rcases integral_basis x with ⟨a, b, hz⟩
  have hspan0 : (a : ℤ) • Oe0 ∈ Submodule.span ℤ (Set.range b7vec) := by
    exact Submodule.smul_mem _ (a : ℤ) (Submodule.subset_span ⟨0, by simp [b7vec]⟩)
  have hspan1 : (b : ℤ) • omega_int ∈ Submodule.span ℤ (Set.range b7vec) := by
    exact Submodule.smul_mem _ (b : ℤ) (Submodule.subset_span ⟨1, by simp [b7vec]⟩)
  have hsum : (a : ℤ) • Oe0 + (b : ℤ) • omega_int ∈ Submodule.span ℤ (Set.range b7vec) :=
    Submodule.add_mem _ hspan0 hspan1
  have hxeq : x = (a : ℤ) • Oe0 + (b : ℤ) • omega_int := by
    apply Subtype.ext
    calc
      (x : K7) = algebraMap ℚ K7 (a : ℚ) + algebraMap ℚ K7 (b : ℚ) * omega := hz
      _ = (((a : ℤ) • Oe0 : 𝓞 K7) : K7) + (((b : ℤ) • omega_int : 𝓞 K7) : K7) := by
        rw [coe_zsmul_Oe0, coe_zsmul_omega]
      _ = (((a : ℤ) • Oe0 + (b : ℤ) • omega_int : 𝓞 K7) : K7) := by
        simp
  exact hxeq ▸ hsum

/-- (1, ω) — ℤ-базис 𝓞 K7 -/
noncomputable def b7 : Module.Basis (Fin 2) ℤ (𝓞 K7) :=
  Module.Basis.mk linIndep_b7vec span_b7vec_top

@[simp] lemma b7_zero : b7 0 = Oe0 := by
  simp [b7, Module.Basis.mk_apply, b7vec]
@[simp] lemma b7_one : b7 1 = omega_int := by
  simp [b7, Module.Basis.mk_apply, b7vec]

-- =====================================================================
-- ШАГ 2: discr K7 = -7
-- =====================================================================

/-- tr(ω²) = −3 -/
lemma trace_omega_sq : Algebra.trace ℚ K7 (omega ^ 2) = -3 := by
  rw [omega_sq, map_sub]
  have h2 : (2 : K7) = (2 : ℚ) • (1 : K7) := by
    rw [Algebra.smul_def, mul_one]
    norm_num
  rw [h2, trace_smul_one, trace_omega]
  norm_num

/-- tr(ω·ω) = −3 -/
lemma trace_omega_mul : Algebra.trace ℚ K7 (omega * omega) = -3 := by
  rw [← pow_two]
  exact trace_omega_sq

/-- локализация ℤ-базиса b7 — ℚ-базис K7 -/
noncomputable def b7Q : Module.Basis (Fin 2) ℚ K7 :=
  b7.localizationLocalization ℚ (nonZeroDivisors ℤ) K7

@[simp] lemma b7Q_zero : b7Q 0 = (1 : K7) := by
  simp [b7Q]
@[simp] lemma b7Q_one : b7Q 1 = omega := by
  simp [b7Q]

/-- discr ℚ (1,ω) = det [[2,1],[1,-3]] = -7 -/
lemma discrQ_b7Q : Algebra.discr ℚ b7Q = -7 := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [b7Q_zero, b7Q_one, trace_one, trace_omega, trace_omega_mul]
  norm_num

/-- discr ℤ-базиса b7 равен −7 (через локализацию) -/
lemma discrZ_b7 : Algebra.discr ℤ b7 = -7 := by
  have hloc : (Algebra.discr ℤ b7 : ℚ) = Algebra.discr ℚ b7Q := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K7)
      (M := nonZeroDivisors ℤ) b7
    simpa [b7Q] using h.symm
  have hd : (Algebra.discr ℤ b7 : ℚ) = -7 := by
    rw [hloc, discrQ_b7Q]
  refine Rat.intCast_injective ?_
  simpa using hd

/-- абсолютный дискриминант K7 равен −7 -/
lemma discr_neg_seven : NumberField.discr K7 = -7 := by
  exact ((NumberField.discr_eq_discr (K := K7) b7).symm.trans discrZ_b7)

/-- |discr K7| = 7 -/
lemma abs_discr_seven : |(NumberField.discr K7 : ℝ)| = 7 := by
  rw [discr_neg_seven]
  norm_num

-- =====================================================================
-- ШАГ 3: nrComplexPlaces K7 = 1 и граница Минковского
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast (ρ : K7 →+* ℝ) (n : ℤ) : ρ (n : K7) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K7)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K7 (так как (2ω−1)² = −7) -/
lemma no_real_embedding (φ : K7 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K7 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega - 1))
  have hneg : ρ ((2 * omega - 1) ^ 2) = (-7 : ℝ) := by
    rw [two_omega_sub_one_sq]
    rw [show (-7 : K7) = ((-7 : ℤ) : K7) by norm_num]
    simpa using (ringHom_intCast ρ (-7 : ℤ))
  linarith

/-- вещественных комплексных вложений нет -/
instance realEmbedding_empty : IsEmpty
    {φ : K7 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding φ hφ⟩

/-- у K7 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero : NumberField.InfinitePlace.nrRealPlaces K7 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K7)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one : NumberField.InfinitePlace.nrComplexPlaces K7 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K7
  rw [nrRealPlaces_zero, finrank_K7] at h
  omega

/-- 9 < π² -/
lemma nine_lt_pi_sq : (9 : ℝ) < Real.pi ^ 2 := by
  have hp : 0 < Real.pi - 3 := sub_pos.mpr Real.pi_gt_three
  have hq : 0 < Real.pi + 3 := by linarith
  have hprod : 0 < (Real.pi - 3) * (Real.pi + 3) := mul_pos hp hq
  nlinarith

/-- 7 < π² -/
lemma seven_lt_pi_sq : (7 : ℝ) < Real.pi ^ 2 := by
  nlinarith [nine_lt_pi_sq]

/-- граница Минковского выполнена: |discr K7| < π² -/
lemma minkowski_bound_lt :
    |NumberField.discr K7| <
      (2 * (π / 4) ^ NumberField.InfinitePlace.nrComplexPlaces K7 *
        ((Module.finrank ℚ K7) ^ (Module.finrank ℚ K7) /
          Nat.factorial (Module.finrank ℚ K7))) ^ 2 := by
  rw [discr_neg_seven, nrComplexPlaces_one, finrank_K7]
  norm_num
  ring_nf
  exact seven_lt_pi_sq

-- =====================================================================
-- ШАГИ 4–5: 𝓞 K7 — PID, classNumber K7 = 1
-- =====================================================================

/-- 𝓞 K7 — кольцо главных идеалов (Минковский) -/
lemma ringOfIntegers_PID : IsPrincipalIdealRing (𝓞 K7) := by
  exact RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt (K := K7) minkowski_bound_lt

/-- classNumber K7 = 1: безусловный свидетель для p = 7 -/
theorem witness7_classNumber_one : NumberField.classNumber K7 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K7)).mpr ringOfIntegers_PID

end WitnessP7
