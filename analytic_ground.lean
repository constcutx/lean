import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# analytic_ground.lean — блок E-A: ЗАЗЕМЛЕНИЕ аналитической части (заготовки W-A/W-B/W-D)

Задача E-A из ath/docs/ROADMAP_MULTIMACHINE.md: classNumber/дискриминант для
ℚ(√−p) как NumberField (AdjoinRoot (X²−X+c), c = (1+p)/4), и фундамент для
факторизации ζ_{K} = ζ·L(χ_{−p}) (эйлеровы произведения).

## Что заземлено в этом файле (rc=0, 0 sorry/axiom)

1. **Параметризация**: `cOfP p = (1+p)/4`, `fQuad c = X²−X+C c`,
   `KQuad c = AdjoinRoot (fQuad c)`, `omegaQuad c` — корень. Связь
   `1 − 4·cOfP p = −p` (доказана: `one_sub_four_cOfP`), т.е. в KQuad (cOfP p)
   выполнено `(2ω−1)² = 1 − 4c` (`two_mul_omegaQuad_sub_one_sq`), что при
   c = cOfP p даёт «(2ω−1)² = −p».
   Инстанс NumberField: NumberField/Basic.lean:445:
   `instance {f : Polynomial ℚ} [Fact (Irreducible f)] : NumberField (AdjoinRoot f)`
   (пример использования ниже — K11).

2. **K11 = ℚ(ω11), ω11 = (1+√−11)/2**: ПОЛНОЕ доказательство
   `discr_K11 : NumberField.discr K11 = -11` (новое; образец — witness_p23.lean,
   discr_K23; стиль: ℚ-базис (1,ω11) + (1,ω11) — ℤ-базис 𝓞 K11 + матрица следов).
   Аналогичные факты УЖЕ доказаны: p=7 — witness_p7.lean (`discr_K7`),
   p=19 — witness_p19.lean (`discr_K19`), p=23 — witness_p23.lean (`discr_K23`);
   сюда не импортируем (тяжёлые цепочки), ссылки в комментариях.

3. **Характер χ_{−p}**: `chi_p p : DirichletCharacter ℂ p` — квадратичный
   характер через `quadraticChar (ZMod p) : MulChar (ZMod p) ℤ`
   (LegendreSymbol/QuadraticChar/Basic.lean); `legendreSym p a = quadraticChar
   (ZMod p) a` (LegendreSymbol/Basic.lean:109). Доказано: `chi_p_neg_one` —
   при p % 4 = 3 значение χ(−1) = −1 (через `legendreSym.at_neg_one` +
   `ZMod.χ₄_nat_three_mod_four`).

4. **#check-отчёт** (секция §4): точные имена mathlib:
   `NumberField.dedekindZeta`, `NumberField.dedekindZeta_residue`,
   `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`
   (NumberField/DedekindZeta.lean), `DirichletCharacter.LFunction`,
   `LFunction_eq_LSeries`, `LFunction_modOne_eq`, `completedLFunction`,
   `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`
   (LSeries/DirichletContinuation.lean), `riemannZeta` (LSeries/RiemannZeta.lean),
   `legendreSym`, `quadraticChar`, `ZMod.χ₄`.

5. **Цели E-A..E-D** (формулировки в комментариях, секция §5) — что доказывать
   дальше и какими леммами mathlib (см. SWARM_HANDOFF_v2 §5б: W-A..W-F).

Все #check и теоремы ниже компилируются; незавершённые цели — только в
комментариях (в файле НЕТ теорем-заглушек, sorry, admit, axiom).
-/

open scoped Polynomial NumberField Matrix
open Polynomial

noncomputable section

namespace AnalyticGround

-- =====================================================================
-- §1. Параметризация: c(p) = (1+p)/4, K_p = AdjoinRoot (X²−X+c(p))
-- =====================================================================

/-- c(p) = (1+p)/4 : ℚ — константа многочлена X²−X+c для p ≡ 3 (mod 4). -/
def cOfP (p : ℕ) : ℚ := (((p + 1 : ℕ) : ℚ) / 4)

/-- (p+1)/4 для конкретных p ≡ 3 (mod 4) -/
lemma cOfP_eq_7 : cOfP 7 = 2 := by norm_num [cOfP]

lemma cOfP_eq_11 : cOfP 11 = 3 := by norm_num [cOfP]

lemma cOfP_eq_19 : cOfP 19 = 5 := by norm_num [cOfP]

lemma cOfP_eq_23 : cOfP 23 = 6 := by norm_num [cOfP]

/-- 1 − 4·c(p) = −p : дискриминант (2ω−1)² при c = c(p) равен −p. -/
lemma one_sub_four_cOfP (p : ℕ) : 1 - 4 * cOfP p = -((p : ℚ)) := by
  unfold cOfP
  field_simp
  rw [Nat.cast_add]
  ring

/-- f_c = X² − X + c : минимальный многочлен ω_c = (1+√(1−4c))/2 -/
abbrev fQuad (c : ℚ) : ℚ[X] := X ^ 2 - X + C c

/-- K_c = ℚ(ω_c) как NumberField (инстанс при [Fact (Irreducible (fQuad c))],
    см. NumberField/Basic.lean:445). -/
abbrev KQuad (c : ℚ) : Type := AdjoinRoot (fQuad c)

/-- ω_c : корень fQuad c в KQuad c -/
abbrev omegaQuad (c : ℚ) : KQuad c := AdjoinRoot.root (fQuad c)

/-- ω_c² − ω_c + c = 0 -/
lemma omegaQuad_sq_sub (c : ℚ) :
    omegaQuad c ^ 2 - omegaQuad c + algebraMap ℚ (KQuad c) c = 0 := by
  have h := AdjoinRoot.eval₂_root (fQuad c)
  simpa [fQuad, omegaQuad] using h

/-- ω_c² = ω_c − c -/
lemma omegaQuad_sq (c : ℚ) :
    omegaQuad c ^ 2 = omegaQuad c - algebraMap ℚ (KQuad c) c := by
  apply eq_sub_of_add_eq
  calc
    omegaQuad c ^ 2 + algebraMap ℚ (KQuad c) c =
        (omegaQuad c ^ 2 - omegaQuad c + algebraMap ℚ (KQuad c) c) + omegaQuad c := by
      ring
    _ = omegaQuad c := by rw [omegaQuad_sq_sub, zero_add]

/-- (2·ω_c − 1)² = 1 − 4c; при c = cOfP p это «−p» (см. one_sub_four_cOfP),
    в §2 для p = 11 доказано явно: (2ω11−1)² = −11. -/
lemma two_mul_omegaQuad_sub_one_sq (c : ℚ) :
    (2 * omegaQuad c - 1) ^ 2 =
      (1 : KQuad c) - (4 : KQuad c) * algebraMap ℚ (KQuad c) c := by
  calc
    (2 * omegaQuad c - 1) ^ 2 = 4 * omegaQuad c ^ 2 - 4 * omegaQuad c + 1 := by ring
    _ = 4 * (omegaQuad c - algebraMap ℚ (KQuad c) c) - 4 * omegaQuad c + 1 := by
      rw [omegaQuad_sq]
    _ = (1 : KQuad c) - (4 : KQuad c) * algebraMap ℚ (KQuad c) c := by ring

/-- сопряжённый корень: 1 − ω_c тоже корень fQuad c (σ(ω_c) = 1 − ω_c,
    конструкция σ_c для NumberField-полей — см. §2: sigma11) -/
lemma conjQuad_root (c : ℚ) :
    (1 - omegaQuad c) ^ 2 - (1 - omegaQuad c) + algebraMap ℚ (KQuad c) c = 0 := by
  calc
    (1 - omegaQuad c) ^ 2 - (1 - omegaQuad c) + algebraMap ℚ (KQuad c) c =
        omegaQuad c ^ 2 - omegaQuad c + algebraMap ℚ (KQuad c) c := by
      ring
    _ = 0 := omegaQuad_sq_sub c

-- =====================================================================
-- §2. K11 = ℚ(ω11), ω11 = (1+√−11)/2, ω11² − ω11 + 3 = 0, c = 3 = cOfP 11.
-- Цель: NumberField.discr K11 = -11 (перенос witness_p23: discr_K23, p: 23→11).
-- =====================================================================

/-- f11 = X^2 - X + 3 : минимальный многочлен omega11 = (1+sqrt(-11))/2 -/
abbrev f11 : ℚ[X] := X ^ 2 - X + 3

lemma f11_natDegree : f11.natDegree = 2 := by
  unfold f11
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (3 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (3 : ℚ[X]) = X ^ 2 + (-X + (3 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f11_eval_ne_zero (x : ℚ) : f11.eval x ≠ 0 := by
  intro h
  simp [f11] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f11_ne_zero : f11 ≠ 0 := by
  intro h
  have hnd := f11_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f11_irreducible : Irreducible f11 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f11_natDegree]
    norm_num
  · intro x hx
    exact f11_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f11) := ⟨f11_irreducible⟩

/-- K11 = Q(omega11), omega11 = (1+sqrt(-11))/2 -/
abbrev K11 : Type := AdjoinRoot f11

/-- omega11 : корень f11 в K11 -/
abbrev omega11 : K11 := AdjoinRoot.root f11

lemma omega11_sq_sub : omega11 ^ 2 - omega11 + (3 : K11) = 0 := by
  have h := AdjoinRoot.eval₂_root f11
  simpa [f11, omega11] using h

lemma omega11_isIntegral : IsIntegral ℤ (omega11 : K11) := by
  refine ⟨X ^ 2 - X + (3 : ℤ[X]), ?_, ?_⟩
  · have hnd : (X ^ 2 - X + (3 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (3 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (3 : ℤ[X]) = X ^ 2 + (-X + (3 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · change eval₂ (algebraMap ℤ K11) omega11 (X ^ 2 - X + (3 : ℤ[X])) = 0
    simp [omega11_sq_sub]

/-- omega11 как элемент кольца целых -/
def omega11_int : 𝓞 K11 := ⟨omega11, omega11_isIntegral⟩

@[simp] lemma coe_omega11_int : (omega11_int : K11) = omega11 := rfl

lemma finrank_K11 : Module.finrank ℚ K11 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f11) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f11_natDegree

-- =====================================================================
-- (1, omega11) — ℤ-базис 𝓞 K11: подготовительные леммы (порт witness_p23).
-- =====================================================================

lemma f11_monic : f11.Monic := by
  unfold f11 Monic leadingCoeff
  rw [f11_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f11_nextCoeff : f11.nextCoeff = (-1 : ℚ) := by
  unfold f11 Polynomial.nextCoeff
  rw [f11_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega11^2 = omega11 - 3 -/
lemma omega11_sq : omega11 ^ 2 = omega11 - (3 : K11) := by
  apply eq_sub_of_add_eq
  calc
    omega11 ^ 2 + 3 = (omega11 ^ 2 - omega11 + 3) + omega11 := by ring
    _ = omega11 := by rw [omega11_sq_sub, zero_add]

/-- 1 - omega11 — второй корень f11 -/
lemma conj11_root : (1 - omega11) ^ 2 - (1 - omega11) + (3 : K11) = 0 := by
  calc
    (1 - omega11) ^ 2 - (1 - omega11) + 3 = omega11 ^ 2 - omega11 + 3 := by ring
    _ = 0 := omega11_sq_sub

/-- (2*omega11 - 1)^2 = -11 -/
lemma two_omega11_sub_one_sq : (2 * omega11 - 1) ^ 2 = (-11 : K11) := by
  calc
    (2 * omega11 - 1) ^ 2 = 4 * omega11 ^ 2 - 4 * omega11 + 1 := by ring
    _ = 4 * (omega11 - 3) - 4 * omega11 + 1 := by rw [omega11_sq]
    _ = -11 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace11_one : Algebra.trace ℚ K11 (1 : K11) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K11) (x := (1 : ℚ))
  rw [show algebraMap ℚ K11 (1 : ℚ) = (1 : K11) by simp] at h
  rw [finrank_K11] at h
  norm_num at h
  exact h

/-- 1 - omega11 — корень f11 (условие для подъёма sigma11) -/
lemma sigma11_root_condition : f11.eval₂ (algebraMap ℚ K11) (1 - omega11) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega11) f11 = (1 - omega11) ^ 2 - (1 - omega11) + (3 : K11) := by
      simp [f11]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj11_root

/-- нетривиальный автоморфизм колец K11: sigma11(omega11) = 1 - omega11 -/
noncomputable def sigma11 : K11 →+* K11 :=
  AdjoinRoot.lift (algebraMap ℚ K11) (1 - omega11) sigma11_root_condition

@[simp] lemma sigma11_omega : sigma11 omega11 = 1 - omega11 := by
  simp [sigma11, omega11]

/-- след omega11 равен 1: minpoly omega11 = X^2 - X + 3, nextCoeff = -1 -/
lemma omega11_trace : Algebra.trace ℚ K11 omega11 = 1 := by
  have hmp0 := AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := f11) f11_monic
  rw [AdjoinRoot.powerBasis_gen] at hmp0
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K11)
    (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero)
  rw [AdjoinRoot.powerBasis_gen] at ht
  rw [hmp0, f11_nextCoeff] at ht
  norm_num at ht
  exact ht

/-- sigma11 фиксирует ℚ -/
lemma sigma11_algebraMap (q : ℚ) :
    sigma11 (algebraMap ℚ K11 q) = algebraMap ℚ K11 q := by
  simpa [sigma11] using
    (AdjoinRoot.lift_of (f := f11) (i := algebraMap ℚ K11) (a := 1 - omega11)
      (h := sigma11_root_condition) (x := q))

/-- sigma11 коммутирует с ℚ-скалярами -/
lemma sigma11_smul (q : ℚ) (x : K11) : sigma11 (q • x) = q • sigma11 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K11 => t * sigma11 x) (sigma11_algebraMap q)

/-- sigma11 координатной записи: σ(u + vω) = u + v(1−ω) -/
lemma sigma11_coord (u v : ℚ) :
    sigma11 (u • (1 : K11) + v • omega11) = u • (1 : K11) + v • (1 - omega11) := by
  rw [map_add, sigma11_smul, sigma11_smul]
  rw [map_one, sigma11_omega]

/-- образ элемента кольца целых под sigma11 снова цел -/
def sigma11_int (y : 𝓞 K11) : 𝓞 K11 :=
  ⟨sigma11 (y : K11), map_isIntegral_int (f := sigma11) y.2⟩

@[simp] lemma coe_sigma11_int (y : 𝓞 K11) : (sigma11_int y : K11) = sigma11 (y : K11) := rfl

/-- представление любого элемента K11 в базисе (1, omega11) -/
lemma coord_two (z : K11) : ∃ u v : ℚ, z = u • (1 : K11) + v • omega11 := by
  let pb : PowerBasis ℚ K11 := AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero).dim = 2
    rw [AdjoinRoot.powerBasis_dim, f11_natDegree]
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ K11 := pb.basis.reindex e
  have hb0 : b 0 = (1 : K11) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omega11 := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root f11 = omega11
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc
    z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K11) + b.repr z 1 • omega11 := by rw [hb0, hb1]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K11) + v • omega11 = algebraMap ℚ K11 u + algebraMap ℚ K11 v * omega11 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K11 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K11 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K11) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K11 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K11) = 0 := by
      have h1 := congrArg (algebraMap ℚ K11) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K11).comp (algebraMap ℤ ℚ) = algebraMap ℤ K11 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K11 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K11) (algebraMap ℚ K11 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K11, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K11 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K11 :=
  ⟨algebraMap ℚ K11 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K11) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K11) = algebraMap ℚ K11 (k : ℚ) := rfl

/-- 11v и 11v² целые ⇒ v целое (11 простое) -/
lemma int_of_mul_sq_11 {v : ℚ} (h11v : ∃ m : ℤ, (m : ℚ) = 11 * v)
    (h11v2 : ∃ n : ℤ, (n : ℚ) = 11 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h11v with ⟨m, hm⟩
  rcases h11v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((11 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (11 * v) ^ 2 := by rw [hm]
      _ = (11 : ℚ) * (11 * v ^ 2) := by ring
      _ = (11 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((11 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 11 * n := Rat.intCast_injective hqq
  have h11div : (11 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp11 : Nat.Prime 11 := by
    rw [Nat.prime_def_lt]
    constructor
    · norm_num
    · intro d hd hdiv
      interval_cases d <;> simp at hdiv ⊢
  have hdivnat : 11 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp11 m h11div
  have hdivz : (11 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (11 : ℚ) * (k : ℚ) = 11 * v := by
    have hkq' : ((11 * k : ℤ) : ℚ) = 11 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (11 : ℚ) ≠ 0) hkq

/-- (v·δ)^2 = -11v², где δ = 2ω11−1 -/
lemma coord_sq_11 (v : ℚ) :
    (v • (2 * omega11 - 1)) ^ 2 = algebraMap ℚ K11 (-11 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K11 v * (2 * omega11 - 1)) ^ 2 =
        algebraMap ℚ K11 v ^ 2 * (2 * omega11 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K11 (v ^ 2) * (2 * omega11 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K11 (v ^ 2) * (-11 : K11) := by rw [two_omega11_sub_one_sq]
    _ = algebraMap ℚ K11 (v ^ 2) * algebraMap ℚ K11 (-11 : ℚ) := by
      rw [show (-11 : K11) = algebraMap ℚ K11 (-11 : ℚ) by norm_num]
    _ = algebraMap ℚ K11 (v ^ 2 * -11) := by rw [← map_mul]
    _ = algebraMap ℚ K11 (-11 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -11v -/
lemma coord_mul_delta_11 (v : ℚ) :
    (v • (2 * omega11 - 1)) * (2 * omega11 - 1) = algebraMap ℚ K11 (-11 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K11 v * (2 * omega11 - 1)) * (2 * omega11 - 1) =
        algebraMap ℚ K11 v * ((2 * omega11 - 1) * (2 * omega11 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K11 v * (2 * omega11 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K11 v * (-11 : K11) := by rw [two_omega11_sub_one_sq]
    _ = algebraMap ℚ K11 v * algebraMap ℚ K11 (-11 : ℚ) := by
      rw [show (-11 : K11) = algebraMap ℚ K11 (-11 : ℚ) by norm_num]
    _ = algebraMap ℚ K11 (-11 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω11−1) для x = u + vω11 -/
lemma sigma11_sub_coord (u v : ℚ) :
    (u • (1 : K11) + v • omega11) - sigma11 (u • (1 : K11) + v • omega11) =
      v • (2 * omega11 - 1) := by
  rw [sigma11_coord]
  calc
    (u • (1 : K11) + v • omega11) - (u • (1 : K11) + v • (1 - omega11)) =
        v • omega11 - v • (1 - omega11) := by abel
    _ = v • (omega11 - (1 - omega11)) := by rw [← smul_sub]
    _ = v • (2 * omega11 - 1) := by congr 1; ring

/-- если x = u + vω11 ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral11 {x0 : 𝓞 K11} {u v : ℚ}
    (hz : (x0 : K11) = u • (1 : K11) + v • omega11) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K11 := x0 - sigma11_int x0
  let d0 : 𝓞 K11 := (2 : 𝓞 K11) * omega11_int - 1
  have hy : (y0 : K11) = v • (2 * omega11 - 1) := by
    change (x0 : K11) - (sigma11_int x0 : K11) = v • (2 * omega11 - 1)
    change (x0 : K11) - sigma11 (x0 : K11) = v • (2 * omega11 - 1)
    rw [hz, sigma11_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K11) : K11) = algebraMap ℚ K11 (-11 * v ^ 2) := by
    change (y0 : K11) * (y0 : K11) = algebraMap ℚ K11 (-11 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_11 v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K11 (-11 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-11 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 11 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K11) : K11) = algebraMap ℚ K11 (-11 * v) := by
    change (y0 : K11) * (2 * omega11 - 1) = algebraMap ℚ K11 (-11 * v)
    rw [hy]
    exact coord_mul_delta_11 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K11 (-11 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-11 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 11 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_11 h2 h1

/-- если x = u + vω11 ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral11 {x0 : 𝓞 K11} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K11) = u • (1 : K11) + v • omega11) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K11 := x0 - int_elem k * omega11_int
  have ht : (t0 : K11) = algebraMap ℚ K11 u := by
    change (x0 : K11) - algebraMap ℚ K11 (k : ℚ) * omega11 = algebraMap ℚ K11 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K11 v = algebraMap ℚ K11 (k : ℚ) :=
      (congrArg (algebraMap ℚ K11) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K11 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, omega11) — ℤ-порождающая 𝓞 K11: каждый x = a + b·omega11, a,b ∈ ℤ -/
lemma integral_basis11 (x0 : 𝓞 K11) : ∃ a b : ℤ,
    (x0 : K11) = algebraMap ℚ K11 (a : ℚ) + algebraMap ℚ K11 (b : ℚ) * omega11 := by
  rcases coord_two (x0 : K11) with ⟨u, v, hz⟩
  rcases v_integer_of_integral11 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral11 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]

-- =====================================================================
-- Дискриминант: discr K11 = -11 (матрица следов ℚ-базиса (1, ω11)).
-- =====================================================================

/-- след 3·1 = 6 (2·3) -/
lemma trace11_three : Algebra.trace ℚ K11 (3 : K11) = 6 := by
  rw [show (3 : K11) = algebraMap ℚ K11 (3 : ℚ) by norm_num]
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K11) (x := (3 : ℚ))
  rw [finrank_K11] at h
  norm_num at h
  exact h

/-- след omega11^2 = tr(omega11 - 3) = 1 - 6 = -5 -/
lemma omega11_sq_trace : Algebra.trace ℚ K11 (omega11 ^ 2) = -5 := by
  rw [omega11_sq]
  rw [map_sub]
  rw [omega11_trace, trace11_three]
  norm_num

/-- PowerBasis K11 над ℚ -/
def pb11 : PowerBasis ℚ K11 := AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero

lemma pb11_dim : pb11.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f11_natDegree]

/-- ℚ-базис (1, omega11) поля K11 -/
noncomputable def basis_K11 : Module.Basis (Fin 2) ℚ K11 :=
  pb11.basis.reindex (finCongr pb11_dim)

lemma basis_K11_0 : basis_K11 0 = (1 : K11) := by
  unfold basis_K11
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb11_dim).symm (0 : Fin 2) = ⟨0, by rw [pb11_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb11.basis_eq_pow]
  simp

lemma basis_K11_1 : basis_K11 1 = omega11 := by
  unfold basis_K11
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb11_dim).symm (1 : Fin 2) = ⟨1, by rw [pb11_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb11.basis_eq_pow, pow_one]
  change AdjoinRoot.root f11 = omega11
  rfl

/-- матрица следов базиса (1, omega11): [[2,1],[1,-5]] -/
lemma traceMatrix_basis_K11 :
    Algebra.traceMatrix ℚ (fun i : Fin 2 => basis_K11 i) =
      !![(2 : ℚ), 1; 1, -5] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K11_0, trace11_one]
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K11_0, basis_K11_1,
      omega11_trace]
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K11_0, basis_K11_1,
      omega11_trace]
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K11_1]
    rw [← pow_two, omega11_sq_trace]

/-- discr ℚ (1, omega11) = -11 -/
lemma discr_basis_K11 : Algebra.discr ℚ (fun i : Fin 2 => basis_K11 i) = (-11 : ℚ) := by
  rw [Algebra.discr_def]
  rw [traceMatrix_basis_K11]
  norm_num [Matrix.det_fin_two]

/-- координаты элементов 𝓞 K11 в ℚ-базисе (1, omega11) — целые -/
lemma basis_K11_repr_coord {z : K11} {u v : ℚ}
    (hz : z = u • (1 : K11) + v • omega11) :
    basis_K11.repr z 0 = u ∧ basis_K11.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : basis_K11.repr z = c := by
    calc
      basis_K11.repr z = basis_K11.repr (u • (1 : K11) + v • omega11) := by rw [hz]
      _ = u • basis_K11.repr (1 : K11) + v • basis_K11.repr omega11 := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show basis_K11.repr (1 : K11) = Finsupp.single 0 (1 : ℚ) by
          rw [← basis_K11_0]
          exact basis_K11.repr_self 0]
        rw [show basis_K11.repr omega11 = Finsupp.single 1 (1 : ℚ) by
          rw [← basis_K11_1]
          exact basis_K11.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- для целого x координаты в базисе (1, omega11) целые -/
lemma repr_integral11 (x0 : 𝓞 K11) : ∀ i : Fin 2,
    IsIntegral ℤ (basis_K11.repr (algebraMap (𝓞 K11) K11 x0) i) := by
  rcases integral_basis11 x0 with ⟨a, b, hab⟩
  have hsmul : algebraMap (𝓞 K11) K11 x0 =
      (a : ℚ) • (1 : K11) + (b : ℚ) • omega11 := by
    calc
      algebraMap (𝓞 K11) K11 x0 = (x0 : K11) := rfl
      _ = algebraMap ℚ K11 (a : ℚ) + algebraMap ℚ K11 (b : ℚ) * omega11 := hab
      _ = (a : ℚ) • (1 : K11) + (b : ℚ) • omega11 := (smul_coord_alg (a : ℚ) (b : ℚ)).symm
  intro i
  rcases basis_K11_repr_coord hsmul with ⟨h0, h1⟩
  fin_cases i
  · change IsIntegral ℤ (basis_K11.repr (algebraMap (𝓞 K11) K11 x0) 0)
    rw [h0]
    exact isIntegral_int_rat a
  · change IsIntegral ℤ (basis_K11.repr (algebraMap (𝓞 K11) K11 x0) 1)
    rw [h1]
    exact isIntegral_int_rat b

/-- discr K11 = -11 -/
theorem discr_K11 : NumberField.discr K11 = -11 := by
  classical
  apply Rat.intCast_injective
  rw [NumberField.coe_discr K11]
  have h : ∀ i : Fin 2, ∀ j : Module.Free.ChooseBasisIndex ℤ (𝓞 K11),
      IsIntegral ℤ ((basis_K11.toMatrix (NumberField.integralBasis K11)) i j) := by
    intro i j
    change IsIntegral ℤ (basis_K11.repr (NumberField.integralBasis K11 j) i)
    rw [NumberField.integralBasis_apply]
    exact repr_integral11 (NumberField.RingOfIntegers.basis K11 j) i
  have h' : ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K11), ∀ j : Fin 2,
      IsIntegral ℤ (((NumberField.integralBasis K11).toMatrix basis_K11) i j) := by
    intro i j
    change IsIntegral ℤ ((NumberField.integralBasis K11).repr (basis_K11 j) i)
    fin_cases j
    · change IsIntegral ℤ ((NumberField.integralBasis K11).repr (basis_K11 0) i)
      rw [basis_K11_0]
      change IsIntegral ℤ ((NumberField.integralBasis K11).repr (1 : K11) i)
      rw [show (1 : K11) = algebraMap (𝓞 K11) K11 (1 : 𝓞 K11) by simp]
      rw [NumberField.integralBasis_repr_apply]
      exact isIntegral_int_rat ((NumberField.RingOfIntegers.basis K11).repr (1 : 𝓞 K11) i)
    · change IsIntegral ℤ ((NumberField.integralBasis K11).repr (basis_K11 1) i)
      rw [basis_K11_1]
      change IsIntegral ℤ ((NumberField.integralBasis K11).repr omega11 i)
      rw [show omega11 = algebraMap (𝓞 K11) K11 omega11_int by simp]
      rw [NumberField.integralBasis_repr_apply]
      exact isIntegral_int_rat ((NumberField.RingOfIntegers.basis K11).repr omega11_int i)
  have heq := Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral (K := K11)
    (b := basis_K11) (b' := NumberField.integralBasis K11) h h'
  rw [← heq]
  simpa using discr_basis_K11

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast11 (ρ : K11 →+* ℝ) (n : ℤ) : ρ (n : K11) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K11)) (Int.castRingHom ℝ))

/-- K11 — мнимое квадратичное поле: (2ω11−1)² = −11 ⟹ нет вещественных вложений. -/
lemma no_real_embedding11 (φ : K11 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K11 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega11 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega11 - 1))
  have hneg : ρ ((2 * omega11 - 1) ^ 2) = (-11 : ℝ) := by
    rw [two_omega11_sub_one_sq]
    rw [show (-11 : K11) = ((-11 : ℤ) : K11) by norm_num]
    simpa using (ringHom_intCast11 ρ (-11 : ℤ))
  linarith

/-- вещественных комплексных вложений K11 нет -/
instance realEmbedding_empty11 : IsEmpty
    {φ : K11 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding11 φ hφ⟩

/-- у K11 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero11 : NumberField.InfinitePlace.nrRealPlaces K11 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K11)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место: r1 = 0, r2 = 1 -/
lemma nrComplexPlaces_one11 : NumberField.InfinitePlace.nrComplexPlaces K11 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K11
  rw [nrRealPlaces_zero11, finrank_K11] at h
  omega

-- =====================================================================
-- §3. Квадратичный характер χ_p = (·/p) как DirichletCharacter ℂ p
-- =====================================================================

/-- мономорфизм ZMod p → ℂ: a ↦ quadraticChar (ZMod p) a (каст ℤ → ℂ);
    quadraticChar — квадратичный характер конечного поля (со значениями ℤ),
    Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean. -/
noncomputable def chiFun (p : ℕ) [Fact p.Prime] : (ZMod p) →* ℂ where
  toFun a := (quadraticChar (ZMod p) a : ℂ)
  map_one' := by
    change ((quadraticChar (ZMod p) (1 : ZMod p) : ℤ) : ℂ) = (1 : ℂ)
    rw [map_one]
    norm_num
  map_mul' a b := by
    change ((quadraticChar (ZMod p) (a * b) : ℤ) : ℂ) =
      ((quadraticChar (ZMod p) a : ℤ) : ℂ) * ((quadraticChar (ZMod p) b : ℤ) : ℂ)
    rw [← Int.cast_mul]
    exact congrArg (fun z : ℤ => (z : ℂ)) ((quadraticChar (ZMod p)).map_mul' a b)

/-- χ_p : DirichletCharacter ℂ p — Legendre-характер (·/p) по модулю p
    (DirichletCharacter R n = MulChar (ZMod n) R; χ(0) = 0 автоматически). -/
noncomputable def chi_p (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p where
  toMonoidHom := chiFun p
  map_nonunit' a ha := by
    change ((quadraticChar (ZMod p) a : ℤ) : ℂ) = (0 : ℂ)
    simpa using congrArg (fun z : ℤ => (z : ℂ)) ((quadraticChar (ZMod p)).map_nonunit' a ha)

@[simp] lemma chi_p_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    chi_p p a = (quadraticChar (ZMod p) a : ℂ) := rfl

/-- (−1/p) = −1 для p ≡ 3 (mod 4): −1 — не квадратичный вычет. -/
lemma legendreSym_neg_one_of_three_mod_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  rw [legendreSym.at_neg_one ?_]
  · exact ZMod.χ₄_nat_three_mod_four hp4
  · intro hp2
    subst p
    norm_num at hp4

/-- χ_p(−1) = −1 при p ≡ 3 (mod 4) (χ_p нечётный: «мнимый» тип характера,
    нужен в функциональном уравнении E-B и в Σχ(a)·a для E-D). -/
lemma chi_p_neg_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    chi_p p (-1 : ZMod p) = -1 := by
  rw [chi_p_apply]
  have hneg : (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) := by norm_num
  rw [hneg]
  have hz : quadraticChar (ZMod p) ((-1 : ℤ) : ZMod p) = legendreSym p (-1) := rfl
  rw [hz]
  rw [legendreSym_neg_one_of_three_mod_four hp4]
  norm_num

-- =====================================================================
-- §4. #check-отчёт: аналитический аппарат mathlib (все сигнатуры реальны)
-- Источники:
--   NumberField/DedekindZeta.lean: def dedekindZeta (s), def dedekindZeta_residue (ℝ),
--     theorem dedekindZeta_residue_def, theorem tendsto_sub_one_mul_dedekindZeta_nhdsGT
--   LSeries/RiemannZeta.lean: def riemannZeta (ℂ → ℂ)
--   LSeries/DirichletContinuation.lean: def LFunction, completedLFunction,
--     LFunction_modOne_eq (LFunction тривиального χ mod 1 = riemannZeta),
--     LFunction_eq_LSeries, IsPrimitive.completedLFunction_one_sub (ФУ)
--   LegendreSymbol/Basic.lean + QuadraticChar/Basic.lean + ZModChar.lean
-- =====================================================================
#check NumberField.dedekindZeta
#check NumberField.dedekindZeta_residue
#check NumberField.dedekindZeta_residue_def
#check NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT
#check riemannZeta
#check DirichletCharacter.LFunction
#check DirichletCharacter.LFunction_modOne_eq
#check DirichletCharacter.LFunction_eq_LSeries
#check DirichletCharacter.completedLFunction
#check DirichletCharacter.IsPrimitive.completedLFunction_one_sub
#check DirichletCharacter.IsPrimitive
#check legendreSym
#check quadraticChar
#check ZMod.χ₄
#check ZMod.χ₄_nat_three_mod_four
#check legendreSym.eq_one_or_neg_one
#check legendreSym.at_neg_one
#check (NumberField.dedekindZeta K11)
#check (NumberField.dedekindZeta_residue K11)
#check (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K11)
#check chi_p
#check chi_p_apply
#check chi_p_neg_one

-- =====================================================================
-- §5. ЦЕЛИ E-A..E-D (формулировки; доказательства — следующие этапы).
-- Соответствие заготовкам SWARM_HANDOFF_v2_20260908.md §5б (W-A1..W-G2):
--   E-A ↔ W-D1/W-D2/W-D3 (+W-A1, W-B1), E-B ↔ W-B3/W-B4, E-C ↔ W-D5/W-E1..4,
--   E-D ↔ W-E5/W-F1..3.
-- ВАЖНО: значения в целях для K11 (p=11 ≡ 3 mod 4, c=3, discr=-11, h(−11)=1).
-- =====================================================================
/-!
### (A) Факторизация ζ_{K} = ζ·L(χ_{−p})  [E-A = W-D1..W-D3 + W-G1]

Через коэффициенты: по определению (NumberField/DedekindZeta.lean:49)
  NumberField.dedekindZeta K s = LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 K)
      // Ideal.absNorm I = n}) s,
т.е. a_n(ζ_K) = #{идеалы 𝓞 K нормы n}. Для мнимого квадратичного поля K11
с discr −11 (доказано выше: discr_K11) имеет место классификация простых q:
  q = 11 (разветвлён): (11) = P²,  N(P) = 11;
  q, (χ_q = +1) (расщепляется): (q) = P·P̄, N(P) = N(P̄) = q;
  q, (χ_q = −1) (инертен):  (q) = P, N(P) = q².
Отсюда (эйлеровы произведения, W-D2):

  `theorem dedekindZeta_coeff_sum_divisors (n : ℕ) :
      Nat.card {I : Ideal (𝓞 K11) // Ideal.absNorm I = n} =
        ∑ d in Nat.divisors n, chi_p 11 (d : ZMod 11)`

и аналитическая форма (W-D3; правая часть — коэффициенты ζ(s) = 1 ∀n,
свёртка Дирихле с χ; область Re s > 1, где всё сходится и LFunction совпадает
с наивным рядом по `DirichletCharacter.LFunction_eq_LSeries`):

  `theorem zetaK11_eq_riemannZeta_mul_L (s : ℂ) (hs : 1 < s.re) :
      NumberField.dedekindZeta K11 s =
        riemannZeta s * DirichletCharacter.LFunction (chi_p 11) s`

Альтернативная (эквивалентная) формулировка «ζ = L(χ₀)·L(χ_p)»: тривиальный
характер по модулю 1 даёт ζ: `DirichletCharacter.LFunction_modOne_eq` гласит
LFunction (χ : DirichletCharacter ℂ 1) = riemannZeta.

Инструменты: для доказательства — (i) разложение (q) в K11 (Kummer–Dedekind,
как в witness_p23.lean для K23: простые над (2),(3)); (ii) мультипликативность
a_n и подсчёт через χ_q (нужны: сопряжение идеалов, absNorm); (iii) сходимость
и перенос с коэффициентов на функции: LSeries/Convergence.lean,
LSeries/Injectivity.lean. Рекомендуемый порядок (как в W1–W32): W-D1 (q = 2,3,5,7
локально) → W-D2 (коэффициенты) → W-D3 (равенство функций на Re s > 1).

### (B) L-функция χ_{−p}: примитивность и функциональное уравнение [E-B = W-B3/W-B4]

Функциональное уравнение УЖЕ ЕСТЬ в mathlib (DirichletContinuation.lean:284):

  `DirichletCharacter.IsPrimitive.completedLFunction_one_sub
      {χ : DirichletCharacter ℂ N} (hχ : IsPrimitive χ) (s : ℂ) :
      completedLFunction χ (1 - s) = N ^ (s - 1 / 2) * rootNumber χ *
        completedLFunction χ⁻¹ s`

Цели E-B:
  (1) W-B3: `theorem chi_p_primitive {p : ℕ} [Fact p.Prime] :
        DirichletCharacter.IsPrimitive (chi_p p)`   (p простое ⟹ примитивен);
  (2) W-B4: ФУ для χ_p записать в явной форме через gaussSum
      (gaussSum (chi_p p) stdAddChar и rootNumber, χ⁻¹ = χ для квадратичного χ).
Инструменты: DirichletCharacter/Orthogonality.lean, GaussSum.lean,
LegendreSymbol/AddCharacter.lean (stdAddChar), ZModChar.lean (χ₄/χ₈).
Замечание: для χ_p (−1) = −1 при p ≡ 3 (mod 4) доказано выше (`chi_p_neg_one`).

### (C) Residue: ζ_K при s→1 и L(1, χ_p) [E-C = W-D5 + W-E1..W-E4]

В mathlib: `NumberField.dedekindZeta_residue K : ℝ` =
  (2^r1·(2π)^r2·regulator·classNumber) / (torsionOrder·√|discr|)
и `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K`:
  (s − 1)·ζ_K(s) → dedekindZeta_residue K при s → 1⁺  (ДИРИХЛЕ: формула классов).

Для мнимого K11: r1 = 0 (nrRealPlaces_zero11), r2 = 1 (nrComplexPlaces_one11),
discr = −11 (discr_K11). Осталось заземлить (W-A3/W-A4, для K11):
  `theorem torsionOrder_K11 : NumberField.torsionOrder K11 = 2`
  (корни из 1 в ℚ(√−11): ±1; готовых лемм в mathlib нет — через
  rootsOfUnity/χ-аргумент или явное решение x²+1=0, x²−x+1=0 в K11)
  `theorem regulator_K11 : NumberField.regulator K11 = 1`
  (единицы мнимого поля: ±1 ⟹ rank 0 ⟹ регулятор 1).
Тогда цель W-E1 (для 11):
  `theorem dedekindZeta_residue_K11 :
      NumberField.dedekindZeta_residue K11 =
        (Real.pi / Real.sqrt 11) * (NumberField.classNumber K11 : ℝ)`
и (после (A)) W-D5:
  `theorem residue_K11_eq_L_one :
      NumberField.dedekindZeta_residue K11 =
        (DirichletCharacter.LFunction (chi_p 11) 1).re`
(= L(1, χ₁₁) ∈ ℝ; вещественность и положительность — W-C6:
  `theorem L_one_real : ((DirichletCharacter.LFunction (chi_p 11) 1) : ℂ).im = 0`).

### (D) Сшивка: h₋(p) = h(−p) = classNumber Kp [E-D = W-E5/W-F]

Арифметическая сумма (из x_alt_hminus.lean, блок A/B-свода):
  h₋(p) := −(1/p)·Σ_{a=1}^{p−1} χ(a)·a,  χ(a) = (a/p) (значения ±1, 0).
Формула Дирихле в форме конечной суммы (классика через лог-производные/
HurwitzZeta-значения, W-C4; для p = 11 — численно проверить norm_num-ом):
  L(1, χ_p) = −(π/√p)·(1/p)·Σ_a χ(a)·a  [знак: χ нечётный, L(1,χ) > 0]
  т.е. L(1, χ_p)·√p/π = h₋(p) = classNumber Kp.
Цели:
  `theorem hminus_eq_classNumber_11 :
      classNumber (K := K11) ... = 1  ∧  h₋(11) = 1`   (численно, W-F2-стиль)
  и общий мост W-E5:
  `theorem hminus_eq_sqrt_p_div_pi_L (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
      h₋(p) = (Real.sqrt p / Real.pi) * (DirichletCharacter.LFunction (chi_p p) 1).re`

Полная теорема (после T1 = x_alt_convolve): X_{T/2} = −(b+1)·classNumber Kp для
p ∈ {7, 11, 19, 23} — аналитический маршрут W-F1..W-F4, файл x_alt_analytic.lean.
-/

end AnalyticGround
