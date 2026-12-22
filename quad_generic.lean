import Mathlib.Tactic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.NatPrime
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.NumberTheory.GaussSum

import param_ground
import octal_spike

/-!
# quad_generic.lean — ОБЩИЕ КИРПИЧИ конвейеров h(−mp) (план `OCTAL_CONDUIT_PLAN.md`, §«generic-кирпичи»/§4)

КИРПИЧ-1 — ОБЩАЯ ТЕОРИЯ ℤ[ω], ω² = ω − c (c ∈ ℚ; в приложениях c = (p+1)/4, (5p+1)/4, ...):

* §0 «пара-умножение» `quadMul` на ℤ×ℤ (a + b·ω): КОММУТАТИВНОСТЬ и АССОЦИАТИВНОСТЬ
  (ring-стиль), дистрибутивность, единица/ноль, и универсальная формула `mul_formula`
  в любом кольце с ω² = ω − c (объясняет определение `quadMul`);
* §1 f_c = X²−X+c: неприводимость над ℚ при 1 ≤ c; поле K_c = ℚ(ω) = AdjoinRoot f_c;
  ω² = ω − c; автоморфизм σ: ω ↦ 1−ω; ОБЩАЯ ФОРМА НОРМЫ
  `norm_form`: (a+bω)·σ(a+bω) = a² + ab + c·b²  (обобщение `ParamKD.norm_form_closed`);
* §2 СПУСК ЦЕЛОСТИ для бесквадратного композита:
  `int_of_sqfree_mul_sq_int`: m бесквадратно, m·v ∈ ℤ, m·v² ∈ ℤ ⟹ v ∈ ℤ
  (обобщение `ParamGround.int_of_pmul_sq_int`; нужно для K5p c композитом 5p);
* §3 СЛЕД И ДИСКРИМИНАНТ: tr ω = 1, tr ω² = 1−2c ⟹ discr ℚ-базиса (1,ω) = 1−4c
  (`discr_of_basis`); при наличии ℤ-базиса (1,ω) кольца 𝓞 — `discr_field_of_obasis`:
  `NumberField.discr K_c = 1 − 4·cZ` (обобщение `ParamGround.discr_field_of_obasis`);
* §4 МОСТЫ с param: c = (p+1)/4 — частный случай: `param_norm_form_goal` (закрывает
  `ParamGround.norm_form_goal` через общую форму нормы) и `param_discr_recovered`.

КИРПИЧ-2 (заготовка `glueM`, §2.3 плана) — модуль-параметрический аналитический слой:

* §5 `psiCRTGen` — CRT-аддитивный характер ψ_m ⊗ ψ_n на ZMod (m·n) (для составного модуля),
  НОРМАЛЬНАЯ ФОРМА `psiCRTGen_eq_mulShift`: это ζ_{mn}^{m+n} = stdAddChar_{mn}, сдвинутый
  на m+n (взаимно просто с m·n); ПЕРЕКРЁСТНЫЙ МНОЖИТЕЛЬ гауссовых сумм
  `gaussSum_crt_stdAddChar`: τ(χ₁⊗χ₂, ζ_{mn}) = (χ₁⊗χ₂)(m+n)·τ(χ₁)·τ(χ₂) — «конвенция»
  из §2.3/Приложения B.4 плана, проверенная на модуле 15;
* связь с `octal_spike.lean` (pull / crtFst / crtSnd / gaussSum_crt / chi5p / psiCRT).

0 sorry/axiom/admit/unsafe. Всё параметричecко по c (и по модулю m·n в §5).
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial

namespace QuadGeneric

-- =====================================================================
-- §0. ПАРА-УМНОЖЕНИЕ ℤ[ω]: ω² = ω − c  (кольцо «a + b·ω» на ℤ×ℤ)
-- =====================================================================

/-- Умножение в ℤ[ω] с ω² = ω − c на координатах (a, b) ↦ a + b·ω:
(a + bω)(a′ + b′ω) = (aa′ − c·bb′) + (ab′ + a′b + bb′)·ω. -/
def quadMul (c : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - c * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

@[simp] lemma quadMul_fst (c : ℤ) (x y : ℤ × ℤ) :
    (quadMul c x y).1 = x.1 * y.1 - c * x.2 * y.2 := rfl

@[simp] lemma quadMul_snd (c : ℤ) (x y : ℤ × ℤ) :
    (quadMul c x y).2 = x.1 * y.2 + x.2 * y.1 + x.2 * y.2 := rfl

/-- (i) КОММУТАТИВНОСТЬ умножения ℤ[ω]. -/
theorem quadMul_comm (c : ℤ) (x y : ℤ × ℤ) : quadMul c x y = quadMul c y x := by
  apply Prod.ext <;> simp [quadMul] <;> ring

/-- (i) АССОЦИАТИВНОСТЬ умножения ℤ[ω] (ring-стиль, без AdjoinRoot). -/
theorem quadMul_assoc (c : ℤ) (x y z : ℤ × ℤ) :
    quadMul c (quadMul c x y) z = quadMul c x (quadMul c y z) := by
  apply Prod.ext <;> simp [quadMul] <;> ring

/-- Дистрибутивность слева. -/
theorem quadMul_add (c : ℤ) (x y z : ℤ × ℤ) :
    quadMul c (x + y) z = quadMul c x z + quadMul c y z := by
  apply Prod.ext <;> simp [quadMul] <;> ring

/-- Дистрибутивность справа. -/
theorem add_quadMul (c : ℤ) (x y z : ℤ × ℤ) :
    quadMul c x (y + z) = quadMul c x y + quadMul c x z := by
  apply Prod.ext <;> simp [quadMul] <;> ring

/-- Единица ℤ[ω] — это (1, 0). -/
theorem quadMul_one_mul (c : ℤ) (x : ℤ × ℤ) : quadMul c (1, 0) x = x := by
  apply Prod.ext <;> simp [quadMul]

theorem quadMul_mul_one (c : ℤ) (x : ℤ × ℤ) : quadMul c x (1, 0) = x := by
  apply Prod.ext <;> simp [quadMul]

theorem quadMul_zero_mul (c : ℤ) (x : ℤ × ℤ) : quadMul c (0, 0) x = 0 := by
  apply Prod.ext <;> simp [quadMul]

theorem quadMul_mul_zero (c : ℤ) (x : ℤ × ℤ) : quadMul c x (0, 0) = 0 := by
  apply Prod.ext <;> simp [quadMul]

/-- УНИВЕРСАЛЬНАЯ ФОРМУЛА УМНОЖЕНИЯ в произвольном коммутативном кольце R с ω² = ω − c:
(a + b·ω)(a′ + b′·ω) = (aa′ − c·bb′) + (ab′ + a′b + bb′)·ω.
Она объясняет определение `quadMul` (и переносится на K_c = AdjoinRoot f_c, где ω = корень). -/
theorem mul_formula {R : Type*} [CommRing R] (ω c : R) (hω : ω ^ 2 = ω - c) (a b a' b' : R) :
    (a + b * ω) * (a' + b' * ω) =
      (a * a' - c * b * b') + (a * b' + a' * b + b * b') * ω := by
  calc (a + b * ω) * (a' + b' * ω) = a * a' + (a * b' + a' * b) * ω + (b * b') * ω ^ 2 := by
        ring
    _ = a * a' + (a * b' + a' * b) * ω + (b * b') * (ω - c) := by rw [hω]
    _ = (a * a' - c * b * b') + (a * b' + a' * b + b * b') * ω := by ring

-- =====================================================================
-- §1. f_c = X²−X+c, ПОЛЕ K_c = ℚ(ω), σ: ω ↦ 1−ω, ФОРМА НОРМЫ
-- =====================================================================

/-- f_c = X² − X + c : квадратичный трёхчлен с дискриминантом 1 − 4c. -/
def fQ (c : ℚ) : ℚ[X] := X ^ 2 - X + C c

lemma fQ_natDegree (c : ℚ) : (fQ c).natDegree = 2 := by
  unfold fQ
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + C c : ℚ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C c)]
    · simp [Polynomial.natDegree_neg]
    · rw [Polynomial.natDegree_C]
      simp [Polynomial.natDegree_neg]
  rw [show X ^ 2 - X + C c = X ^ 2 + (-X + C c) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + C c)]
  · exact hdegX2
  · omega

lemma fQ_ne_zero (c : ℚ) : fQ c ≠ 0 := by
  intro h
  have hnd := fQ_natDegree c
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma fQ_monic (c : ℚ) : (fQ c).Monic := by
  unfold Monic leadingCoeff
  rw [fQ_natDegree]
  simp [fQ, coeff_X_pow, coeff_X]

lemma fQ_nextCoeff (c : ℚ) : (fQ c).nextCoeff = -1 := by
  unfold Polynomial.nextCoeff
  rw [fQ_natDegree]
  simp [fQ, coeff_X_pow, coeff_X]

/-- Неприводимость f_c над ℚ при 1 ≤ c: корень x даёт (2x−1)² = 1 − 4c < 0. -/
theorem fQ_irreducible_of_one_le {c : ℚ} (hc : 1 ≤ c) : Irreducible (fQ c) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [fQ_natDegree]
    norm_num
  · intro x hx
    have h0 := IsRoot.def.mp hx
    simp [fQ] at h0
    nlinarith [sq_nonneg (2 * x - 1), hc]

/-- Экземпляр `Fact (Irreducible (fQ c))` при 1 ≤ c: даёт `Field (QuadField c)`,
`NumberField (QuadField c)`, `IsDedekindDomain (𝓞 (QuadField c))`. -/
instance quadFieldIrred {c : ℚ} [Fact (1 ≤ c)] : Fact (Irreducible (fQ c)) :=
  ⟨fQ_irreducible_of_one_le Fact.out⟩

/-- K_c = ℚ(ω) = AdjoinRoot f_c — квадратичное поле ℚ(√(1−4c)). -/
abbrev QuadField (c : ℚ) : Type := AdjoinRoot (fQ c)

/-- ω — корень f_c в K_c; ω² = ω − c. -/
def omega (c : ℚ) : QuadField c := AdjoinRoot.root (fQ c)

/-- Ключевое соотношение: ω² − ω + c = 0 (в K_c). -/
lemma omega_sq_sub (c : ℚ) :
    omega c ^ 2 - omega c + algebraMap ℚ (QuadField c) c = 0 := by
  have hcm : algebraMap ℚ (QuadField c) c = AdjoinRoot.mk (fQ c) (C c) := by
    rw [AdjoinRoot.algebraMap_eq]
    rfl
  rw [hcm]
  change AdjoinRoot.mk (fQ c) X ^ 2 - AdjoinRoot.mk (fQ c) X +
    AdjoinRoot.mk (fQ c) (C c) = 0
  rw [← map_pow, ← map_sub, ← map_add]
  exact AdjoinRoot.mk_self

/-- ω² = ω − c. -/
lemma omega_sq (c : ℚ) : omega c ^ 2 = omega c - algebraMap ℚ (QuadField c) c := by
  apply eq_sub_of_add_eq
  calc omega c ^ 2 + algebraMap ℚ (QuadField c) c
      = (omega c ^ 2 - omega c + algebraMap ℚ (QuadField c) c) + omega c := by ring
    _ = omega c := by rw [omega_sq_sub, zero_add]

/-- 1−ω — второй корень f_c. -/
lemma conj_root (c : ℚ) :
    (1 - omega c) ^ 2 - (1 - omega c) + algebraMap ℚ (QuadField c) c = 0 := by
  calc (1 - omega c) ^ 2 - (1 - omega c) + algebraMap ℚ (QuadField c) c
      = omega c ^ 2 - omega c + algebraMap ℚ (QuadField c) c := by ring
    _ = 0 := omega_sq_sub c

/-- ω·(1−ω) = c. -/
lemma omega_mul_conj (c : ℚ) : omega c * (1 - omega c) = algebraMap ℚ (QuadField c) c := by
  calc omega c * (1 - omega c) = omega c - omega c ^ 2 := by ring
    _ = omega c - (omega c - algebraMap ℚ (QuadField c) c) := by rw [omega_sq]
    _ = algebraMap ℚ (QuadField c) c := by ring

/-- (2ω−1)² = 1 − 4c (в K_c): «дискриминант под корнем». -/
lemma delta_sq (c : ℚ) :
    (2 * omega c - 1) ^ 2 = algebraMap ℚ (QuadField c) (1 - 4 * c) := by
  calc (2 * omega c - 1) ^ 2 = 4 * omega c ^ 2 - 4 * omega c + 1 := by ring
    _ = 4 * (omega c - algebraMap ℚ (QuadField c) c) - 4 * omega c + 1 := by rw [omega_sq]
    _ = 1 - 4 * algebraMap ℚ (QuadField c) c := by ring
    _ = algebraMap ℚ (QuadField c) (1 - 4 * c) := by
        simp only [map_sub, map_one, map_mul, map_ofNat]

lemma eval₂_quadratic {A : Type*} [CommRing A] (f : ℚ →+* A) (x : A) (cc : ℚ) :
    (X ^ 2 - X + C cc).eval₂ f x = x ^ 2 - x + f cc := by
  simp

lemma sigmaRootCondition (c : ℚ) :
    (fQ c).eval₂ (algebraMap ℚ (QuadField c)) (1 - omega c) = 0 := by
  change (X ^ 2 - X + C c).eval₂ (algebraMap ℚ (QuadField c)) (1 - omega c) = 0
  rw [eval₂_quadratic]
  exact conj_root c

/-- σ: эндоморфизм K_c с σ(ω) = 1−ω (на K_c = поле это автоморфизм; здесь — кольцевой гомоморфизм). -/
noncomputable def sigmaRing (c : ℚ) : QuadField c →+* QuadField c :=
  AdjoinRoot.lift (algebraMap ℚ (QuadField c)) (1 - omega c) (sigmaRootCondition c)

@[simp] lemma sigmaRing_omega (c : ℚ) : sigmaRing c (omega c) = 1 - omega c := by
  simp only [sigmaRing, omega]
  exact AdjoinRoot.lift_root (h := sigmaRootCondition c)

lemma sigmaRing_sq_omega (c : ℚ) : sigmaRing c (sigmaRing c (omega c)) = omega c := by
  calc sigmaRing c (sigmaRing c (omega c)) = sigmaRing c (1 - omega c) := by rw [sigmaRing_omega]
    _ = sigmaRing c 1 - sigmaRing c (omega c) := by rw [map_sub]
    _ = 1 - (1 - omega c) := by rw [map_one, sigmaRing_omega]
    _ = omega c := by ring

lemma sigmaRing_algebraMap (c : ℚ) (q : ℚ) :
    sigmaRing c (algebraMap ℚ (QuadField c) q) = algebraMap ℚ (QuadField c) q := by
  simpa [sigmaRing] using
    (AdjoinRoot.lift_of (f := fQ c) (i := algebraMap ℚ (QuadField c))
      (a := 1 - omega c) (h := sigmaRootCondition c) (x := q))

/-- ОБЩАЯ ФОРМА НОРМЫ (абстрактная версия): в любом коммутативном кольце K над ℚ с элементом
ω, у которого ω(1−ω) = c:  (a + bω)·(a + b(1−ω)) = a² + ab + c·b².
Применяется и к K_c = AdjoinRoot f_c, и к полям param-конвейера. -/
theorem norm_form_of_mul_conj {K : Type*} [CommRing K] [Algebra ℚ K]
    (c : ℚ) (a b : ℚ) (ω : K) (hω : ω * (1 - ω) = algebraMap ℚ K c) :
    (algebraMap ℚ K a + algebraMap ℚ K b * ω) *
        (algebraMap ℚ K a + algebraMap ℚ K b * (1 - ω)) =
      algebraMap ℚ K (a ^ 2 + a * b + c * b ^ 2) := by
  have key : (algebraMap ℚ K a + algebraMap ℚ K b * ω) *
        (algebraMap ℚ K a + algebraMap ℚ K b * (1 - ω)) =
      (algebraMap ℚ K a) ^ 2 + (algebraMap ℚ K a) * (algebraMap ℚ K b) +
        (algebraMap ℚ K c) * (algebraMap ℚ K b) ^ 2 := by
    have hexp : (algebraMap ℚ K a + algebraMap ℚ K b * ω) *
          (algebraMap ℚ K a + algebraMap ℚ K b * (1 - ω)) =
        (algebraMap ℚ K a) ^ 2 + (algebraMap ℚ K a) * (algebraMap ℚ K b) *
            (ω + (1 - ω)) + (algebraMap ℚ K b) ^ 2 * (ω * (1 - ω)) := by
      ring
    rw [hexp, show ω + (1 - ω) = 1 by ring, hω]
    ring
  rw [key]
  rw [← map_pow (algebraMap ℚ K) a, ← map_mul (algebraMap ℚ K) a b,
    ← map_pow (algebraMap ℚ K) b, ← map_mul (algebraMap ℚ K) c (b ^ 2),
    ← map_add (algebraMap ℚ K), ← map_add (algebraMap ℚ K)]

/-- (ii) НОРМА в K_c: N(a + bω) = (a + bω)·σ(a + bω) = a² + ab + c·b².
(обобщение `ParamKD.norm_form_closed` с c_p на произвольное c). -/
theorem norm_form (c : ℚ) (a b : ℚ) :
    (algebraMap ℚ (QuadField c) a + algebraMap ℚ (QuadField c) b * omega c) *
        (algebraMap ℚ (QuadField c) a + algebraMap ℚ (QuadField c) b * (1 - omega c)) =
      algebraMap ℚ (QuadField c) (a ^ 2 + a * b + c * b ^ 2) :=
  norm_form_of_mul_conj c a b (omega c) (omega_mul_conj c)

-- =====================================================================
-- §2. СПУСК ЦЕЛОСТИ ДЛЯ БЕСКВАДРАТНОГО m: m·v ∈ ℤ, m·v² ∈ ℤ ⟹ v ∈ ℤ
-- =====================================================================

/-- (iii) ОБОБЩЕНИЕ `ParamGround.int_of_pmul_sq_int` на БЕСКВАДРАТНЫЙ композит m
(при m = 5p — лемма спуска конвейера K5p; при m = p — в точности param-случай).
Доказательство: (m·v)² = m·(m·v²) ⟹ m | (m·v)² ⟹ (m бесквадратно) m | (m·v) ⟹ v ∈ ℤ. -/
theorem int_of_sqfree_mul_sq_int {m : ℕ} (hm : Squarefree m) {v : ℚ}
    (h1 : ∃ k : ℤ, (k : ℚ) = (m : ℚ) * v)
    (h2 : ∃ n : ℤ, (n : ℚ) = (m : ℚ) * v ^ 2) : ∃ t : ℤ, (t : ℚ) = v := by
  rcases h1 with ⟨k, hk⟩
  rcases h2 with ⟨n, hn⟩
  have hmz : Squarefree (m : ℤ) := Int.squarefree_natCast.mpr hm
  have hsq : k ^ 2 = (m : ℤ) * n := by
    apply Rat.intCast_injective
    push_cast
    calc (k : ℚ) ^ 2 = ((m : ℚ) * v) ^ 2 := by rw [hk]
      _ = (m : ℚ) * ((m : ℚ) * v ^ 2) := by ring
      _ = (m : ℚ) * (n : ℚ) := by rw [hn]
  have hdiv : (m : ℤ) ∣ k ^ 2 := ⟨n, hsq⟩
  have hk_dvd : (m : ℤ) ∣ k :=
    (hmz.dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)).mp hdiv
  rcases hk_dvd with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hkq : (k : ℚ) = (m : ℚ) * (t : ℚ) := by
    rw [ht]
    push_cast
    ring
  have hmt : (m : ℚ) * (t : ℚ) = (m : ℚ) * v := by
    rw [← hkq]
    exact hk
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne_zero) hmt

/-- Простой m как частный случай: переформулировка `ParamGround.int_of_pmul_sq_int`. -/
theorem int_of_prime_mul_sq_int {p : ℕ} (hp : p.Prime) {v : ℚ}
    (h1 : ∃ k : ℤ, (k : ℚ) = (p : ℚ) * v)
    (h2 : ∃ n : ℤ, (n : ℚ) = (p : ℚ) * v ^ 2) : ∃ t : ℤ, (t : ℚ) = v :=
  int_of_sqfree_mul_sq_int
    (Int.squarefree_natCast.mp (Nat.prime_iff_prime_int.mp hp).squarefree) h1 h2

-- =====================================================================
-- §3. СЛЕДЫ И ДИСКРИМИНАНТ: tr ω = 1, tr ω² = 1−2c, discr (1, ω) = 1−4c
-- =====================================================================

section FieldTheory

variable {c : ℚ} [Fact (1 ≤ c)]

lemma finrank_QuadField : Module.finrank ℚ (QuadField c) = 2 := by
  change Module.finrank ℚ (AdjoinRoot (fQ c)) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := fQ c) (fQ_ne_zero c))]
  rw [AdjoinRoot.powerBasis_dim]
  exact fQ_natDegree c

lemma minpoly_omega : minpoly ℚ (omega c) = fQ c := by
  have hgen : omega c = (AdjoinRoot.powerBasis (K := ℚ) (f := fQ c) (fQ_ne_zero c)).gen := by
    simp [omega]
  rw [hgen]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := fQ c) (fQ_monic c)

lemma trace_one : Algebra.trace ℚ (QuadField c) (1 : QuadField c) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := QuadField c) (x := (1 : ℚ))
  rw [show algebraMap ℚ (QuadField c) (1 : ℚ) = (1 : QuadField c) by simp] at h
  rw [finrank_QuadField] at h
  norm_num at h
  exact h

/-- tr ω = 1 (не зависит от c: nextCoeff f_c = −1). -/
lemma trace_omega : Algebra.trace ℚ (QuadField c) (omega c) = 1 := by
  have hgen : (AdjoinRoot.powerBasis (K := ℚ) (f := fQ c) (fQ_ne_zero c)).gen = omega c := by
    simp [omega]
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := QuadField c)
    (pb := AdjoinRoot.powerBasis (K := ℚ) (f := fQ c) (fQ_ne_zero c))
  rw [hgen] at ht
  calc Algebra.trace ℚ (QuadField c) (omega c) = -(minpoly ℚ (omega c)).nextCoeff := ht
    _ = -(fQ c).nextCoeff := by rw [minpoly_omega]
    _ = 1 := by rw [fQ_nextCoeff]; norm_num

/-- tr ω² = 1 − 2c. -/
lemma trace_omega_sq : Algebra.trace ℚ (QuadField c) (omega c ^ 2) = 1 - 2 * c := by
  have htr_c : Algebra.trace ℚ (QuadField c) (algebraMap ℚ (QuadField c) c) = 2 * c := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := QuadField c) (x := c)
    rw [finrank_QuadField] at h
    simpa using h
  have h1 : Algebra.trace ℚ (QuadField c) (omega c ^ 2) =
      Algebra.trace ℚ (QuadField c) (omega c) -
        Algebra.trace ℚ (QuadField c) (algebraMap ℚ (QuadField c) c) := by
    rw [omega_sq]
    exact (Algebra.trace ℚ (QuadField c)).map_sub (omega c)
      (algebraMap ℚ (QuadField c) c)
  rw [h1, trace_omega, htr_c]

/-- (iv) Дискриминант ℚ-базиса (1, ω) поля K_c равен 1 − 4c
(матрица следов [[2, 1], [1, 1−2c]], det = 2(1−2c) − 1 = 1 − 4c; c-обобщение
вычисления из `ParamGround.discr_field_of_obasis`). -/
theorem discr_of_basis (b : Module.Basis (Fin 2) ℚ (QuadField c))
    (hb0 : b 0 = 1) (hb1 : b 1 = omega c) :
    Algebra.discr ℚ b = 1 - 4 * c := by
  have h00 : Algebra.trace ℚ (QuadField c) (b 0 * b 0) = 2 := by
    rw [hb0]
    simpa using trace_one
  have h01 : Algebra.trace ℚ (QuadField c) (b 0 * b 1) = 1 := by
    rw [hb0, hb1]
    simpa using trace_omega
  have h10 : Algebra.trace ℚ (QuadField c) (b 1 * b 0) = 1 := by
    rw [hb1, hb0]
    simpa using trace_omega
  have h11 : Algebra.trace ℚ (QuadField c) (b 1 * b 1) = 1 - 2 * c := by
    rw [hb1]
    simpa [pow_two] using trace_omega_sq
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [h00, h01, h10, h11]
  ring

end FieldTheory

section DiscrField

/-- (iv) Дискриминант числового поля: если (1, ω) — ℤ-базис кольца целых 𝓞 K_c
(c = cZ ∈ ℤ, 1 ≤ c), то `NumberField.discr K_c = 1 − 4·cZ`.
Обобщение `ParamGround.discr_field_of_obasis` (там cZ = (p+1)/4, значение −p). -/
theorem discr_field_of_obasis {c : ℚ} [Fact (1 ≤ c)] {cZ : ℤ} (hcZ : (cZ : ℚ) = c)
    (b : Module.Basis (Fin 2) ℤ (𝓞 (QuadField c)))
    (hb0 : (b 0 : QuadField c) = 1) (hb1 : (b 1 : QuadField c) = omega c) :
    NumberField.discr (QuadField c) = 1 - 4 * cZ := by
  let bQ' : Module.Basis (Fin 2) ℚ (QuadField c) :=
    b.localizationLocalization ℚ (nonZeroDivisors ℤ) (QuadField c)
  have hbQ0 : bQ' 0 = (1 : QuadField c) := by
    simpa [bQ', hb0]
  have hbQ1 : bQ' 1 = omega c := by
    simpa [bQ', hb1]
  have hdiscrQ : Algebra.discr ℚ bQ' = 1 - 4 * c := discr_of_basis bQ' hbQ0 hbQ1
  have hdiscrZ : Algebra.discr ℤ b = 1 - 4 * cZ := by
    have hloc : (Algebra.discr ℤ b : ℚ) = Algebra.discr ℚ bQ' := by
      have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ)
        (Sₘ := QuadField c) (M := nonZeroDivisors ℤ) b
      simpa [bQ'] using h.symm
    have hd : (Algebra.discr ℤ b : ℚ) = ((1 - 4 * cZ : ℤ) : ℚ) := by
      rw [hloc, hdiscrQ, ← hcZ]
      push_cast
      ring
    exact Rat.intCast_injective hd
  exact (NumberField.discr_eq_discr (QuadField c) b).symm.trans hdiscrZ

end DiscrField

-- =====================================================================
-- §4. МОСТЫ: param-конвейер — частный случай c = (p+1)/4
-- =====================================================================

/-- Многочлен fQ при c = (p+1)/4 — это в точности f-многочлен param-конвейера. -/
theorem param_fQ (p : ℕ) : fQ (ParamGround.cP p : ℚ) = ParamGround.fQ p := rfl

/-- (б) `ParamGround.norm_form_goal` закрывается ОБЩЕЙ формой нормы `norm_form_of_mul_conj`:
param-случай c = (p+1)/4 — частный (демонстрация полезности кирпича §1). -/
theorem param_norm_form_goal {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] :
    ParamGround.norm_form_goal (p := p) := by
  unfold ParamGround.norm_form_goal
  intro a b
  have hσ : ParamGround.sigmaRing (algebraMap ℚ (ParamGround.KP p) a +
        algebraMap ℚ (ParamGround.KP p) b * ParamGround.omegaP p) =
      algebraMap ℚ (ParamGround.KP p) a +
        algebraMap ℚ (ParamGround.KP p) b * (1 - ParamGround.omegaP p) := by
    rw [map_add, ParamGround.sigmaRing_algebraMap, map_mul,
      ParamGround.sigmaRing_algebraMap, ParamGround.sigmaRing_omegaP]
  rw [hσ]
  refine norm_form_of_mul_conj (c := (ParamGround.cP p : ℚ)) a b (ParamGround.omegaP p) ?_
  rw [ParamGround.natCast_eq_ratCast]
  exact ParamGround.omega_mul_conj

/-- (iv)+(б) Дискриминант param-поля K_p через общий кирпич: при наличии ℤ-базиса (1, ω_p)
`NumberField.discr (KP p) = 1 − 4·cP p = −p` — частный случай `discr_field_of_obasis`. -/
theorem param_discr_recovered {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (ParamGround.KP p)))
    (hb0 : (b 0 : ParamGround.KP p) = 1) (hb1 : (b 1 : ParamGround.KP p) = ParamGround.omegaP p) :
    NumberField.discr (ParamGround.KP p) = -((p : ℕ) : ℤ) := by
  haveI : Fact ((1 : ℚ) ≤ (ParamGround.cP p : ℚ)) :=
    ⟨by exact_mod_cast ParamGround.cP_ge_one (Fact.out : p % 4 = 3)⟩
  have h := discr_field_of_obasis (c := (ParamGround.cP p : ℚ))
    (cZ := (ParamGround.cP p : ℤ)) (by push_cast; ring) b hb0 hb1
  rw [show (1 : ℤ) - 4 * (ParamGround.cP p : ℤ) = -(p : ℤ) from
    ParamGround.neg_discr_int (Fact.out : p % 4 = 3)] at h
  exact h

-- =====================================================================
-- §5. КИРПИЧ-2 (заготовка glueM): МОДУЛЬ-ПАРАМЕТРИЧЕСКИЙ CRT-ХАРАКТЕР
-- =====================================================================

/-- m + n взаимно просто с m·n, если m взаимно просто с n. -/
theorem coprime_add_mul {m n : ℕ} (h : m.Coprime n) : (m + n).Coprime (m * n) := by
  rw [Nat.coprime_mul_iff_right]
  exact ⟨Nat.coprime_self_add_left.mpr h.symm, Nat.coprime_add_self_left.mpr h⟩

/-- ψ_m ⊗ ψ_n — CRT-произведение стандартных аддитивных характеров на ZMod (m·n)
(модуль-параметрическая версия `OctalSpike.psiCRT`; там (m, n) = (5, p)). -/
noncomputable def psiCRTGen {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    AddChar (ZMod (m * n)) ℂ :=
  (ZMod.stdAddChar (N := m)).compAddMonoidHom (OctalSpike.crtFst h).toAddMonoidHom *
    (ZMod.stdAddChar (N := n)).compAddMonoidHom (OctalSpike.crtSnd h).toAddMonoidHom

private lemma exp_arith (m n : ℕ) [NeZero m] [NeZero n] :
    2 * (Real.pi : ℂ) * Complex.I / (m : ℂ) + 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) + (n : ℂ)) / ((m : ℂ) * (n : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  ring

/-- НОРМАЛЬНАЯ ФОРМА модуль-параметрического характера: ψ_m ⊗ ψ_n = ζ_{mn}^{m+n},
т.е. стандартный характер ZMod (m·n) со сдвигом на m+n (m+n взаимно просто с m·n). -/
theorem psiCRTGen_eq_mulShift {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (h : m.Coprime n) :
    psiCRTGen h = (ZMod.stdAddChar (N := m * n)).mulShift
      ((ZMod.unitOfCoprime (m + n) (coprime_add_mul h) : (ZMod (m * n))ˣ) :
        ZMod (m * n)) := by
  apply OctalSpike.addChar_ext_one
  simp only [psiCRTGen, AddChar.mul_apply, AddChar.compAddMonoidHom_apply,
    AddChar.mulShift_apply, mul_one]
  rw [show (OctalSpike.crtFst h).toAddMonoidHom 1 = (1 : ZMod m) from
      map_one (OctalSpike.crtFst h),
    show (OctalSpike.crtSnd h).toAddMonoidHom 1 = (1 : ZMod n) from
      map_one (OctalSpike.crtSnd h),
    OctalSpike.stdAddChar_one m, OctalSpike.stdAddChar_one n,
    ZMod.coe_unitOfCoprime (m + n) (coprime_add_mul h)]
  rw [show (((m + n : ℕ)) : ZMod (m * n)) =
    ((((m + n : ℕ)) : ℤ) : ZMod (m * n)) by simp]
  rw [ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  exact exp_arith m n

/-- ПЕРЕКРЁСТНЫЙ МНОЖИТЕЛЬ гауссовых сумм при CRT (конвенция §2.3 плана):
для взаимно простых m, n и характеров χ₁ (mod m), χ₂ (mod n)
τ(χ₁ ⊗ χ₂, ζ_{mn}) = (χ₁ ⊗ χ₂)(m+n) · τ(χ₁) · τ(χ₂),
где ζ_{mn} = `ZMod.stdAddChar` (стандартный характер), а произведение характеров —
подъём вдоль CRT (`OctalSpike.pull` × `OctalSpike.crtFst/crtSnd`).
Это база для τ(χ_{−5p}) = i√(5p) и τ(χ_{−8p}) = i√(8p) (m = 5/8, n = p). -/
theorem gaussSum_crt_stdAddChar {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (h : m.Coprime n) (χ₁ : MulChar (ZMod m) ℂ) (χ₂ : MulChar (ZMod n) ℂ) :
    gaussSum (OctalSpike.pull χ₁ (OctalSpike.crtFst h).toMonoidHom *
        OctalSpike.pull χ₂ (OctalSpike.crtSnd h).toMonoidHom)
      (ZMod.stdAddChar (N := m * n)) =
    (OctalSpike.pull χ₁ (OctalSpike.crtFst h).toMonoidHom *
        OctalSpike.pull χ₂ (OctalSpike.crtSnd h).toMonoidHom)
      ((ZMod.unitOfCoprime (m + n) (coprime_add_mul h) : (ZMod (m * n))ˣ) :
        ZMod (m * n)) *
      (gaussSum χ₁ (ZMod.stdAddChar (N := m)) * gaussSum χ₂ (ZMod.stdAddChar (N := n))) := by
  have hψ : psiCRTGen h = (ZMod.stdAddChar (N := m * n)).mulShift
      ((ZMod.unitOfCoprime (m + n) (coprime_add_mul h) : (ZMod (m * n))ˣ) :
        ZMod (m * n)) :=
    psiCRTGen_eq_mulShift h
  have hcrt : gaussSum (OctalSpike.pull χ₁ (OctalSpike.crtFst h).toMonoidHom *
        OctalSpike.pull χ₂ (OctalSpike.crtSnd h).toMonoidHom) (psiCRTGen h) =
      gaussSum χ₁ (ZMod.stdAddChar (N := m)) * gaussSum χ₂ (ZMod.stdAddChar (N := n)) := by
    simpa [psiCRTGen] using
      OctalSpike.gaussSum_crt h χ₁ χ₂ (ZMod.stdAddChar (N := m)) (ZMod.stdAddChar (N := n))
  have hmul := gaussSum_mulShift (OctalSpike.pull χ₁ (OctalSpike.crtFst h).toMonoidHom *
        OctalSpike.pull χ₂ (OctalSpike.crtSnd h).toMonoidHom)
      (ZMod.stdAddChar (N := m * n))
      (ZMod.unitOfCoprime (m + n) (coprime_add_mul h))
  rw [← hmul]
  congr 1
  rw [← hψ]
  exact hcrt

/-- Совместимость с `OctalSpike`: при (m, n) = (5, p) `psiCRTGen` — это `OctalSpike.psiCRT`. -/
theorem psiCRTGen_five (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) :
    psiCRTGen (m := 5) (n := p) h = OctalSpike.psiCRT p h := rfl

/-- Численная сверка нормальной формы на модуле 15 (p = 3): ψ₅ ⊗ ψ₃ = ζ₁₅⁸.
(Вместе с `OctalSpike.tau_chi15`: τ(χ₁₅) = i√15 и χ₁₅(8) = χ₅(3)·χ₃(2) = 1 — ориентация
перекрёстного множителя `gaussSum_crt_stdAddChar` согласована со спайком.) -/
example : psiCRTGen (m := 5) (n := 3) (by decide : Nat.Coprime 5 3) =
    (ZMod.stdAddChar (N := 15)).mulShift ((8 : ℕ) : ZMod 15) := by
  simpa using psiCRTGen_eq_mulShift (m := 5) (n := 3) (by decide : Nat.Coprime 5 3)

end QuadGeneric
