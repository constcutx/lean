import k6p_qr
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# k6p_kd.lean — KD-КЛАССИФИКАЦИЯ для K6p = ℚ(√−6p) (третий файл K6p-конвейера)
(namespace `K6pKD`; импорты: k6p_qr → k6p_ground → quad_generic; mathlib @5aedf732)

По образцу `k6p_kd.lean` (K6p = ℚ(√−6p)) и `k5p_kd.lean` (K5p = ℚ(√−5p)) —
поточечная адаптация «чистого» шаблона T2 под составной дискриминант
−24p = 4·(−6p): ТРИ разветвлённых простых (2, 3 и p; в k6p — два).

Дано (k6p_ground): K6p = ℚ(ω), ω² = −6p, f6 = X² + 6p, σ: ω ↦ −ω, tr ω = 0,
норма N(a+bω) = a² + 6p·b², 𝓞 = ℤ[ω] (спуск `integral_basis_coord`, p ≠ 3),
minpoly ℚ ω = f6; (k6p_qr): корень f6 mod q ⟺ χ_{−24p}(q) = 1 (q ∉ {2,3,p}),
разветвления q = 2, 3, p (единственный двойной корень x = 0).

ВАЖНО (p ≠ 3): конвейер K6p исключает p = 3 (6·3 = 18 не бесквадратно,
ℤ[√−18] ≠ 𝓞(ℚ(√−2))). Поэтому экспоненциальный слой KD (`adjoin_top_theta`,
`exponent(ω) = 1`, `exponent_theta_not_dvd`) и все зависящие от него декларации
несут гипотезу `p ≠ 3` — внутри секций как экземпляр `[hp3' : Fact (p ≠ 3)]`,
а публичные цели заземления принимают `hp3' : p ≠ 3` явным аргументом.
Чисто полиномиальный слой (§2, разбор 2 и 3 из k6p_qr) от p ≠ 3 не зависит.

Здесь (0 sorry/axiom/admit/unsafe):

  §1. ЗАЗЕМЛЕНИЕ KD-БАЗЫ: (1, ω) ℤ-порождает 𝓞 K6p (p ≠ 3) ⟹ `adjoin_top_theta`
      (закрывает `K6pGround.ground_goal_ringOfIntegers`), exponent(ω) = 1,
      minpoly ℤ ω = f6Z (p ≠ 3 не нужен), minpoly mod q = f6mod.
  §2. ДВОЙНЫЕ КОРНИ (ТРИ ветви): f6 mod 2 = f6 mod 3 = f6 mod p = X² = (X−0)²
      (2 | 6p, 3 | 6p, p | 6p); общие полиномиальные кирпичи над кольцом.
  §3. KD-КЛАССИФИКАЦИЯ (q — ЛЮБОЕ простое; θ = omegaK6_int p, exponent = 1):
      * расщепление (q ∉ {2,3,p}, корень x): РОВНО два простых идеала над (q):
        P⁺ (фактор X−x) и P⁻ (фактор X+x); инерция 1, норма q, P⁺ ≠ P⁻;
      * инерция (q ∉ {2,3,p}, корней нет): РОВНО один простой идеал над (q):
        инерция 2, норма q²;
      * разветвления q = 2, q = 3, q = p: f6mod q = (X−0)² ⟹ РОВНО один
        простой над (q): 𝔭₂ = PramTwoKD, 𝔭₃ = PramThreeKD, 𝔭_p = PramPKD;
        инерция 1, нормы 2, 3, p.
  §4. KD-SPAN-ФОРМЫ: 𝔭₂ = (2, ω), 𝔭₃ = (3, ω), 𝔭_p = (p, ω).
  §5. ФОРМЫ РАЗЛОЖЕНИЙ (равенство через нормы + делимость; finrank ℤ (𝓞 K6p) = 2):
      * split (q ∉ {2,3,p}, корень x):  q·𝓞 = 𝔭₁·𝔭₂ (`split_ideal_form_closed`);
      * inert (q ∉ {2,3,p}, корней нет): q·𝓞 = 𝔭   (`inert_ideal_form_closed`);
      * ramified 2: 2·𝓞 = 𝔭₂²;
      * ramified 3: 3·𝓞 = 𝔭₃² (НОВОЕ vs k6p);
      * ramified p: p·𝓞 = 𝔭_p².
      ЗАКРЫВАЮТСЯ цели заземления `ground_goal_ramified_two/three/p`,
      `ground_goal_split`, `ground_goal_ringOfIntegers` (все — при p ≠ 3).
  §6. QR-СВОДКА (χ_{−24p} = χ₄χ₈(q/3)(q/p)), дихотомия норм, ЦЕЛИ СЛЕДУЮЩЕГО
      ФАЙЛА (k6p_basis_close): ℤ-базис (1, ω) 𝓞 K6p (`ground_goal_obasis`)
      и discr K6p = −24p (`ground_goal_discr`) — def-цели `next_file_goals`.
  §7. ВИТРИНЫ p = 7, 11: 13-расщепление, 5/11-инерция, 2-, 3- и 7-разветвление
      (𝔭₂ = (2, ω), 𝔭₃ = (3, ω), 𝔭₇ = (7, ω)).

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k6p_kd.lean
-/


set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial K6pGround

namespace K6pKD

-- =====================================================================
-- §0. ОБОЗНАЧЕНИЯ: f6mod, общие полиномиальные кирпичи (x + y = 0)
-- =====================================================================

section defs

variable {p : ℕ}

/-- f6 mod q = X² + 6p как многочлен над ZMod q (в отличие от K5p здесь НЕТ
члена −X и нет c: «чистый» X² + 6p). -/
def f6mod (p q : ℕ) : (ZMod q)[X] :=
  X ^ 2 + C (((6 * p : ℕ)) : ZMod q)

end defs

section helpers

/-- x² = −c из x² + c = 0 (любое кольцо). -/
lemma sq_eq_neg {R : Type*} [Ring R] {x c : R} (hx : x ^ 2 + c = 0) :
    x ^ 2 = -c :=
  add_eq_zero_iff_eq_neg.mp hx

/-- (X−C x)·(X−C y) = X² + C c при x+y = 0 и x·y = c (любое коммутативное
кольцо; для K6p второй корень −x, а не 1−x как в K5p). -/
lemma X_sub_C_mul_X_sub_C {R : Type*} [CommRing R] {x y c : R}
    (hsum : x + y = 0) (hprod : x * y = c) :
    (X - C x) * (X - C y) = (X : R[X]) ^ 2 + C c := by
  calc
    (X - C x) * (X - C y)
        = X * X - X * C y - C x * X + C x * C y := by ring
    _ = (X : R[X]) ^ 2 - C y * X - C x * X + C (x * y) := by
          rw [← pow_two, mul_comm (X : R[X]) (C y), ← Polynomial.C_mul]
    _ = (X : R[X]) ^ 2 - (C y + C x) * X + C (x * y) := by ring
    _ = (X : R[X]) ^ 2 - C (y + x) * X + C (x * y) := by rw [← Polynomial.C_add]
    _ = (X : R[X]) ^ 2 + C c := by
          rw [show y + x = 0 by rw [add_comm]; exact hsum, hprod, Polynomial.C_0]
          ring

/-- (X−C x)² = X² + C c при x+x = 0 и x·x = c (двойной корень). -/
lemma X_sub_C_sq {R : Type*} [CommRing R] {x c : R}
    (hsum : x + x = 0) (hprod : x * x = c) :
    (X - C x) ^ 2 = (X : R[X]) ^ 2 + C c := by
  rw [pow_two]
  exact X_sub_C_mul_X_sub_C hsum hprod

end helpers

-- =====================================================================
-- §1. ЗАЗЕМЛЕНИЕ KD-БАЗЫ: 𝓞 K6p = ℤ[ω] (p ≠ 3), exponent = 1, minpoly ℤ ω = f6Z
-- =====================================================================

section ground_base

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ((k : 𝓞 K6p) : K6p) = (k : K6p). -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 (K6P p)) : K6P p) = (k : K6P p) := rfl

/-- alg_rat(k) = (k : K6p): ℚ-вложение целого k. -/
lemma alg_rat_int (k : ℤ) : algebraMap ℚ (K6P p) (k : ℚ) = (k : K6P p) := by
  norm_num

/-- int_elem p k = (k : 𝓞 K6p). -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem (p := p) k = (k : 𝓞 (K6P p)) := by
  apply Subtype.ext
  change algebraMap ℚ (K6P p) (k : ℚ) = ((k : 𝓞 (K6P p)) : K6P p)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

/-- 𝓞 K6p бесконечно (свободный ℤ-модуль ненулевого ранга). -/
instance instInfinite_ringOfIntegers : Infinite (𝓞 (K6P p)) :=
  Module.Free.infinite ℤ (𝓞 (K6P p))

/-- map f6Z в ℚ = f6 (T2-шаблон: X² + 6p). -/
lemma f6Z_map_rat : (f6Z p).map (algebraMap ℤ ℚ) = f6 p := by
  have hc : (algebraMap ℤ ℚ) (((6 * p : ℕ)) : ℤ) = 6 * (p : ℚ) := by
    rw [map_natCast, Nat.cast_mul]
    norm_num
  unfold f6Z f6
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hc]

/-- map f6Z в (ZMod q)[X] = f6mod p q. -/
lemma f6Z_map_zmod (q : ℕ) : (f6Z p).map (Int.castRingHom (ZMod q)) = f6mod p q := by
  have hc : (Int.castRingHom (ZMod q)) (((6 * p : ℕ)) : ℤ) = (((6 * p : ℕ)) : ZMod q) :=
    map_natCast _ _
  unfold f6Z f6mod
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hc]

/-- aeval θ (f6Z p) = 0 в кольце целых. -/
lemma aeval_theta_f6Z : Polynomial.aeval (omegaK6_int p) (f6Z p) = 0 := by
  have hsub : (omegaK6_int p : 𝓞 (K6P p)) ^ 2 + (((6 * p : ℕ)) : 𝓞 (K6P p)) = 0 := by
    apply Subtype.ext
    change (omegaK6 p) ^ 2 + ((6 * p : ℕ) : K6P p) = 0
    exact omegaK6_sq_add_nat p
  simpa [f6Z, Polynomial.aeval_def] using hsub

/-- ω² + 6p = 0 в 𝓞 (Subtype-форма; база для KD-форм разложений). -/
lemma theta_sq_add :
    (omegaK6_int p : 𝓞 (K6P p)) ^ 2 + (((6 * p : ℕ)) : 𝓞 (K6P p)) = 0 := by
  apply Subtype.ext
  change (omegaK6 p) ^ 2 + ((6 * p : ℕ) : K6P p) = 0
  exact omegaK6_sq_add_nat p

/-- ω² = −6p в 𝓞 (следствие theta_sq_add). -/
lemma theta_sq_neg :
    (omegaK6_int p : 𝓞 (K6P p)) ^ 2 = -(((6 * p : ℕ)) : 𝓞 (K6P p)) :=
  add_eq_zero_iff_eq_neg.mp (theta_sq_add (p := p))

/-- θ = omegaK6_int цел над ℤ. -/
lemma theta_isIntegral : IsIntegral ℤ (omegaK6_int p) :=
  ⟨f6Z p, f6Z_monic p, aeval_theta_f6Z⟩

/-- minpoly ℤ ω = f6Z p (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ). -/
lemma minpolyZ_eq_f6Z : minpoly ℤ (omegaK6_int p) = f6Z p := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 (K6P p))
    ℚ (K6P p) (s := omegaK6_int p) theta_isIntegral
  have hmap : (minpoly ℤ (omegaK6_int p)).map (algebraMap ℤ ℚ) = f6 p := by
    simpa [minpoly_omegaK6 (p := p)] using hfl.symm
  have hpZmap : (f6Z p).map (algebraMap ℤ ℚ) = f6 p := f6Z_map_rat
  have hmapeq : (minpoly ℤ (omegaK6_int p)).map (algebraMap ℤ ℚ) =
      (f6Z p).map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omegaK6_int p)).map (algebraMap ℤ ℚ) = f6 p := hmap
      _ = (f6Z p).map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- map minpoly ℤ ω = f6mod p q. -/
lemma minpoly_map_eq_f6mod (q : ℕ) :
    map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)) = f6mod p q := by
  rw [minpolyZ_eq_f6Z]
  exact f6Z_map_zmod q

section exponent_base

variable [hp3' : Fact (p ≠ 3)]

/-- представление целого элемента: x0 = (a : 𝓞) + (b : 𝓞)·omegaK6_int. -/
lemma integral_basis_internal (x0 : 𝓞 (K6P p)) : ∃ a b : ℤ,
    x0 = int_elem (p := p) a + int_elem (p := p) b * omegaK6_int p := by
  rcases integral_basis_coord (p := p) x0 hp3'.out with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K6P p) = (int_elem (p := p) a : K6P p) +
    (int_elem (p := p) b : K6P p) * omegaK6 p
  rw [hx]
  simp

/-- ℤ[omegaK6_int p] = ⊤ (𝓞 K6p = ℤ[ω], p ≠ 3); база exponent(ω) = 1. -/
lemma adjoin_top_theta : Algebra.adjoin ℤ ({omegaK6_int p} : Set (𝓞 (K6P p))) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 (K6P p)) := Algebra.adjoin ℤ ({omegaK6_int p} : Set (𝓞 (K6P p)))
  have hSt : omegaK6_int p ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omegaK6_int p)
  have hScalar (k : ℤ) : (k : 𝓞 (K6P p)) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent(ω) = 1. -/
lemma exponent_omegaK6_one : RingOfIntegers.exponent (omegaK6_int p) = 1 :=
  (RingOfIntegers.exponent_eq_one_iff (θ := omegaK6_int p)).mpr adjoin_top_theta

/-- q ∤ exponent(ω) для любого простого q (применимость KD-биекции). -/
lemma exponent_theta_not_dvd {q : ℕ} [Fact q.Prime] :
    ¬ q ∣ RingOfIntegers.exponent (omegaK6_int p) := by
  rw [exponent_omegaK6_one]
  intro h
  have hq1 : q = 1 := Nat.dvd_one.mp h
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  omega

end exponent_base

end ground_base

-- =====================================================================
-- §2. АРИФМЕТИКА 6p И ДВОЙНЫЕ КОРНИ (2, 3 и p): все корни x = 0
-- =====================================================================

section double_roots

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- (6p : ZMod 2) = 0: 2 | 6p. -/
lemma six_p_eq_zero_mod_two : (((6 * p : ℕ)) : ZMod 2) = 0 :=
  (ZMod.natCast_eq_zero_iff (6 * p) 2).mpr ⟨3 * p, by ring⟩

/-- (6p : ZMod 3) = 0: 3 | 6p (НОВОЕ — «слой тройки»). -/
lemma six_p_eq_zero_mod_three : (((6 * p : ℕ)) : ZMod 3) = 0 :=
  (ZMod.natCast_eq_zero_iff (6 * p) 3).mpr ⟨2 * p, by ring⟩

/-- (6p : ZMod p) = 0: p | 6p. -/
lemma six_p_eq_zero_mod_p : (((6 * p : ℕ)) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff (6 * p) p).mpr ⟨6, by ring⟩

/-- f6 mod 2 = X² = (X−0)² (двойной корень 0, ветвь 2). -/
lemma two_sq_double_root : (X - C (0 : ZMod 2)) ^ 2 = f6mod p 2 := by
  have hsum : (0 : ZMod 2) + 0 = 0 := by norm_num
  have hprod : (0 : ZMod 2) * 0 = (((6 * p : ℕ)) : ZMod 2) := by
    rw [six_p_eq_zero_mod_two]
    norm_num
  have h := X_sub_C_sq (R := ZMod 2) (x := (0 : ZMod 2))
    (c := (((6 * p : ℕ)) : ZMod 2)) hsum hprod
  simpa [f6mod] using h

/-- f6 mod 3 = X² = (X−0)² (двойной корень 0, ветвь 3; НОВОЕ vs k2p). -/
lemma three_sq_double_root : (X - C (0 : ZMod 3)) ^ 2 = f6mod p 3 := by
  have hsum : (0 : ZMod 3) + 0 = 0 := by norm_num
  have hprod : (0 : ZMod 3) * 0 = (((6 * p : ℕ)) : ZMod 3) := by
    rw [six_p_eq_zero_mod_three]
    norm_num
  have h := X_sub_C_sq (R := ZMod 3) (x := (0 : ZMod 3))
    (c := (((6 * p : ℕ)) : ZMod 3)) hsum hprod
  simpa [f6mod] using h

/-- f6 mod p = X² = (X−0)² (двойной корень 0, ветвь p). -/
lemma p_sq_double_root : (X - C (0 : ZMod p)) ^ 2 = f6mod p p := by
  have hsum : (0 : ZMod p) + 0 = 0 := by norm_num
  have hprod : (0 : ZMod p) * 0 = (((6 * p : ℕ)) : ZMod p) := by
    rw [six_p_eq_zero_mod_p]
    norm_num
  have h := X_sub_C_sq (R := ZMod p) (x := (0 : ZMod p))
    (c := (((6 * p : ℕ)) : ZMod p)) hsum hprod
  simpa [f6mod] using h

end double_roots

-- =====================================================================
-- §3. KD-КЛАССИФИКАЦИЯ для ЛЮБОГО простого q (K = K6P p, θ = omegaK6_int p)
-- =====================================================================

section kd

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]

/-- deg f6mod p q = 2. -/
lemma f6mod_natDegree : (f6mod p q).natDegree = 2 := by
  unfold f6mod
  exact Polynomial.natDegree_X_pow_add_C

/-- f6mod p q моничен. -/
lemma f6mod_monic : (f6mod p q).Monic := by
  unfold f6mod
  exact Polynomial.monic_X_pow_add_C (n := 2)
    (a := (((6 * p : ℕ)) : ZMod q)) (by norm_num : (2 : ℕ) ≠ 0)

/-- f6mod p q ≠ 0. -/
lemma f6mod_ne_zero : f6mod p q ≠ 0 :=
  f6mod_monic.ne_zero

/-- второй корень: x корень ⟹ −x корень. -/
lemma second_root {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    (-x) ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0 := by
  rw [neg_sq]
  exact hx

/-- f6mod p q = (X−x)(X+x) при корне x. -/
lemma f6mod_splits {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    f6mod p q = (X - C x) * (X - C (-x)) := by
  have hsum : x + (-x) = (0 : ZMod q) := by ring
  have hprod : x * (-x) = (((6 * p : ℕ)) : ZMod q) := by
    calc
      x * (-x) = -x ^ 2 := by ring
      _ = -(-(((6 * p : ℕ)) : ZMod q)) := by rw [sq_eq_neg hx]
      _ = (((6 * p : ℕ)) : ZMod q) := by ring
  have hmain := X_sub_C_mul_X_sub_C hsum hprod
  unfold f6mod
  exact hmain.symm

/-- (6p : ZMod q) ≠ 0 при q ∉ {2, 3, p} (иначе q | 6p ⟹ q ∈ {2, 3, p}). -/
lemma six_p_ne_zero_zmod (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    (((6 * p : ℕ)) : ZMod q) ≠ 0 := fun hc =>
  K6pQR.neg_6p_ne_zero (p := p) (q := q) hq2 hq3 hpq (by rw [hc, neg_zero])

/-- x ≠ −x при q ∉ {2,3,p} (иначе 2x = 0 ⟹ x = 0 ⟹ 6p ≡ 0 mod q). -/
lemma root_ne_conj (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) (hxeq : x = -x) : False := by
  have hxx : x + x = 0 := (eq_neg_iff_add_eq_zero (a := x) (b := x)).mp hxeq
  have h2x : 2 * x = 0 := by
    calc
      2 * x = x + x := by ring
      _ = 0 := hxx
  have hx0 : x = 0 := by
    have htwo : (2 : ZMod q) ≠ 0 := by
      intro hzero
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      have h2le : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
      exact hq2 (by omega)
    rcases mul_eq_zero.mp h2x with h | h
    · exact absurd h htwo
    · exact h
  have hc0 : (((6 * p : ℕ)) : ZMod q) = 0 := by
    simpa [hx0] using hx
  exact six_p_ne_zero_zmod hq2 hq3 hpq hc0

/-- нет корней ⟹ f6mod p q неприводим (deg 2). -/
lemma f6mod_irreducible_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    Irreducible (f6mod p q) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f6mod_natDegree]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f6mod] using hx

/-- f6mod p q ∈ monicFactorsMod θ q (нет корней). -/
lemma f6mod_mem_monicFactors_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    f6mod p q ∈ RingOfIntegers.monicFactorsMod (omegaK6_int p) q := by
  change f6mod p q ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)))).toFinset
  rw [minpoly_map_eq_f6mod q]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (f6mod_ne_zero)]
  exact ⟨f6mod_irreducible_of_no_root hnroot, f6mod_monic, dvd_rfl⟩

/-- (X−C x) ∈ monicFactorsMod θ q при корне x. -/
lemma split_factorA_mem {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omegaK6_int p) q := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)))).toFinset
  rw [minpoly_map_eq_f6mod q]
  rw [f6mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (-x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (-x), rfl⟩⟩

/-- (X−C (−x)) ∈ monicFactorsMod θ q при корне x. -/
lemma split_factorB_mem {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    (X - C (-x)) ∈ RingOfIntegers.monicFactorsMod (omegaK6_int p) q := by
  change (X - C (-x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)))).toFinset
  rw [minpoly_map_eq_f6mod q]
  rw [f6mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (-x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (-x), Polynomial.monic_X_sub_C (-x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- (X−C r) ∈ monicFactorsMod θ q при двойном корне r: (X−Cr)² = f6mod p q. -/
lemma ram_factor_mem (r : ZMod q) (hr : (X - C r) ^ 2 = f6mod p q) :
    (X - C r) ∈ RingOfIntegers.monicFactorsMod (omegaK6_int p) q := by
  change (X - C r) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)))).toFinset
  rw [minpoly_map_eq_f6mod q]
  rw [← hr]
  rw [pow_two]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C r, Polynomial.monic_X_sub_C r, ⟨X - C r, rfl⟩⟩

/-- тип «простой идеал над (q)». -/
abbrev OverQ (p q : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] [Fact q.Prime] : Type :=
  (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 (K6P p))

/-- IsPrime-свидетель элемента OverQ. -/
lemma isPrime_of_over (Q : OverQ p q) : (Q : Ideal (𝓞 (K6P p))).IsPrime := Q.2.1

/-- LiesOver-свидетель элемента OverQ. -/
lemma liesOver_of_over (Q : OverQ p q) :
    (Q : Ideal (𝓞 (K6P p))).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := Q.2.2

section kd_dep

variable [hp3' : Fact (p ≠ 3)]

/-- простой идеал над (q) при отсутствии корней (единственный; KD). -/
def PinertKD (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p) (θ := omegaK6_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm
      ⟨f6mod p q, f6mod_mem_monicFactors_of_no_root hnroot⟩

/-- первый расщепляющий идеал над (q): фактор X−x. -/
def PsplitA {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p) (θ := omegaK6_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй расщепляющий идеал над (q): фактор X−(−x) = X+x. -/
def PsplitB {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p) (θ := omegaK6_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm
      ⟨X - C (-x), split_factorB_mem hx⟩

/-- разветвлённый идеал над (q): фактор X−r (r — двойной корень). -/
def PramifiedKD (r : ZMod q) (hr : (X - C r) ^ 2 = f6mod p q) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p) (θ := omegaK6_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C r, ram_factor_mem r hr⟩

end kd_dep

/-- монический неприводимый Q ∈ normalizedFactors A, A неприводим монический ⟹ Q = A. -/
private lemma monic_irred_eq_of_mem_normalizedFactors {F : Type} [Field F] [DecidableEq F]
    {A Q : F[X]} (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset)
    (hA : Irreducible A) (hAm : A.Monic) : Q = A := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors A :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F) hA.ne_zero).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  exact Polynomial.eq_of_monic_of_associated hQmon hAm
    (associated_of_dvd_dvd hQdvd (hQirr.dvd_symm hA hQdvd))

/-- монический неприводимый Q | A·B ⟹ Q = A ∨ Q = B. -/
private lemma monic_irred_mem_dvd {F : Type} [Field F] [DecidableEq F] {A B Q : F[X]}
    (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors (A * B)).toFinset)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hA : Irreducible A) (hB : Irreducible B)
    (hAm : A.Monic) (hBm : B.Monic) : Q = A ∨ Q = B := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors (A * B) :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F)
    (mul_ne_zero hA0 hB0)).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  have hQpri : Prime Q := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hQirr
  rcases hQpri.dvd_or_dvd hQdvd with hQA | hQB
  · left
    exact Polynomial.eq_of_monic_of_associated hQmon hAm
      (associated_of_dvd_dvd hQA (hQirr.dvd_symm hA hQA))
  · right
    exact Polynomial.eq_of_monic_of_associated hQmon hBm
      (associated_of_dvd_dvd hQB (hQirr.dvd_symm hB hQB))

/-- классификация: монический фактор minpoly mod q (нет корней) равен f6mod p q. -/
lemma inert_classify
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)))).toFinset) :
    Q = f6mod p q := by
  rw [minpoly_map_eq_f6mod q] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := f6mod p q) hQ
    (f6mod_irreducible_of_no_root hnroot) (f6mod_monic)

/-- классификация: монический фактор minpoly mod q (корень x) равен X−x или X+x. -/
lemma split_classify {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0)
    {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)))).toFinset) :
    Q = X - C x ∨ Q = X - C (-x) := by
  rw [minpoly_map_eq_f6mod q] at hQ
  rw [f6mod_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod q) (A := X - C x) (B := X - C (-x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (-x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (-x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (-x))

/-- классификация: монический фактор minpoly mod q (двойной корень r) равен X−r. -/
lemma ram_classify (r : ZMod q) (hr : (X - C r) ^ 2 = f6mod p q) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK6_int p)))).toFinset) :
    Q = X - C r := by
  rw [minpoly_map_eq_f6mod q] at hQ
  rw [← hr] at hQ
  rw [pow_two] at hQ
  rcases monic_irred_mem_dvd (F := ZMod q) (A := X - C r) (B := X - C r) hQ
    (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero
    (Polynomial.irreducible_X_sub_C r) (Polynomial.irreducible_X_sub_C r)
    (Polynomial.monic_X_sub_C r) (Polynomial.monic_X_sub_C r) with h | h
  · exact h
  · exact h

section kd_dep2

variable [hp3' : Fact (p ≠ 3)]

/-- классификация: любой простой над (q) равен PinertKD (нет корней). -/
lemma primesOver_inert_eq
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) (P : OverQ p q) :
    P = PinertKD (q := q) hnroot := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p)
    (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = f6mod p q := inert_classify hnroot hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨f6mod p q, f6mod_mem_monicFactors_of_no_root hnroot⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PinertKD (q := q) hnroot := rfl

/-- классификация: любой простой над (q) равен PsplitA или PsplitB (корень x). -/
lemma primesOver_split_eq {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0)
    (P : OverQ p q) :
    P = PsplitA (q := q) hx ∨ P = PsplitB (q := q) hx := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p)
    (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQclass : Q = X - C x ∨ Q = X - C (-x) := split_classify hx hQm
  rcases hQclass with hQa | hQb
  · left
    calc
      P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
      _ = e.symm ⟨X - C x, split_factorA_mem hx⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQa)
      _ = PsplitA (q := q) hx := rfl
  · right
    calc
      P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
      _ = e.symm ⟨X - C (-x), split_factorB_mem hx⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQb)
      _ = PsplitB (q := q) hx := rfl

/-- классификация: любой простой над (q) равен PramifiedKD (двойной корень r). -/
lemma primesOver_ram_eq (r : ZMod q) (hr : (X - C r) ^ 2 = f6mod p q) (P : OverQ p q) :
    P = PramifiedKD r hr := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p)
    (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = X - C r := ram_classify r hr hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨X - C r, ram_factor_mem r hr⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PramifiedKD r hr := rfl

/-- инерция PinertKD = 2 (степень f6mod p q). -/
lemma PinertKD_inertia
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    (((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (K6P p))).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K6P p) (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := f6mod p q) (f6mod_mem_monicFactors_of_no_root hnroot)
  rw [f6mod_natDegree] at h'
  simpa [PinertKD] using h'

/-- инерция PsplitA = 1. -/
lemma PsplitA_inertia {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    (((PsplitA hx : OverQ p q) : Ideal (𝓞 (K6P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K6P p) (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1. -/
lemma PsplitB_inertia {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    (((PsplitB hx : OverQ p q) : Ideal (𝓞 (K6P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K6P p) (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C (-x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- инерция PramifiedKD = 1 (степень X−r). -/
lemma PramifiedKD_inertia (r : ZMod q) (hr : (X - C r) ^ 2 = f6mod p q) :
    (((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K6P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K6P p) (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C r) (ram_factor_mem r hr)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PramifiedKD] using h'

/-- absNorm PinertKD = q² (инертный случай). -/
lemma PinertKD_norm
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    Ideal.absNorm ((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (K6P p))) = q ^ 2 := by
  let P : Ideal (𝓞 (K6P p)) := (PinertKD hnroot : OverQ p q)
  haveI : P.IsPrime := (PinertKD hnroot : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PinertKD hnroot : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PinertKD_inertia hnroot]

/-- absNorm PsplitA = q. -/
lemma PsplitA_norm {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    Ideal.absNorm ((PsplitA hx : OverQ p q) : Ideal (𝓞 (K6P p))) = q := by
  let P : Ideal (𝓞 (K6P p)) := (PsplitA hx : OverQ p q)
  haveI : P.IsPrime := (PsplitA hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitA hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = q. -/
lemma PsplitB_norm {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    Ideal.absNorm ((PsplitB hx : OverQ p q) : Ideal (𝓞 (K6P p))) = q := by
  let P : Ideal (𝓞 (K6P p)) := (PsplitB hx : OverQ p q)
  haveI : P.IsPrime := (PsplitB hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitB hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitB_inertia hx]
  norm_num

/-- absNorm PramifiedKD = q. -/
lemma PramifiedKD_norm (r : ZMod q) (hr : (X - C r) ^ 2 = f6mod p q) :
    Ideal.absNorm ((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K6P p))) = q := by
  let P : Ideal (𝓞 (K6P p)) := (PramifiedKD r hr : OverQ p q)
  haveI : P.IsPrime := (PramifiedKD r hr : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PramifiedKD r hr : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PramifiedKD_inertia r hr]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ −x при q ∉ {2,3,p}). -/
lemma PsplitA_ne_PsplitB (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    ((PsplitA hx : OverQ p q) : Ideal (𝓞 (K6P p))) ≠
      ((PsplitB hx : OverQ p q) : Ideal (𝓞 (K6P p))) := by
  intro h
  have hS : (PsplitA (q := q) hx : OverQ p q) = PsplitB (q := q) hx := by
    apply Subtype.ext
    exact h
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p)
    (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
  have hEq : (e (PsplitA hx : OverQ p q)).1 = (e (PsplitB hx : OverQ p q)).1 := by
    exact congrArg (fun x : OverQ p q => (e x).1) hS
  have hfac : (X - C x : (ZMod q)[X]) = X - C (-x) := by
    simpa [PsplitA, PsplitB] using hEq
  have hcoeff := congrArg (fun q0 : (ZMod q)[X] => q0.coeff 0) hfac
  have hxeq : x = -x := by
    apply neg_injective
    simpa using hcoeff
  exact (root_ne_conj hq2 hq3 hpq hx) hxeq

end kd_dep2

end kd

-- =====================================================================
-- §3b. СПЕЦИАЛИЗАЦИЯ ВЕТВЕЙ РАЗВЕТВЛЕНИЯ: 𝔭₂ (q = 2), 𝔭₃ (q = 3), 𝔭_p (q = p)
-- =====================================================================

section ramified_specific

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable [hp3' : Fact (p ≠ 3)]

/-- 𝔭₂ — единственный простой над (2): фактор X−0, f6 mod 2 = (X−0)². -/
def PramTwoKD : OverQ p 2 :=
  PramifiedKD (q := 2) (r := (0 : ZMod 2)) two_sq_double_root

/-- 𝔭₃ — единственный простой над (3): фактор X−0, f6 mod 3 = (X−0)² (НОВОЕ). -/
def PramThreeKD : OverQ p 3 :=
  PramifiedKD (q := 3) (r := (0 : ZMod 3)) three_sq_double_root

/-- 𝔭_p — единственный простой над (p): фактор X−0, f6 mod p = (X−0)². -/
def PramPKD : OverQ p p :=
  PramifiedKD (q := p) (r := (0 : ZMod p)) p_sq_double_root

/-- инерция 𝔭₂ = 1. -/
lemma PramTwoKD_inertia :
    (((PramTwoKD (p := p) : OverQ p 2) : Ideal (𝓞 (K6P p))).inertiaDeg ℤ) = 1 := by
  have h := PramifiedKD_inertia (p := p) (q := 2) (r := (0 : ZMod 2)) two_sq_double_root
  simpa [PramTwoKD] using h

/-- инерция 𝔭₃ = 1. -/
lemma PramThreeKD_inertia :
    (((PramThreeKD (p := p) : OverQ p 3) : Ideal (𝓞 (K6P p))).inertiaDeg ℤ) = 1 := by
  have h := PramifiedKD_inertia (p := p) (q := 3) (r := (0 : ZMod 3)) three_sq_double_root
  simpa [PramThreeKD] using h

/-- инерция 𝔭_p = 1. -/
lemma PramPKD_inertia :
    (((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K6P p))).inertiaDeg ℤ) = 1 := by
  have h := PramifiedKD_inertia (p := p) (q := p) (r := (0 : ZMod p)) p_sq_double_root
  simpa [PramPKD] using h

/-- норма 𝔭₂ = 2. -/
lemma PramTwoKD_norm :
    Ideal.absNorm ((PramTwoKD (p := p) : OverQ p 2) : Ideal (𝓞 (K6P p))) = 2 := by
  have h := PramifiedKD_norm (p := p) (q := 2) (r := (0 : ZMod 2)) two_sq_double_root
  simpa [PramTwoKD] using h

/-- норма 𝔭₃ = 3. -/
lemma PramThreeKD_norm :
    Ideal.absNorm ((PramThreeKD (p := p) : OverQ p 3) : Ideal (𝓞 (K6P p))) = 3 := by
  have h := PramifiedKD_norm (p := p) (q := 3) (r := (0 : ZMod 3)) three_sq_double_root
  simpa [PramThreeKD] using h

/-- норма 𝔭_p = p. -/
lemma PramPKD_norm :
    Ideal.absNorm ((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K6P p))) = p := by
  have h := PramifiedKD_norm (p := p) (q := p) (r := (0 : ZMod p)) p_sq_double_root
  simpa [PramPKD] using h

/-- единственность: любой простой над (2) равен 𝔭₂. -/
lemma primesOver_two_eq (P : OverQ p 2) : P = PramTwoKD (p := p) := by
  have h := primesOver_ram_eq (p := p) (q := 2) (r := (0 : ZMod 2)) two_sq_double_root P
  simpa [PramTwoKD] using h

/-- единственность: любой простой над (3) равен 𝔭₃ (НОВОЕ). -/
lemma primesOver_three_eq (P : OverQ p 3) : P = PramThreeKD (p := p) := by
  have h := primesOver_ram_eq (p := p) (q := 3) (r := (0 : ZMod 3)) three_sq_double_root P
  simpa [PramThreeKD] using h

/-- единственность: любой простой над (p) равен 𝔭_p. -/
lemma primesOver_p_eq (P : OverQ p p) : P = PramPKD (p := p) := by
  have h := primesOver_ram_eq (p := p) (q := p) (r := (0 : ZMod p)) p_sq_double_root P
  simpa [PramPKD] using h

end ramified_specific

-- =====================================================================
-- §4. KD-SPAN-ФОРМЫ РАЗВЕТВЛЁННЫХ ИДЕАЛОВ: 𝔭 = (q, θ−a)
-- =====================================================================

section spans

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]
variable [hp3' : Fact (p ≠ 3)]

/-- ОБЩАЯ KD-span-форма разветвлённого идеала: 𝔭 = (q, θ−a), если образ Q = X−C a
mod q равен X−C r (двойной корень). -/
lemma PramifiedKD_span {a : ℤ} (r : ZMod q) (hr : (X - C r) ^ 2 = f6mod p q)
    (har : (Int.castRingHom (ZMod q)) a = r) :
    ((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K6P p))) =
      Ideal.span ({(q : 𝓞 (K6P p)), omegaK6_int p - (a : 𝓞 (K6P p))} :
        Set (𝓞 (K6P p))) := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K6P p)
    (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
  have hQmap : (X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)) = X - C r := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, har]
  have hQ : (X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)) ∈
      RingOfIntegers.monicFactorsMod (omegaK6_int p) q := by
    rw [hQmap]
    exact ram_factor_mem r hr
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K6P p) (θ := omegaK6_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := (X - C a : ℤ[X])) hQ
  have hmemeq : (⟨X - C r, ram_factor_mem r hr⟩ :
        {Q : (ZMod q)[X] // Q ∈ RingOfIntegers.monicFactorsMod (omegaK6_int p) q}) =
      ⟨(X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)), hQ⟩ :=
    Subtype.ext hQmap.symm
  have hae : (Polynomial.aeval (omegaK6_int p) (X - C a : ℤ[X])) =
      omegaK6_int p - (a : 𝓞 (K6P p)) := by
    simp
  calc
    ((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K6P p)))
        = ↑(e.symm ⟨X - C r, ram_factor_mem r hr⟩) := rfl
    _ = ↑(e.symm ⟨(X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)), hQ⟩) := by
        rw [hmemeq]
    _ = Ideal.span ({(q : 𝓞 (K6P p)), omegaK6_int p - (a : 𝓞 (K6P p))} :
          Set (𝓞 (K6P p))) := by
        rw [hspan, hae]

end spans

section spans_specific

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable [hp3' : Fact (p ≠ 3)]

/-- 𝔭₂ = (2, ω): KD-span-форма ветви 2 (двойной корень x = 0). -/
lemma PramTwoKD_span :
    ((PramTwoKD (p := p) : OverQ p 2) : Ideal (𝓞 (K6P p))) =
      Ideal.span ({(2 : 𝓞 (K6P p)), omegaK6_int p} : Set (𝓞 (K6P p))) := by
  have h := PramifiedKD_span (p := p) (q := 2) (r := (0 : ZMod 2))
    two_sq_double_root (a := 0) (by norm_num)
  simpa [PramTwoKD] using h

/-- 𝔭₃ = (3, ω): KD-span-форма ветви 3 (двойной корень x = 0; НОВОЕ). -/
lemma PramThreeKD_span :
    ((PramThreeKD (p := p) : OverQ p 3) : Ideal (𝓞 (K6P p))) =
      Ideal.span ({(3 : 𝓞 (K6P p)), omegaK6_int p} : Set (𝓞 (K6P p))) := by
  have h := PramifiedKD_span (p := p) (q := 3) (r := (0 : ZMod 3))
    three_sq_double_root (a := 0) (by norm_num)
  simpa [PramThreeKD] using h

/-- 𝔭_p = (p, ω): KD-span-форма ветви p (двойной корень x = 0). -/
lemma PramPKD_span :
    ((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K6P p))) =
      Ideal.span ({(p : 𝓞 (K6P p)), omegaK6_int p} : Set (𝓞 (K6P p))) := by
  have h := PramifiedKD_span (p := p) (q := p) (r := (0 : ZMod p))
    p_sq_double_root (a := 0) (by norm_num)
  simpa [PramPKD] using h

end spans_specific

-- =====================================================================
-- §5. ФОРМЫ РАЗЛОЖЕНИЙ (равенство через нормы и делимость)
-- =====================================================================

section ideal_forms

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- def-цель (расщепление, q ∉ {2,3,p}): q·𝓞 = 𝔭₁·𝔭₂. -/
def split_ideal_form (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ 𝔭₁ 𝔭₂ : Ideal (𝓞 (K6P p)),
    𝔭₁.IsPrime ∧ 𝔭₂.IsPrime ∧ 𝔭₁ ≠ 𝔭₂ ∧
      (Ideal.span ({((q : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭₁ * 𝔭₂

/-- def-цель (инерция, q ∉ {2,3,p}): q·𝓞 = 𝔭. -/
def inert_ideal_form (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K6P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((q : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭

/-- def-цель (ветвь 2): 2·𝓞 = 𝔭₂². -/
def ramified_two_ideal_form : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K6P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((2 : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭 ^ 2

/-- def-цель (ветвь 3, НОВОЕ vs k2p): 3·𝓞 = 𝔭₃². -/
def ramified_three_ideal_form : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K6P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((3 : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭 ^ 2

/-- def-цель (ветвь p): p·𝓞 = 𝔭_p². -/
def ramified_p_ideal_form : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K6P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭 ^ 2

end ideal_forms

section cardinality

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- главный идеал (q) в 𝓞 K6p (intCast-форма, как в def-целях). -/
def qIdeal (q : ℕ) : Ideal (𝓞 (K6P p)) :=
  Ideal.span ({((q : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))

/-- ((q : ℤ) : 𝓞) = (q : 𝓞). -/
lemma intCastElem_eq (q : ℕ) : ((q : ℤ) : 𝓞 (K6P p)) = (q : 𝓞 (K6P p)) := by simp

/-- qIdeal q = span {(q : ℕ)-каст}. -/
lemma qIdeal_eq_natCast_span (q : ℕ) :
    qIdeal q = Ideal.span ({(q : 𝓞 (K6P p))} : Set (𝓞 (K6P p))) := by
  unfold qIdeal
  apply congrArg Ideal.span
  ext x
  constructor <;> intro hx <;> simpa [intCastElem_eq q] using hx

/-- finrank ℤ (𝓞 K6p) = 2 (NumberField.RingOfIntegers.rank + finrank_K6P). -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 (K6P p)) = 2 := by
  rw [NumberField.RingOfIntegers.rank, finrank_K6P]

/-- |𝓞/q𝓞| = q² в терминах absNorm. -/
theorem absNorm_span_intCast (q : ℕ) :
    Ideal.absNorm (qIdeal (p := p) q) = q ^ 2 := by
  rw [qIdeal_eq_natCast_span (p := p) q]
  rw [Ideal.absNorm_span_natCast]
  rw [finrank_ringOfIntegers (p := p)]

end cardinality

section ideal_eq

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- I ≤ J и absNorm I = absNorm J (I ≠ ⊥) ⟹ I = J: J ∣ I, I = J·K, absNorm K = 1. -/
private lemma eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 (K6P p))} (hIJ : I ≤ J) (hI0 : I ≠ ⊥)
    (habs : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  have hJdvd : J ∣ I := Ideal.dvd_iff_le.mpr hIJ
  rcases hJdvd with ⟨K, hK⟩
  have hJabs_ne0 : Ideal.absNorm J ≠ 0 := by
    intro hz
    apply hI0
    exact (Ideal.absNorm_eq_zero_iff.mp (by rw [habs]; exact hz))
  have hmul' : Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm J := by
    rw [← (by rw [hK, map_mul] : Ideal.absNorm I = Ideal.absNorm J * Ideal.absNorm K), habs]
  have hcancel : Ideal.absNorm K = 1 := by
    apply mul_right_cancel₀ hJabs_ne0
    calc
      Ideal.absNorm K * Ideal.absNorm J = Ideal.absNorm J * Ideal.absNorm K := by rw [mul_comm]
      _ = Ideal.absNorm J := hmul'
      _ = 1 * Ideal.absNorm J := by rw [one_mul]
  have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hcancel
  calc
    I = J * K := hK
    _ = J := by rw [hKtop]; simp

/-- главный идеал (q) ненулевой (q простое). -/
private lemma qIdeal_ne_bot_of_prime {q : ℕ} [Fact q.Prime] : qIdeal (p := p) q ≠ ⊥ := by
  intro h0
  have hz : Ideal.absNorm (qIdeal (p := p) q) = 0 := by
    rw [h0]
    exact Ideal.absNorm_bot
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 (by exact (Fact.out : Nat.Prime q).ne_zero)
  exact hq2 (by rwa [absNorm_span_intCast (p := p) q] at hz)

/-- простой идеал P над (q): элемент (q : 𝓞) ∈ P. -/
private lemma intCast_mem_of_liesOver {P : Ideal (𝓞 (K6P p))} {q : ℕ}
    (hP : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) : ((q : ℤ) : 𝓞 (K6P p)) ∈ P := by
  have hq : (q : ℤ) ∈ (Ideal.span ({(q : ℤ)} : Set ℤ) : Ideal ℤ) := Ideal.subset_span (by simp)
  letI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := hP
  simpa using
    ((Ideal.mem_of_liesOver (p := (Ideal.span ({(q : ℤ)} : Set ℤ) : Ideal ℤ)) (P := P)
      (x := (q : ℤ))).mp hq)

/-- простой идеал P над (q): (q) ≤ P. -/
private lemma qIdeal_le_of_liesOver {P : Ideal (𝓞 (K6P p))} {q : ℕ}
    (hP : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) : qIdeal q ≤ P := by
  change (Ideal.span ({((q : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p))) : Ideal (𝓞 (K6P p))) ≤ P
  rw [Ideal.span_le]
  intro x hx
  simp at hx
  subst hx
  exact intCast_mem_of_liesOver hP

/-- простой идеал над (q) ненулевой (absNorm = q^{inertia} ≠ 0). -/
private lemma over_not_bot {q : ℕ} [Fact q.Prime] (P : OverQ p q) :
    (P : Ideal (𝓞 (K6P p))) ≠ ⊥ := by
  haveI : (P : Ideal (𝓞 (K6P p))).IsPrime := P.2.1
  haveI : (P : Ideal (𝓞 (K6P p))).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := P.2.2
  intro h0
  have habs : Ideal.absNorm (P : Ideal (𝓞 (K6P p))) = 0 := by
    rw [h0]
    exact Ideal.absNorm_bot
  have hpow := Ideal.pow_inertiaDeg (p := q) (P : Ideal (𝓞 (K6P p)))
  have : q ^ (P : Ideal (𝓞 (K6P p))).inertiaDeg ℤ = 0 := by
    rwa [← hpow] at habs
  exact (pow_ne_zero _ (by exact (Fact.out : Nat.Prime q).ne_zero)) this

/-- простой идеал над (q) максимален (кольцо целых числового поля). -/
private lemma isMaximal_of_over {q : ℕ} [Fact q.Prime] (P : OverQ p q) :
    (P : Ideal (𝓞 (K6P p))).IsMaximal := by
  haveI : (P : Ideal (𝓞 (K6P p))).IsPrime := P.2.1
  exact Ideal.isMaximal_of_isPrime_of_ne_bot (P : Ideal (𝓞 (K6P p))) (over_not_bot P)

end ideal_eq

section ideal_forms_closed

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable [hp3' : Fact (p ≠ 3)]

/-- РАСЩЕПЛЕНИЕ: q ∉ {2,3,p}, x — корень f6 mod q ⟹ q·𝓞 = 𝔭₁·𝔭₂. -/
theorem split_ideal_form_closed {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p)
    {x : ZMod q} (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    split_ideal_form (p := p) (q := q) := by
  let P₁ : OverQ p q := PsplitA (p := p) (q := q) (x := x) hx
  let P₂ : OverQ p q := PsplitB (p := p) (q := q) (x := x) hx
  let 𝔭₁ : Ideal (𝓞 (K6P p)) := (P₁ : OverQ p q)
  let 𝔭₂ : Ideal (𝓞 (K6P p)) := (P₂ : OverQ p q)
  have hP1 : 𝔭₁.IsPrime := P₁.2.1
  have hP2 : 𝔭₂.IsPrime := P₂.2.1
  have hne : 𝔭₁ ≠ 𝔭₂ := by
    simpa [𝔭₁, 𝔭₂, P₁, P₂] using
      (PsplitA_ne_PsplitB (p := p) (q := q) hq2 hq3 hpq hx)
  have hmax1 : 𝔭₁.IsMaximal := isMaximal_of_over P₁
  have hmax2 : 𝔭₂.IsMaximal := isMaximal_of_over P₂
  have hle1 : qIdeal q ≤ 𝔭₁ := by
    simpa [𝔭₁, P₁] using (qIdeal_le_of_liesOver (p := p) (q := q) P₁.2.2)
  have hle2 : qIdeal q ≤ 𝔭₂ := by
    simpa [𝔭₂, P₂] using (qIdeal_le_of_liesOver (p := p) (q := q) P₂.2.2)
  have hle : qIdeal q ≤ 𝔭₁ ⊓ 𝔭₂ := le_inf hle1 hle2
  have hinf : 𝔭₁ * 𝔭₂ = 𝔭₁ ⊓ 𝔭₂ := by
    have hcop : 𝔭₁ ⊔ 𝔭₂ = ⊤ := Ideal.IsMaximal.coprime_of_ne hmax1 hmax2 hne
    calc
      𝔭₁ * 𝔭₂ = (𝔭₁ ⊔ 𝔭₂) * (𝔭₁ ⊓ 𝔭₂) := by rw [Ideal.sup_mul_inf]
      _ = 𝔭₁ ⊓ 𝔭₂ := by rw [hcop]; simp
  have hleJ : qIdeal q ≤ 𝔭₁ * 𝔭₂ := by
    rw [hinf]
    exact hle
  have hnormI : Ideal.absNorm (qIdeal q) = q ^ 2 := absNorm_span_intCast (p := p) q
  have hnormJ : Ideal.absNorm (𝔭₁ * 𝔭₂) = q ^ 2 := by
    rw [map_mul]
    rw [PsplitA_norm (p := p) (q := q) hx, PsplitB_norm (p := p) (q := q) hx]
    rw [pow_two]
  have heq : qIdeal q = 𝔭₁ * 𝔭₂ :=
    eq_of_le_of_absNorm_eq hleJ (qIdeal_ne_bot_of_prime (p := p) (q := q))
      (hnormI.trans hnormJ.symm)
  unfold split_ideal_form
  refine ⟨𝔭₁, 𝔭₂, hP1, hP2, hne, ?_⟩
  change qIdeal q = 𝔭₁ * 𝔭₂
  exact heq

/-- ИНЕРЦИЯ: q ∉ {2,3,p}, нет корней f6 mod q ⟹ q·𝓞 = 𝔭 (𝔭 = PinertKD). -/
theorem inert_ideal_form_closed {q : ℕ} [Fact q.Prime] (_hq2 : q ≠ 2) (_hq3 : q ≠ 3) (_hpq : q ≠ p)
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    inert_ideal_form (p := p) (q := q) := by
  let P : OverQ p q := PinertKD (p := p) (q := q) hnroot
  let 𝔭 : Ideal (𝓞 (K6P p)) := (P : OverQ p q)
  have hP1 : 𝔭.IsPrime := P.2.1
  have hle : qIdeal q ≤ 𝔭 := by
    simpa [𝔭, P] using (qIdeal_le_of_liesOver (p := p) (q := q) P.2.2)
  have hnormI : Ideal.absNorm (qIdeal q) = q ^ 2 := absNorm_span_intCast (p := p) q
  have hnormJ : Ideal.absNorm 𝔭 = q ^ 2 := by
    simpa [𝔭, P] using (PinertKD_norm (p := p) (q := q) hnroot)
  have heq : qIdeal q = 𝔭 :=
    eq_of_le_of_absNorm_eq hle (qIdeal_ne_bot_of_prime (p := p) (q := q))
      (hnormI.trans hnormJ.symm)
  unfold inert_ideal_form
  refine ⟨𝔭, hP1, ?_⟩
  change qIdeal q = 𝔭
  exact heq

/-- РАЗВЕТВЛЕНИЕ В 2: 2·𝓞 = 𝔭₂², 𝔭₂ = PramTwoKD (span-форма (2, ω));
ω² = −6p ∈ (2) — т.к. 2 | 6p. -/
theorem ramified_two_ideal_form_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)] :
    ramified_two_ideal_form (p := p) := by
  let P : OverQ p 2 := PramTwoKD (p := p)
  let 𝔭 : Ideal (𝓞 (K6P p)) := (P : OverQ p 2)
  have hIsPrime : 𝔭.IsPrime := P.2.1
  have hnorm𝔭 : Ideal.absNorm 𝔭 = 2 := by
    simpa [𝔭, P] using PramTwoKD_norm (p := p)
  have hnormJ : Ideal.absNorm (𝔭 ^ 2) = 2 ^ 2 := by
    rw [map_pow, hnorm𝔭]
  have h𝔭_span : 𝔭 = Ideal.span ({(2 : 𝓞 (K6P p)), omegaK6_int p} :
      Set (𝓞 (K6P p))) := by
    simpa [𝔭, P] using PramTwoKD_span (p := p)
  have hω2 : (omegaK6_int p : 𝓞 (K6P p)) ^ 2 =
      (2 : 𝓞 (K6P p)) * (-((3 * p : ℕ) : 𝓞 (K6P p))) := by
    rw [theta_sq_neg]
    push_cast
    ring
  have hmem22 : (omegaK6_int p) * (omegaK6_int p) ∈ qIdeal 2 := by
    rw [qIdeal_eq_natCast_span 2, Ideal.mem_span_singleton]
    exact ⟨-((3 * p : ℕ) : 𝓞 (K6P p)), by rw [← pow_two]; exact hω2⟩
  have hmem11 : (2 : 𝓞 (K6P p)) * (2 : 𝓞 (K6P p)) ∈ qIdeal 2 := by
    rw [qIdeal_eq_natCast_span 2, Ideal.mem_span_singleton]
    exact ⟨(2 : 𝓞 (K6P p)), by ring⟩
  have hmem12 : (2 : 𝓞 (K6P p)) * (omegaK6_int p) ∈ qIdeal 2 := by
    rw [qIdeal_eq_natCast_span 2, Ideal.mem_span_singleton]
    exact ⟨omegaK6_int p, by ring⟩
  have hmem21 : (omegaK6_int p) * (2 : 𝓞 (K6P p)) ∈ qIdeal 2 := by
    rw [qIdeal_eq_natCast_span 2, Ideal.mem_span_singleton]
    exact ⟨omegaK6_int p, by ring⟩
  have hleJ : 𝔭 ^ 2 ≤ qIdeal 2 := by
    rw [h𝔭_span, pow_two, Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hmem11
    · exact hmem12
    · exact hmem21
    · simpa [pow_two] using hmem22
  have hJ0 : 𝔭 ^ 2 ≠ ⊥ := by
    intro h0
    have hz : Ideal.absNorm (𝔭 ^ 2) = 0 := by
      rw [h0]
      exact Ideal.absNorm_bot
    have hq : 2 ^ 2 ≠ 0 := pow_ne_zero 2 (by norm_num)
    exact hq (by rwa [hnormJ] at hz)
  have heq : 𝔭 ^ 2 = qIdeal 2 :=
    eq_of_le_of_absNorm_eq hleJ hJ0 (hnormJ.trans (absNorm_span_intCast (p := p) 2).symm)
  unfold ramified_two_ideal_form
  refine ⟨𝔭, hIsPrime, ?_⟩
  change qIdeal 2 = 𝔭 ^ 2
  exact heq.symm

/-- РАЗВЕТВЛЕНИЕ В 3 (НОВОЕ vs k2p): 3·𝓞 = 𝔭₃², 𝔭₃ = PramThreeKD (span-форма (3, ω));
ω² = −6p ∈ (3) — т.к. 3 | 6p. -/
theorem ramified_three_ideal_form_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)] :
    ramified_three_ideal_form (p := p) := by
  let P : OverQ p 3 := PramThreeKD (p := p)
  let 𝔭 : Ideal (𝓞 (K6P p)) := (P : OverQ p 3)
  have hIsPrime : 𝔭.IsPrime := P.2.1
  have hnorm𝔭 : Ideal.absNorm 𝔭 = 3 := by
    simpa [𝔭, P] using PramThreeKD_norm (p := p)
  have hnormJ : Ideal.absNorm (𝔭 ^ 2) = 3 ^ 2 := by
    rw [map_pow, hnorm𝔭]
  have h𝔭_span : 𝔭 = Ideal.span ({(3 : 𝓞 (K6P p)), omegaK6_int p} :
      Set (𝓞 (K6P p))) := by
    simpa [𝔭, P] using PramThreeKD_span (p := p)
  have hω2 : (omegaK6_int p : 𝓞 (K6P p)) ^ 2 =
      (3 : 𝓞 (K6P p)) * (-((2 * p : ℕ) : 𝓞 (K6P p))) := by
    rw [theta_sq_neg]
    push_cast
    ring
  have hmem22 : (omegaK6_int p) * (omegaK6_int p) ∈ qIdeal 3 := by
    rw [qIdeal_eq_natCast_span 3, Ideal.mem_span_singleton]
    exact ⟨-((2 * p : ℕ) : 𝓞 (K6P p)), by rw [← pow_two]; exact hω2⟩
  have hmem11 : (3 : 𝓞 (K6P p)) * (3 : 𝓞 (K6P p)) ∈ qIdeal 3 := by
    rw [qIdeal_eq_natCast_span 3, Ideal.mem_span_singleton]
    exact ⟨(3 : 𝓞 (K6P p)), by ring⟩
  have hmem12 : (3 : 𝓞 (K6P p)) * (omegaK6_int p) ∈ qIdeal 3 := by
    rw [qIdeal_eq_natCast_span 3, Ideal.mem_span_singleton]
    exact ⟨omegaK6_int p, by ring⟩
  have hmem21 : (omegaK6_int p) * (3 : 𝓞 (K6P p)) ∈ qIdeal 3 := by
    rw [qIdeal_eq_natCast_span 3, Ideal.mem_span_singleton]
    exact ⟨omegaK6_int p, by ring⟩
  have hleJ : 𝔭 ^ 2 ≤ qIdeal 3 := by
    rw [h𝔭_span, pow_two, Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hmem11
    · exact hmem12
    · exact hmem21
    · simpa [pow_two] using hmem22
  have hJ0 : 𝔭 ^ 2 ≠ ⊥ := by
    intro h0
    have hz : Ideal.absNorm (𝔭 ^ 2) = 0 := by
      rw [h0]
      exact Ideal.absNorm_bot
    have hq : 3 ^ 2 ≠ 0 := pow_ne_zero 2 (by norm_num)
    exact hq (by rwa [hnormJ] at hz)
  have heq : 𝔭 ^ 2 = qIdeal 3 :=
    eq_of_le_of_absNorm_eq hleJ hJ0 (hnormJ.trans (absNorm_span_intCast (p := p) 3).symm)
  unfold ramified_three_ideal_form
  refine ⟨𝔭, hIsPrime, ?_⟩
  change qIdeal 3 = 𝔭 ^ 2
  exact heq.symm

/-- РАЗВЕТВЛЕНИЕ В p: p·𝓞 = 𝔭_p², 𝔭_p = PramPKD (span-форма (p, ω));
ω² = −6p ∈ (p) — т.к. p | 6p. -/
theorem ramified_p_ideal_form_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] [hp3' : Fact (p ≠ 3)] :
    ramified_p_ideal_form (p := p) := by
  let P : OverQ p p := PramPKD (p := p)
  let 𝔭 : Ideal (𝓞 (K6P p)) := (P : OverQ p p)
  have hIsPrime : 𝔭.IsPrime := P.2.1
  have hnorm𝔭 : Ideal.absNorm 𝔭 = p := by
    simpa [𝔭, P] using PramPKD_norm (p := p)
  have hnormJ : Ideal.absNorm (𝔭 ^ 2) = p ^ 2 := by
    rw [map_pow, hnorm𝔭]
  have h𝔭_span : 𝔭 = Ideal.span ({(p : 𝓞 (K6P p)), omegaK6_int p} :
      Set (𝓞 (K6P p))) := by
    simpa [𝔭, P] using PramPKD_span (p := p)
  have hω2 : (omegaK6_int p : 𝓞 (K6P p)) ^ 2 =
      (p : 𝓞 (K6P p)) * (-(6 : 𝓞 (K6P p))) := by
    rw [theta_sq_neg]
    push_cast
    ring
  have hmem22 : (omegaK6_int p) * (omegaK6_int p) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨-(6 : 𝓞 (K6P p)), by rw [← pow_two]; exact hω2⟩
  have hmem11 : (p : 𝓞 (K6P p)) * (p : 𝓞 (K6P p)) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨(p : 𝓞 (K6P p)), by ring⟩
  have hmem12 : (p : 𝓞 (K6P p)) * (omegaK6_int p) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨omegaK6_int p, by ring⟩
  have hmem21 : (omegaK6_int p) * (p : 𝓞 (K6P p)) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨omegaK6_int p, by ring⟩
  have hleJ : 𝔭 ^ 2 ≤ qIdeal p := by
    rw [h𝔭_span, pow_two, Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hmem11
    · exact hmem12
    · exact hmem21
    · simpa [pow_two] using hmem22
  have hJ0 : 𝔭 ^ 2 ≠ ⊥ := by
    intro h0
    have hz : Ideal.absNorm (𝔭 ^ 2) = 0 := by
      rw [h0]
      exact Ideal.absNorm_bot
    have hq : p ^ 2 ≠ 0 := pow_ne_zero 2 (by exact (Fact.out : Nat.Prime p).ne_zero)
    exact hq (by rwa [hnormJ] at hz)
  have heq : 𝔭 ^ 2 = qIdeal p :=
    eq_of_le_of_absNorm_eq hleJ hJ0 (hnormJ.trans (absNorm_span_intCast (p := p) p).symm)
  unfold ramified_p_ideal_form
  refine ⟨𝔭, hIsPrime, ?_⟩
  change qIdeal p = 𝔭 ^ 2
  exact heq.symm

end ideal_forms_closed

-- ---------------------------------------------------------------------
-- ЗАЗЕМЛЕНИЕ: цели k6p_ground закрыты (все — при p ≠ 3; p = 3 конвейер
-- исключает: 6p не бесквадратно, ℤ[√−18] ≠ 𝓞(ℚ(√−2))). Публичные обёртки
-- принимают hp3' явным аргументом; внутри — экземпляр [Fact (p ≠ 3)].
-- ---------------------------------------------------------------------

section ground_closures

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ground_goal_ringOfIntegers ЗАКРЫТА: 𝓞 K6p = ℤ[ω] (при p ≠ 3). -/
theorem ground_ringOfIntegers_closed (hp3' : p ≠ 3) :
    ground_goal_ringOfIntegers (p := p) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  exact adjoin_top_theta (p := p)

/-- ground_goal_ramified_two ЗАКРЫТА (2·𝓞 = 𝔭₂²). -/
theorem ground_ramified_two_closed (hp3' : p ≠ 3) :
    ground_goal_ramified_two (p := p) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  unfold ground_goal_ramified_two
  rcases ramified_two_ideal_form_closed (p := p) with ⟨𝔭, hprime, heq⟩
  exact ⟨𝔭, hprime, heq⟩

/-- ground_goal_ramified_three ЗАКРЫТА (3·𝓞 = 𝔭₃²; НОВОЕ vs k2p). -/
theorem ground_ramified_three_closed (hp3' : p ≠ 3) :
    ground_goal_ramified_three (p := p) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  unfold ground_goal_ramified_three
  rcases ramified_three_ideal_form_closed (p := p) with ⟨𝔭, hprime, heq⟩
  exact ⟨𝔭, hprime, heq⟩

/-- ground_goal_ramified_p ЗАКРЫТА (p·𝓞 = 𝔭_p²). -/
theorem ground_ramified_p_closed (hp3' : p ≠ 3) :
    ground_goal_ramified_p (p := p) := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  unfold ground_goal_ramified_p
  rcases ramified_p_ideal_form_closed (p := p) with ⟨𝔭, hprime, heq⟩
  exact ⟨𝔭, hprime, heq⟩

/-- ground_goal_split ЗАКРЫТА: χ_{−24p}(q) = 1 ⟹ q·𝓞 = 𝔮₁𝔮₂ (q ∉ {2,3,p}, p ≠ 3). -/
theorem ground_split_closed (hp3' : p ≠ 3) (q : ℕ) [Fact q.Prime] :
    ground_goal_split (p := p) q := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  intro hq2 hq3 hpq hχ
  have hroot : ∃ r : ZMod q, (f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0 :=
    (K6pQR.split_iff_qr (p := p) q hq2 hq3 hpq).mpr hχ
  rcases hroot with ⟨r, hr⟩
  have hx : r ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0 := (K6pQR.f6Z_eval₂_eq q r).mp hr
  rcases split_ideal_form_closed (p := p) hq2 hq3 hpq hx with ⟨𝔭₁, 𝔭₂, hp1, hp2, _, heq⟩
  exact ⟨𝔭₁, 𝔭₂, hp1, hp2, heq⟩

end ground_closures


-- =====================================================================
-- §6. QR-СВОДКА (χ_{−24p} = χ₄χ₈(q/3)(q/p)), ДИХОТОМИЯ НОРМ, ЦЕЛИ k6p_basis_close
-- =====================================================================

section qr_summary

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]

/-- корень f6 mod q ⟺ χ_{−24p}(q) = χ₄(q)·χ₈(q)·(q/3)·(q/p) = 1 (q ∉ {2,3,p}) — в обозначениях f6mod. -/
theorem root_iff_chi6p (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    (∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) ↔ chi6p p (q : ℤ) = 1 :=
  K6pQR.root_iff_qr (p := p) q hq2 hq3 hpq

/-- χ_{−24p}(q) = −1 ⟺ корней f6 mod q нет (q ∉ {2,3,p}). -/
theorem no_root_iff_chi6p_neg (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) :
    chi6p p (q : ℤ) = -1 ↔
      ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0 := by
  have hstd : (¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) ↔
      (¬ ∃ r : ZMod q, (f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) :=
    not_congr (exists_congr (fun r => (K6pQR.f6Z_eval₂_eq q r).symm))
  rw [hstd]
  exact K6pQR.inert_iff_qr (p := p) q hq2 hq3 hpq

section qr_summary_dep

variable [hp3' : Fact (p ≠ 3)]

/-- расщепление: корень f6 mod q даёт ДВА РАЗЛИЧНЫХ простых идеала над (q). -/
theorem split_two_over_of_root (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    ∃ P₁ P₂ : OverQ p q, P₁ ≠ P₂ := by
  refine ⟨PsplitA (q := q) hx, PsplitB (q := q) hx, ?_⟩
  intro hsub
  apply PsplitA_ne_PsplitB (p := p) (q := q) hq2 hq3 hpq hx
  exact congrArg (fun t : OverQ p q => (t : Ideal (𝓞 (K6P p)))) hsub

/-- инерция: нет корней f6 mod q ⟹ РОВНО один простой идеал над (q). -/
theorem inert_single_over_of_no_root (_hq2 : q ≠ 2) (_hq3 : q ≠ 3) (_hpq : q ≠ p)
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0) :
    ∀ P : OverQ p q, P = PinertKD (q := q) hnroot :=
  fun P => primesOver_inert_eq hnroot P

/-- ДИХОТОМИЯ НОРМ: любой простой над (q) (q ∉ {2,3,p}) имеет норму q или q²
(расщепление с инерцией 1 / инерция с инерцией 2). -/
theorem primesOver_norm_dichotomy (_hq2 : q ≠ 2) (_hq3 : q ≠ 3) (_hpq : q ≠ p) (P : OverQ p q) :
    Ideal.absNorm ((P : OverQ p q) : Ideal (𝓞 (K6P p))) = q ∨
      Ideal.absNorm ((P : OverQ p q) : Ideal (𝓞 (K6P p))) = q ^ 2 := by
  by_cases hroot : ∃ x : ZMod q, x ^ 2 + (((6 * p : ℕ)) : ZMod q) = 0
  · rcases hroot with ⟨x, hx⟩
    rcases primesOver_split_eq hx P with h | h
    · left
      rw [h]
      exact PsplitA_norm hx
    · left
      rw [h]
      exact PsplitB_norm hx
  · right
    rw [primesOver_inert_eq hroot P]
    exact PinertKD_norm hroot

end qr_summary_dep

end qr_summary

section next_file_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k6p_basis_close №1: (1, ω) — ℤ-базис 𝓞 K6p (закрывает `ground_goal_obasis`). -/
def basis_close_goal_obasis : Prop := ground_goal_obasis (p := p)

/-- ЦЕЛЬ k6p_basis_close №2: discr K6p = −24p (через `K6pGround.discr_field_of_obasis`
после ℤ-базиса построен условно: `discr_field_of_obasis` в k6p_ground §3). -/
def basis_close_goal_discr : Prop := ground_goal_discr (p := p)

/-- ПАКЕТ ЦЕЛЕЙ k6p_basis_close: basis_close_goal_obasis ∧ basis_close_goal_discr.
(`ground_goal_ringOfIntegers` УЖЕ закрыт здесь: `ground_ringOfIntegers_closed`;
формы идеалов закрыты в §5: ramified 2/3/p и split; остались ℤ-базис и дискриминант.) -/
def next_file_goals : Prop :=
  basis_close_goal_obasis (p := p) ∧ basis_close_goal_discr (p := p)

end next_file_goals

-- =====================================================================
-- §7. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11): 13-расщепление, 5/11-инерция,
--     2-, 3- и 7-разветвление (𝔭₂ = (2, ω), 𝔭₃ = (3, ω), 𝔭₇ = (7, ω))
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (7 ≠ 3) := ⟨by norm_num⟩
local instance : Fact (11 ≠ 3) := ⟨by norm_num⟩

/-- Витрина p = 7: f6 mod 3 = X² (42 ≡ 0 mod 3) — «слой тройки». -/
example : f6mod 7 3 = X ^ 2 := by
  have h : (((6 * 7 : ℕ)) : ZMod 3) = 0 := six_p_eq_zero_mod_three (p := 7)
  unfold f6mod
  rw [h, Polynomial.C_0, add_zero]

/-- Витрина p = 7: f6 mod 2 = X² (42 ≡ 0 mod 2). -/
example : f6mod 7 2 = X ^ 2 := by
  have h : (((6 * 7 : ℕ)) : ZMod 2) = 0 := six_p_eq_zero_mod_two (p := 7)
  unfold f6mod
  rw [h, Polynomial.C_0, add_zero]

/-- Витрина p = 7, q = 13: χ_{−168}(13) = χ₄χ₈(13/3)(13/7) = (+1)(−1)(+1)(−1) = 1. -/
example : chi6p 7 (13 : ℤ) = 1 := by norm_num [chi6p]

/-- Корни X²+42 ≡ X²+3 mod 13 — это x = 6 (6² = 36 ≡ 10 ≡ −3). -/
example : ∃ x : ZMod 13, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 13) = 0 := ⟨6, by decide⟩

/-- 13-расщепление (x = 6): 𝔭₁𝔭₂-форма 13·𝓞 = 𝔭₁𝔭₂. -/
example : split_ideal_form (p := 7) (q := 13) :=
  split_ideal_form_closed (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num)
    (x := 6) (by decide)

/-- Витрина p = 7, q = 5: χ_{−168}(5) = (+1)(−1)(−1)(−1) = −1 — инерция. -/
example : chi6p 7 (5 : ℤ) = -1 := by norm_num [chi6p]

/-- 5-инерция: 5·𝓞 = 𝔭 (инертный простой, норма 25). -/
example : inert_ideal_form (p := 7) (q := 5) :=
  inert_ideal_form_closed (p := 7) (q := 5) (by norm_num) (by norm_num) (by norm_num)
    (by decide)

/-- Витрина p = 7, q = 11: χ_{−168}(11) = (−1)(−1)(−1)(+1) = −1 — инерция. -/
example : chi6p 7 (11 : ℤ) = -1 := by norm_num [chi6p]

/-- 11-инерция: 11·𝓞 = 𝔭 (X²+42 ≡ X²+9 mod 11 — 2 не квадрат mod 11). -/
example : inert_ideal_form (p := 7) (q := 11) :=
  inert_ideal_form_closed (p := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num)
    (by decide)

/-- Витрина 2-разветвления: f6 ≡ X² (mod 2), единственный двойной корень x = 0. -/
example : ∀ x : ZMod 2, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 2) = 0 ↔ x = 0 :=
  K6pQR.f6_root_mod_two (p := 7)

/-- Витрина 2-разветвления: 𝔭₂ = (2, ω). -/
example : ((PramTwoKD (p := 7) : OverQ 7 2) : Ideal (𝓞 (K6P 7))) =
    Ideal.span ({(2 : 𝓞 (K6P 7)), omegaK6_int 7} : Set (𝓞 (K6P 7))) :=
  PramTwoKD_span (p := 7)

/-- Витрина 2-разветвления: 2·𝓞 = 𝔭₂². -/
example : ramified_two_ideal_form (p := 7) := ramified_two_ideal_form_closed (p := 7)

/-- Витрина «слой тройки»: f6 ≡ X² (mod 3), единственный двойной корень x = 0. -/
example : ∀ x : ZMod 3, x ^ 2 + (((6 * 7 : ℕ)) : ZMod 3) = 0 ↔ x = 0 :=
  K6pQR.f6_root_mod_three (p := 7)

/-- Витрина «слой тройки»: 𝔭₃ = (3, ω). -/
example : ((PramThreeKD (p := 7) : OverQ 7 3) : Ideal (𝓞 (K6P 7))) =
    Ideal.span ({(3 : 𝓞 (K6P 7)), omegaK6_int 7} : Set (𝓞 (K6P 7))) :=
  PramThreeKD_span (p := 7)

/-- Витрина «слой тройки»: 3·𝓞 = 𝔭₃² (НОВОЕ vs k2p). -/
example : ramified_three_ideal_form (p := 7) := ramified_three_ideal_form_closed (p := 7)

/-- Витрина p-разветвления (p = 7): 𝔭₇ = (7, ω). -/
example : ((PramPKD (p := 7) : OverQ 7 7) : Ideal (𝓞 (K6P 7))) =
    Ideal.span ({(7 : 𝓞 (K6P 7)), omegaK6_int 7} : Set (𝓞 (K6P 7))) :=
  PramPKD_span (p := 7)

/-- Витрина p-разветвления: 7·𝓞 = 𝔭₇². -/
example : ramified_p_ideal_form (p := 7) := ramified_p_ideal_form_closed (p := 7)

/-- Витрина p-разветвления (численно): f6 mod 7 = X² (42 ≡ 0 mod 7). -/
example : f6mod 7 7 = X ^ 2 := by
  have h : (((6 * 7 : ℕ)) : ZMod 7) = 0 := six_p_eq_zero_mod_p (p := 7)
  unfold f6mod
  rw [h, Polynomial.C_0, add_zero]

/-- Витрина заземления: ground_goal_ringOfIntegers(7) закрыта (p ≠ 3). -/
example : ground_goal_ringOfIntegers (p := 7) :=
  ground_ringOfIntegers_closed (p := 7) (by norm_num)

/-- Витрина заземления: ground_goal_ramified_two(7) закрыта. -/
example : ground_goal_ramified_two (p := 7) :=
  ground_ramified_two_closed (p := 7) (by norm_num)

/-- Витрина заземления: ground_goal_ramified_three(7) закрыта. -/
example : ground_goal_ramified_three (p := 7) :=
  ground_ramified_three_closed (p := 7) (by norm_num)

/-- Витрина заземления: ground_goal_ramified_p(7) закрыта. -/
example : ground_goal_ramified_p (p := 7) :=
  ground_ramified_p_closed (p := 7) (by norm_num)

/-- Витрина заземления: ground_goal_split(7, 13) закрыта (χ = 1). -/
example : ground_goal_split (p := 7) 13 := ground_split_closed (p := 7) (by norm_num) 13

/-- Витрина классификации: нормы простых над (13) при p = 7 — q или q². -/
example (P : OverQ 7 13) :
    Ideal.absNorm ((P : OverQ 7 13) : Ideal (𝓞 (K6P 7))) = 13 ∨
      Ideal.absNorm ((P : OverQ 7 13) : Ideal (𝓞 (K6P 7))) = 13 ^ 2 :=
  primesOver_norm_dichotomy (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num) P

/-- Витрина p = 11, q = 5: χ_{−264}(5) = (+1)(−1)(−1)(+1) = 1 — расщепление. -/
example : chi6p 11 (5 : ℤ) = 1 := by norm_num [chi6p]

/-- Витрина p = 11, q = 5: корни X²+66 ≡ X²+1 mod 5 — x = 2 (4 + 1 = 5 ≡ 0). -/
example : ∃ x : ZMod 5, x ^ 2 + (((6 * 11 : ℕ)) : ZMod 5) = 0 :=
  (K6pQR.root_iff_qr (p := 11) (q := 5) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [chi6p])

/-- Витрина p = 11, q = 7: χ_{−264}(7) = (−1)(+1)(+1)(−1) = 1 — расщепление. -/
example : chi6p 11 (7 : ℤ) = 1 := by norm_num [chi6p]

/-- Витрина p = 11, q = 7: корни X²+66 ≡ X²+3 mod 7 — x = 2 (4 + 3 = 7 ≡ 0). -/
example : ∃ x : ZMod 7, x ^ 2 + (((6 * 11 : ℕ)) : ZMod 7) = 0 :=
  (K6pQR.root_iff_qr (p := 11) (q := 7) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [chi6p])

/-- Витрина целей следующего файла: next_file_goals(7) разворачивается в конъюнкцию. -/
example : next_file_goals (p := 7) ↔
    (basis_close_goal_obasis (p := 7) ∧ basis_close_goal_discr (p := 7)) :=
  Iff.rfl

end Showcases

end K6pKD
