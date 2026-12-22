import k5p_qr
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# k5p_kd.lean — KD-КЛАССИФИКАЦИЯ для K5p = ℚ(√−5p) (третий файл K5p-конвейера)
(namespace `K5pKD`; импорты: k5p_qr → k5p_ground → quad_generic; mathlib @5aedf732)

По образцу `param_kd.lean` (K_p) и `param_basis_close.lean` — но для СОСТАВНОГО
дискриминанта −5p (бесквадратный композит двух простых 5 и p): ДВА разветвлённых
простых (5 и p), split/inert по χ_{−5p} = (q/5)·(q/p) (мост `K5pQR.split_iff_qr`).

Дано (k5p_ground): K5p = ℚ(ω), ω² = ω − c5, c5 = (5p+1)/4, f5 = X²−X+c5,
ω цел, 𝓞 = ℤ[ω] (спуск координат `integral_basis_coord` заземлён), minpoly ℚ ω = f5.
Здесь (0 sorry/axiom/admit/unsafe):

  §1. ЗАЗЕМЛЕНИЕ KD-БАЗЫ: (1, ω) ℤ-порождает 𝓞 K5p ⟹ `adjoin_top_theta` (закрывает
      `K5pGround.ground_goal_ringOfIntegers`), exponent(ω) = 1 (условие KD-биекции
      для любого простого q), minpoly ℤ ω = f5Z, minpoly mod q = f5mod.
  §2. ДВОЙНЫЕ КОРНИ: f5 mod 5 = (X−3)², f5 mod p = (X−r)², r = 2⁻¹ = (p+1)/2;
      общие полиномиальные кирпичи над произвольным кольцом.
  §3. KD-КЛАССИФИКАЦИЯ (q — ЛЮБОЕ простое; K = K5P p, θ = omegaK5_int p,
      minpoly ℤ θ = f5Z, exponent = 1):
      * расщепление (q ∉ {5,p}, корень x): РОВНО два простых идеала над (q):
        P⁺ (фактор X−x) и P⁻ (фактор X−(1−x)); инерция 1, норма q, P⁺ ≠ P⁻;
      * инерция (q ∉ {5,p}, корней нет): РОВНО один простой идеал над (q):
        инерция 2, норма q²;
      * разветвление q = 5: f5mod 5 = (X−3)² ⟹ РОВНО один простой над (5),
        𝔭₅ = PramFiveKD, инерция 1, норма 5;
      * разветвление q = p: f5mod p = (X−r)² ⟹ РОВНО один простой над (p),
        𝔭_p = PramPKD, инерция 1, норма p.
  §4. KD-SPAN-ФОРМЫ разветвлённых идеалов: 𝔭₅ = (5, ω−3), 𝔭_p = (p, ω−r)
      (KD-формула `primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span`).
  §5. ФОРМЫ РАЗЛОЖЕНИЙ (по образцу param_basis_close, равенство через нормы +
      делимость; finrank ℤ (𝓞 K5p) = 2 — из `NumberField.RingOfIntegers.rank`
      и `K5pGround.finrank_K5P`, БЕЗ ℤ-базиса):
      * split (q ∉ {5,p}, корень x):  q·𝓞 = 𝔭₁·𝔭₂ (`split_ideal_form_closed`);
      * inert (q ∉ {5,p}, корней нет): q·𝓞 = 𝔭   (`inert_ideal_form_closed`);
      * ramified 5: 5·𝓞 = 𝔭₅² (`ramified_five_ideal_form_closed`);
      * ramified p: p·𝓞 = 𝔭_p² (`ramified_p_ideal_form_closed`);
      ЗАКРЫВАЮТСЯ цели заземления `ground_goal_ramified_five`, `ground_goal_ramified_p`,
      `ground_goal_split`.
  §6. ЦЕЛИ СЛЕДУЮЩЕГО ФАЙЛА (k5p_basis_close): ℤ-базис (1, ω) 𝓞 K5p
      (`ground_goal_obasis`), замыкание `ground_goal_ringOfIntegers` и
      `ground_goal_discr` (discr K5p = −5p) — def-цели `next_file_goals`.

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k5p_kd.lean
-/

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial K5pGround

namespace K5pKD

-- =====================================================================
-- §0. ОБОЗНАЧЕНИЯ: f5mod, двойные корни, общие полиномиальные кирпичи
-- =====================================================================

section defs

variable {p : ℕ}

/-- f5 mod q = X²−X+c5 как многочлен над ZMod q. -/
def f5mod (p q : ℕ) : (ZMod q)[X] :=
  X ^ 2 - X + C (c5 p : ZMod q)

/-- Двойной корень f5 mod 5: x = 3 = 2⁻¹ (mod 5). -/
def rootFive : ℤ := 3

/-- Двойной корень f5 mod p: r = 2⁻¹ = (p+1)/2. -/
def rootP (p : ℕ) : ℕ := (p + 1) / 2

end defs

section helpers

/-- x² = x − c из x²−x+c = 0 (любое кольцо). -/
lemma sq_eq_sub_c {R : Type*} [Ring R] {x c : R} (hx : x ^ 2 - x + c = 0) :
    x ^ 2 = x - c := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + c = (x ^ 2 - x + c) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- (X−C x)·(X−C y) = X²−X+C c при x+y = 1 и x·y = c (любое коммутативное кольцо). -/
lemma X_sub_C_mul_X_sub_C {R : Type*} [CommRing R] {x y c : R}
    (hsum : x + y = 1) (hprod : x * y = c) :
    (X - C x) * (X - C y) = (X : R[X]) ^ 2 - X + C c := by
  calc
    (X - C x) * (X - C y)
        = X * X - X * C y - C x * X + C x * C y := by ring
    _ = (X : R[X]) ^ 2 - C y * X - C x * X + C (x * y) := by
          rw [← pow_two, mul_comm (X : R[X]) (C y), ← Polynomial.C_mul]
    _ = (X : R[X]) ^ 2 - (C y + C x) * X + C (x * y) := by ring
    _ = (X : R[X]) ^ 2 - C (y + x) * X + C (x * y) := by rw [← Polynomial.C_add]
    _ = (X : R[X]) ^ 2 - X + C c := by
          rw [show y + x = 1 by rw [add_comm]; exact hsum, hprod, Polynomial.C_1]
          ring

/-- (X−C x)² = X²−X+C c при x+x = 1 и x·x = c (двойной корень). -/
lemma X_sub_C_sq {R : Type*} [CommRing R] {x c : R}
    (hsum : x + x = 1) (hprod : x * x = c) :
    (X - C x) ^ 2 = (X : R[X]) ^ 2 - X + C c := by
  rw [pow_two]
  exact X_sub_C_mul_X_sub_C hsum hprod

end helpers

-- =====================================================================
-- §1. ЗАЗЕМЛЕНИЕ KD-БАЗЫ: 𝓞 K5p = ℤ[ω], exponent = 1, minpoly ℤ ω = f5Z
-- =====================================================================

section ground_base

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ((k : 𝓞 K5p) : K5p) = (k : K5p). -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 (K5P p)) : K5P p) = (k : K5P p) := rfl

/-- alg_rat(k) = (k : K5p): ℚ-вложение целого k. -/
lemma alg_rat_int (k : ℤ) : algebraMap ℚ (K5P p) (k : ℚ) = (k : K5P p) := by
  norm_num

/-- int_elem p k = (k : 𝓞 K5p). -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem p k = (k : 𝓞 (K5P p)) := by
  apply Subtype.ext
  change algebraMap ℚ (K5P p) (k : ℚ) = ((k : 𝓞 (K5P p)) : K5P p)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

/-- представление целого элемента: x0 = (a : 𝓞) + (b : 𝓞)·omegaK5_int. -/
lemma integral_basis_internal (x0 : 𝓞 (K5P p)) : ∃ a b : ℤ,
    x0 = int_elem p a + int_elem p b * omegaK5_int p := by
  rcases integral_basis_coord (p := p) x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K5P p) = (int_elem p a : K5P p) + (int_elem p b : K5P p) * omegaK5 p
  rw [hx]
  simp

/-- ℤ[omegaK5_int p] = ⊤ (𝓞 K5p = ℤ[ω]); закрывает ground_goal_ringOfIntegers. -/
lemma adjoin_top_theta : Algebra.adjoin ℤ ({omegaK5_int p} : Set (𝓞 (K5P p))) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 (K5P p)) := Algebra.adjoin ℤ ({omegaK5_int p} : Set (𝓞 (K5P p)))
  have hSt : omegaK5_int p ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omegaK5_int p)
  have hScalar (k : ℤ) : (k : 𝓞 (K5P p)) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- ground_goal_ringOfIntegers закрыт: 𝓞 K5p = ℤ[ω]. -/
theorem ground_ringOfIntegers_closed : ground_goal_ringOfIntegers (p := p) :=
  adjoin_top_theta

/-- exponent(ω) = 1. -/
lemma exponent_omegaK5_one : RingOfIntegers.exponent (omegaK5_int p) = 1 :=
  (RingOfIntegers.exponent_eq_one_iff (θ := omegaK5_int p)).mpr adjoin_top_theta

/-- q ∤ exponent(ω) для любого простого q (применимость KD-биекции). -/
lemma exponent_theta_not_dvd {q : ℕ} [Fact q.Prime] :
    ¬ q ∣ RingOfIntegers.exponent (omegaK5_int p) := by
  rw [exponent_omegaK5_one]
  intro h
  have hq1 : q = 1 := Nat.dvd_one.mp h
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  omega

/-- 𝓞 K5p бесконечно (свободный ℤ-модуль ненулевого ранга). -/
instance instInfinite_ringOfIntegers : Infinite (𝓞 (K5P p)) :=
  Module.Free.infinite ℤ (𝓞 (K5P p))

/-- map f5Z в ℚ = fQ (c5 p). -/
lemma f5Z_map_rat : (f5Z p).map (algebraMap ℤ ℚ) = QuadGeneric.fQ (c5 p : ℚ) := by
  unfold f5Z QuadGeneric.fQ
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X]

/-- map f5Z в (ZMod q)[X] = f5mod p q. -/
lemma f5Z_map_zmod (q : ℕ) : (f5Z p).map (Int.castRingHom (ZMod q)) = f5mod p q := by
  unfold f5Z f5mod
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X]

/-- aeval θ (f5Z p) = 0 в кольце целых. -/
lemma aeval_theta_f5Z : Polynomial.aeval (omegaK5_int p) (f5Z p) = 0 := by
  have hsub : (omegaK5_int p : 𝓞 (K5P p)) ^ 2 - omegaK5_int p + (c5 p : 𝓞 (K5P p)) = 0 := by
    apply Subtype.ext
    change (omegaK5 p) ^ 2 - omegaK5 p + (c5 p : K5P p) = 0
    exact omegaK5_sq_sub_nat
  simpa [f5Z, Polynomial.aeval_def] using hsub

/-- ω² − ω + c5 = 0 в 𝓞 (Subtype-форма; база для KD-форм разложений). -/
lemma theta_sq_sub_c :
    (omegaK5_int p : 𝓞 (K5P p)) ^ 2 - omegaK5_int p + (c5 p : 𝓞 (K5P p)) = 0 := by
  apply Subtype.ext
  change (omegaK5 p) ^ 2 - omegaK5 p + (c5 p : K5P p) = 0
  exact omegaK5_sq_sub_nat

/-- θ = omegaK5_int цел над ℤ. -/
lemma theta_isIntegral : IsIntegral ℤ (omegaK5_int p) :=
  ⟨f5Z p, f5Z_monic p, aeval_theta_f5Z⟩

/-- minpoly ℤ ω = f5Z p (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ). -/
lemma minpolyZ_eq_f5Z : minpoly ℤ (omegaK5_int p) = f5Z p := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 (K5P p))
    ℚ (K5P p) (s := omegaK5_int p) theta_isIntegral
  have hmap : (minpoly ℤ (omegaK5_int p)).map (algebraMap ℤ ℚ) = QuadGeneric.fQ (c5 p : ℚ) := by
    simpa [minpoly_omegaK5 (p := p)] using hfl.symm
  have hpZmap : (f5Z p).map (algebraMap ℤ ℚ) = QuadGeneric.fQ (c5 p : ℚ) := f5Z_map_rat
  have hmapeq : (minpoly ℤ (omegaK5_int p)).map (algebraMap ℤ ℚ) =
      (f5Z p).map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omegaK5_int p)).map (algebraMap ℤ ℚ) = QuadGeneric.fQ (c5 p : ℚ) := hmap
      _ = (f5Z p).map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- map minpoly ℤ ω = f5mod p q. -/
lemma minpoly_map_eq_f5mod (q : ℕ) :
    map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)) = f5mod p q := by
  rw [minpolyZ_eq_f5Z]
  exact f5Z_map_zmod q

end ground_base

-- =====================================================================
-- §2. АРИФМЕТИКА c5 И ДВОЙНЫЕ КОРНИ (5 и p)
-- =====================================================================

section double_roots

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- c5 = 5·(p/4) + 4 (из p = 4·(p/4) + 3). -/
lemma c5_eq_five_mul_div_four_add_four {p : ℕ} (hp3 : p % 4 = 3) :
    c5 p = 5 * (p / 4) + 4 := by
  have hp : p = 4 * (p / 4) + 3 := by omega
  have h4 : 4 * c5 p = 5 * p + 1 := c5_mul4_eq hp3
  have h : 4 * c5 p = 4 * (5 * (p / 4) + 4) := by omega
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) h

/-- r² = c5 + p·(p/4) при r = (p+1)/2 (в ℤ). -/
lemma rootP_sq_int {p : ℕ} (hp3 : p % 4 = 3) :
    ((rootP p : ℤ)) ^ 2 = (c5 p : ℤ) + (p : ℤ) * (p / 4 : ℤ) := by
  have hp : (p : ℤ) = 4 * (p / 4 : ℤ) + 3 := by
    have h : p = 4 * (p / 4) + 3 := by omega
    exact_mod_cast h
  have hc : (c5 p : ℤ) = 5 * (p / 4 : ℤ) + 4 := by
    have h : c5 p = 5 * (p / 4) + 4 := c5_eq_five_mul_div_four_add_four hp3
    exact_mod_cast h
  have hr : 2 * ((rootP p : ℤ)) = (p : ℤ) + 1 := by
    have h : 2 * rootP p = p + 1 := by
      unfold rootP
      apply Nat.mul_div_cancel'
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact_mod_cast h
  have hr2 : 4 * ((rootP p : ℤ)) ^ 2 = ((p : ℤ) + 1) ^ 2 := by
    nlinarith [hr]
  nlinarith [hr2, hp, hc]

/-- (2 : ZMod 5)·3 = 1. -/
lemma two_mul_three_zmod_five : (2 : ZMod 5) * 3 = 1 := by decide

/-- (3 : ZMod 5)·3 = 4 = c5 mod 5. -/
lemma three_sq_zmod_five : (3 : ZMod 5) * 3 = (c5 p : ZMod 5) := by
  have hc5 : (c5 p : ZMod 5) = 4 := by
    have hm : c5 p % 5 = 4 % 5 := by rw [K5pQR.c5_mod_five]
    have h := (ZMod.natCast_eq_natCast_iff (c5 p) 4 5).mpr hm
    simpa using h
  rw [hc5]
  decide

/-- (2 : ZMod p)·r = 1 при r = (p+1)/2. -/
lemma two_mul_rootP_zmod (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (2 : ZMod p) * (rootP p : ZMod p) = 1 := by
  have h : 2 * rootP p = p + 1 := by
    unfold rootP
    apply Nat.mul_div_cancel'
    have hp3 : p % 4 = 3 := Fact.out
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hcast : ((2 * rootP p : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [h]
  rw [Nat.cast_mul] at hcast
  have hp1 : ((p + 1 : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_add, ZMod.natCast_self]
    norm_num
  rw [hp1] at hcast
  simpa using hcast

/-- r — корень f5 mod p (в форме x²−x+c5 = 0). -/
lemma rootP_isRoot_zmod : (rootP p : ZMod p) ^ 2 - (rootP p : ZMod p) +
    (c5 p : ZMod p) = 0 :=
  (K5pQR.ramified_p_root (p := p) (rootP p)).mpr rfl

/-- r·r = c5 mod p при r = (p+1)/2. -/
lemma rootP_mul_self_zmod : (rootP p : ZMod p) * rootP p = (c5 p : ZMod p) := by
  have hroot := rootP_isRoot_zmod (p := p)
  have h2r := two_mul_rootP_zmod p
  have h1r : (1 : ZMod p) - rootP p = rootP p := by
    calc
      (1 : ZMod p) - rootP p = 2 * rootP p - rootP p := by rw [h2r]
      _ = rootP p := by ring
  have hc : (c5 p : ZMod p) = rootP p - rootP p ^ 2 := by
    calc
      (c5 p : ZMod p) = rootP p - rootP p ^ 2 +
          (rootP p ^ 2 - rootP p + (c5 p : ZMod p)) := by ring
      _ = rootP p - rootP p ^ 2 := by rw [hroot, add_zero]
  rw [hc]
  calc
    (rootP p : ZMod p) * rootP p = (rootP p : ZMod p) * (1 - rootP p) := by rw [h1r]
    _ = (rootP p : ZMod p) - (rootP p : ZMod p) ^ 2 := by ring

/-- f5 mod 5 = (X−3)² (двойной корень, ветвь 5). -/
lemma five_sq_double_root : (X - C (3 : ZMod 5)) ^ 2 = f5mod p 5 := by
  have hsum : (3 : ZMod 5) + 3 = 1 := by decide
  have hprod : (3 : ZMod 5) * 3 = (c5 p : ZMod 5) := three_sq_zmod_five (p := p)
  have h := X_sub_C_sq hsum hprod
  simpa [f5mod] using h

/-- f5 mod p = (X−r)², r = (p+1)/2 (двойной корень, ветвь p). -/
lemma p_sq_double_root :
    (X - C ((rootP p : ℕ) : ZMod p)) ^ 2 = f5mod p p := by
  have hsum : (rootP p : ZMod p) + rootP p = 1 := by
    calc
      (rootP p : ZMod p) + rootP p = 2 * rootP p := by ring
      _ = 1 := two_mul_rootP_zmod p
  have hprod : (rootP p : ZMod p) * rootP p = (c5 p : ZMod p) := rootP_mul_self_zmod
  have h := X_sub_C_sq hsum hprod
  simpa [f5mod] using h

end double_roots

-- =====================================================================
-- §3. KD-КЛАССИФИКАЦИЯ для ЛЮБОГО простого q (K = K5P p, θ = omegaK5_int p)
-- =====================================================================

section kd

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]

/-- линейная часть (−X + C c) степени 1. -/
lemma lin_natDegree : (-X + C (c5 p : ZMod q) : (ZMod q)[X]).natDegree = 1 := by
  have hlin : (-X + C (c5 p : ZMod q) : (ZMod q)[X]) = -(X - C (c5 p : ZMod q)) := by ring
  rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

/-- deg f5mod p q = 2. -/
lemma f5mod_natDegree : (f5mod p q).natDegree = 2 := by
  unfold f5mod
  have hdegX2 : (X ^ 2 : (ZMod q)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod q)))
  rw [show (X ^ 2 - X + C (c5 p : ZMod q) : (ZMod q)[X]) =
      (X ^ 2 : (ZMod q)[X]) + (-X + C (c5 p : ZMod q)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (q := (-X + C (c5 p : ZMod q) : (ZMod q)[X]))]
  · exact hdegX2
  · rw [lin_natDegree, hdegX2]
    norm_num

/-- f5mod p q моничен. -/
lemma f5mod_monic : (f5mod p q).Monic := by
  unfold Monic leadingCoeff
  rw [f5mod_natDegree]
  have hrewrite : f5mod p q = (X ^ 2 : (ZMod q)[X]) + (-X + C (c5 p : ZMod q)) := by
    unfold f5mod
    ring
  rw [hrewrite, Polynomial.coeff_add]
  have hX2 : ((X ^ 2 : (ZMod q)[X])).coeff 2 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hX2]
  have hlin0 : (-X + C (c5 p : ZMod q) : (ZMod q)[X]).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lin_natDegree]; norm_num)
  rw [hlin0]
  simp

/-- f5mod p q ≠ 0. -/
lemma f5mod_ne_zero : f5mod p q ≠ 0 := by
  intro h
  have hd : (f5mod p q).natDegree = 0 := by simp [h]
  rw [f5mod_natDegree] at hd
  norm_num at hd

/-- второй корень: x корень ⟹ 1−x корень. -/
lemma second_root {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    (1 - x) ^ 2 - (1 - x) + (c5 p : ZMod q) = 0 := by
  calc
    (1 - x) ^ 2 - (1 - x) + (c5 p : ZMod q) = x ^ 2 - x + (c5 p : ZMod q) := by ring
    _ = 0 := hx

/-- f5mod p q = (X−x)(X−(1−x)) при корне x. -/
lemma f5mod_splits {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    f5mod p q = (X - C x) * (X - C (1 - x)) := by
  have hsum : x + (1 - x) = (1 : ZMod q) := by ring
  have hprod : x * (1 - x) = (c5 p : ZMod q) := by
    calc
      x * (1 - x) = x - x ^ 2 := by ring
      _ = x - (x - (c5 p : ZMod q)) := by rw [sq_eq_sub_c hx]
      _ = (c5 p : ZMod q) := by ring
  have hmain := X_sub_C_mul_X_sub_C hsum hprod
  unfold f5mod
  exact hmain.symm

/-- x ≠ 1−x при q ∉ {5,p} (иначе −5p ≡ 0 mod q). -/
lemma root_ne_conj (hq5 : q ≠ 5) (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) (hxeq : x = 1 - x) : False := by
  have hd : (2 * x - 1) ^ 2 = -(((5 * p : ℕ)) : ZMod q) := by
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - (c5 p : ZMod q)) - 4 * x + 1 := by rw [sq_eq_sub_c hx]
      _ = (1 : ZMod q) - 4 * (c5 p : ZMod q) := by ring
      _ = -((5 : ZMod q) * (p : ZMod q)) := K5pQR.c5_one_sub_neg_5p q
      _ = -(((5 * p : ℕ)) : ZMod q) := by rw [Nat.cast_mul]; simp
  have hxx : x + x = 1 := by
    calc
      x + x = (1 - x) + x := by exact congrArg (fun t : ZMod q => t + x) hxeq
      _ = 1 := by ring
  have h2x : 2 * x = 1 := by
    calc
      2 * x = x + x := by ring
      _ = 1 := hxx
  have hd0 : 2 * x - 1 = 0 := by
    calc
      2 * x - 1 = 1 - 1 := by rw [h2x]
      _ = 0 := by norm_num
  have h0 : 0 = -(((5 * p : ℕ)) : ZMod q) := by simpa [hd0] using hd
  exact (K5pQR.neg_5p_ne_zero (p := p) (q := q) hq5 hpq) h0.symm

/-- нет корней ⟹ f5mod p q неприводим (deg 2). -/
lemma f5mod_irreducible_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) :
    Irreducible (f5mod p q) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f5mod_natDegree]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f5mod] using hx

/-- f5mod p q ∈ monicFactorsMod θ q (нет корней). -/
lemma f5mod_mem_monicFactors_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) :
    f5mod p q ∈ RingOfIntegers.monicFactorsMod (omegaK5_int p) q := by
  change f5mod p q ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)))).toFinset
  rw [minpoly_map_eq_f5mod q]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (f5mod_ne_zero)]
  exact ⟨f5mod_irreducible_of_no_root hnroot, f5mod_monic, dvd_rfl⟩

/-- (X−Cx) ∈ monicFactorsMod θ q при корне x. -/
lemma split_factorA_mem {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omegaK5_int p) q := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)))).toFinset
  rw [minpoly_map_eq_f5mod q]
  rw [f5mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (1 - x), rfl⟩⟩

/-- (X−C(1−x)) ∈ monicFactorsMod θ q при корне x. -/
lemma split_factorB_mem {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    (X - C (1 - x)) ∈ RingOfIntegers.monicFactorsMod (omegaK5_int p) q := by
  change (X - C (1 - x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)))).toFinset
  rw [minpoly_map_eq_f5mod q]
  rw [f5mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (1 - x), Polynomial.monic_X_sub_C (1 - x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- (X−C r) ∈ monicFactorsMod θ q при двойном корне r: (X−Cr)² = f5mod p q. -/
lemma ram_factor_mem (r : ZMod q) (hr : (X - C r) ^ 2 = f5mod p q) :
    (X - C r) ∈ RingOfIntegers.monicFactorsMod (omegaK5_int p) q := by
  change (X - C r) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)))).toFinset
  rw [minpoly_map_eq_f5mod q]
  rw [← hr]
  rw [pow_two]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C r, Polynomial.monic_X_sub_C r, ⟨X - C r, rfl⟩⟩

/-- тип «простой идеал над (q)». -/
abbrev OverQ (p q : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] [Fact q.Prime] : Type :=
  (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 (K5P p))

/-- IsPrime-свидетель элемента OverQ. -/
lemma isPrime_of_over (Q : OverQ p q) : (Q : Ideal (𝓞 (K5P p))).IsPrime := Q.2.1

/-- LiesOver-свидетель элемента OverQ. -/
lemma liesOver_of_over (Q : OverQ p q) :
    (Q : Ideal (𝓞 (K5P p))).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := Q.2.2

/-- простой идеал над (q) при отсутствии корней (единственный; KD). -/
def PinertKD (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p) (θ := omegaK5_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm
      ⟨f5mod p q, f5mod_mem_monicFactors_of_no_root hnroot⟩

/-- первый расщепляющий идеал над (q): фактор X−x. -/
def PsplitA {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p) (θ := omegaK5_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй расщепляющий идеал над (q): фактор X−(1−x). -/
def PsplitB {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p) (θ := omegaK5_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C (1 - x), split_factorB_mem hx⟩

/-- разветвлённый идеал над (q): фактор X−r (r — двойной корень). -/
def PramifiedKD (r : ZMod q) (hr : (X - C r) ^ 2 = f5mod p q) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p) (θ := omegaK5_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C r, ram_factor_mem r hr⟩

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

/-- классификация: монический фактор minpoly mod q (нет корней) равен f5mod p q. -/
lemma inert_classify
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)))).toFinset) :
    Q = f5mod p q := by
  rw [minpoly_map_eq_f5mod q] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := f5mod p q) hQ
    (f5mod_irreducible_of_no_root hnroot) (f5mod_monic)

/-- классификация: любой простой над (q) равен PinertKD (нет корней). -/
lemma primesOver_inert_eq
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) (P : OverQ p q) :
    P = PinertKD (q := q) hnroot := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p)
    (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = f5mod p q := inert_classify hnroot hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨f5mod p q, f5mod_mem_monicFactors_of_no_root hnroot⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PinertKD (q := q) hnroot := rfl

/-- классификация: монический фактор minpoly mod q (корень x) равен X−x или X−(1−x). -/
lemma split_classify {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)))).toFinset) :
    Q = X - C x ∨ Q = X - C (1 - x) := by
  rw [minpoly_map_eq_f5mod q] at hQ
  rw [f5mod_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod q) (A := X - C x) (B := X - C (1 - x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (1 - x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (1 - x))

/-- классификация: любой простой над (q) равен PsplitA или PsplitB (корень x). -/
lemma primesOver_split_eq {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0)
    (P : OverQ p q) :
    P = PsplitA (q := q) hx ∨ P = PsplitB (q := q) hx := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p)
    (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQclass : Q = X - C x ∨ Q = X - C (1 - x) := split_classify hx hQm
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
      _ = e.symm ⟨X - C (1 - x), split_factorB_mem hx⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQb)
      _ = PsplitB (q := q) hx := rfl

/-- классификация: монический фактор minpoly mod q (двойной корень r) равен X−r. -/
lemma ram_classify (r : ZMod q) (hr : (X - C r) ^ 2 = f5mod p q) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK5_int p)))).toFinset) :
    Q = X - C r := by
  rw [minpoly_map_eq_f5mod q] at hQ
  rw [← hr] at hQ
  rw [pow_two] at hQ
  rcases monic_irred_mem_dvd (F := ZMod q) (A := X - C r) (B := X - C r) hQ
    (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero
    (Polynomial.irreducible_X_sub_C r) (Polynomial.irreducible_X_sub_C r)
    (Polynomial.monic_X_sub_C r) (Polynomial.monic_X_sub_C r) with h | h
  · exact h
  · exact h

/-- классификация: любой простой над (q) равен PramifiedKD (двойной корень r). -/
lemma primesOver_ram_eq (r : ZMod q) (hr : (X - C r) ^ 2 = f5mod p q) (P : OverQ p q) :
    P = PramifiedKD r hr := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p)
    (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = X - C r := ram_classify r hr hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨X - C r, ram_factor_mem r hr⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PramifiedKD r hr := rfl

/-- инерция PinertKD = 2 (степень f5mod p q). -/
lemma PinertKD_inertia
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) :
    (((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (K5P p))).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5P p) (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := f5mod p q) (f5mod_mem_monicFactors_of_no_root hnroot)
  rw [f5mod_natDegree] at h'
  simpa [PinertKD] using h'

/-- инерция PsplitA = 1. -/
lemma PsplitA_inertia {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    (((PsplitA hx : OverQ p q) : Ideal (𝓞 (K5P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5P p) (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1. -/
lemma PsplitB_inertia {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    (((PsplitB hx : OverQ p q) : Ideal (𝓞 (K5P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5P p) (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C (1 - x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- инерция PramifiedKD = 1 (степень X−r). -/
lemma PramifiedKD_inertia (r : ZMod q) (hr : (X - C r) ^ 2 = f5mod p q) :
    (((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K5P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5P p) (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C r) (ram_factor_mem r hr)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PramifiedKD] using h'

/-- absNorm PinertKD = q² (инертный случай). -/
lemma PinertKD_norm
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) :
    Ideal.absNorm ((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (K5P p))) = q ^ 2 := by
  let P : Ideal (𝓞 (K5P p)) := (PinertKD hnroot : OverQ p q)
  haveI : P.IsPrime := (PinertKD hnroot : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PinertKD hnroot : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PinertKD_inertia hnroot]

/-- absNorm PsplitA = q. -/
lemma PsplitA_norm {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    Ideal.absNorm ((PsplitA hx : OverQ p q) : Ideal (𝓞 (K5P p))) = q := by
  let P : Ideal (𝓞 (K5P p)) := (PsplitA hx : OverQ p q)
  haveI : P.IsPrime := (PsplitA hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitA hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = q. -/
lemma PsplitB_norm {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    Ideal.absNorm ((PsplitB hx : OverQ p q) : Ideal (𝓞 (K5P p))) = q := by
  let P : Ideal (𝓞 (K5P p)) := (PsplitB hx : OverQ p q)
  haveI : P.IsPrime := (PsplitB hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitB hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitB_inertia hx]
  norm_num

/-- absNorm PramifiedKD = q. -/
lemma PramifiedKD_norm (r : ZMod q) (hr : (X - C r) ^ 2 = f5mod p q) :
    Ideal.absNorm ((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K5P p))) = q := by
  let P : Ideal (𝓞 (K5P p)) := (PramifiedKD r hr : OverQ p q)
  haveI : P.IsPrime := (PramifiedKD r hr : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PramifiedKD r hr : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PramifiedKD_inertia r hr]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ 1−x при q ∉ {5,p}). -/
lemma PsplitA_ne_PsplitB (hq5 : q ≠ 5) (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    ((PsplitA hx : OverQ p q) : Ideal (𝓞 (K5P p))) ≠
      ((PsplitB hx : OverQ p q) : Ideal (𝓞 (K5P p))) := by
  intro h
  have hS : (PsplitA (q := q) hx : OverQ p q) = PsplitB (q := q) hx := by
    apply Subtype.ext
    exact h
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p)
    (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
  have hEq : (e (PsplitA hx : OverQ p q)).1 = (e (PsplitB hx : OverQ p q)).1 := by
    exact congrArg (fun x : OverQ p q => (e x).1) hS
  have hfac : (X - C x : (ZMod q)[X]) = X - C (1 - x) := by
    simpa [PsplitA, PsplitB] using hEq
  have hcoeff := congrArg (fun q0 : (ZMod q)[X] => q0.coeff 0) hfac
  have hxeq : x = 1 - x := by
    apply neg_injective
    simpa using hcoeff
  exact (root_ne_conj hq5 hpq hx) hxeq

end kd

-- =====================================================================
-- §3b. СПЕЦИАЛИЗАЦИЯ ВЕТВЕЙ РАЗВЕТВЛЕНИЯ: 𝔭₅ (q = 5) и 𝔭_p (q = p)
-- =====================================================================

section ramified_specific

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- 𝔭₅ — единственный простой над (5): фактор X−3, f5 mod 5 = (X−3)². -/
def PramFiveKD : OverQ p 5 :=
  PramifiedKD (q := 5) (r := (3 : ZMod 5)) five_sq_double_root

/-- 𝔭_p — единственный простой над (p): фактор X−r, r = 2⁻¹ = (p+1)/2. -/
def PramPKD : OverQ p p :=
  PramifiedKD (q := p) (r := (rootP p : ZMod p)) p_sq_double_root

/-- инерция 𝔭₅ = 1. -/
lemma PramFiveKD_inertia :
    (((PramFiveKD (p := p) : OverQ p 5) : Ideal (𝓞 (K5P p))).inertiaDeg ℤ) = 1 := by
  have h := PramifiedKD_inertia (p := p) (q := 5) (r := (3 : ZMod 5)) five_sq_double_root
  simpa [PramFiveKD] using h

/-- инерция 𝔭_p = 1. -/
lemma PramPKD_inertia :
    (((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K5P p))).inertiaDeg ℤ) = 1 := by
  have h := PramifiedKD_inertia (p := p) (q := p) (r := (rootP p : ZMod p)) p_sq_double_root
  simpa [PramPKD] using h

/-- норма 𝔭₅ = 5. -/
lemma PramFiveKD_norm :
    Ideal.absNorm ((PramFiveKD (p := p) : OverQ p 5) : Ideal (𝓞 (K5P p))) = 5 := by
  have h := PramifiedKD_norm (p := p) (q := 5) (r := (3 : ZMod 5)) five_sq_double_root
  simpa [PramFiveKD] using h

/-- норма 𝔭_p = p. -/
lemma PramPKD_norm :
    Ideal.absNorm ((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K5P p))) = p := by
  have h := PramifiedKD_norm (p := p) (q := p) (r := (rootP p : ZMod p)) p_sq_double_root
  simpa [PramPKD] using h

/-- единственность: любой простой над (5) равен 𝔭₅. -/
lemma primesOver_five_eq (P : OverQ p 5) : P = PramFiveKD (p := p) := by
  have h := primesOver_ram_eq (p := p) (q := 5) (r := (3 : ZMod 5)) five_sq_double_root P
  simpa [PramFiveKD] using h

/-- единственность: любой простой над (p) равен 𝔭_p. -/
lemma primesOver_p_eq (P : OverQ p p) : P = PramPKD (p := p) := by
  have h := primesOver_ram_eq (p := p) (q := p) (r := (rootP p : ZMod p)) p_sq_double_root P
  simpa [PramPKD] using h

end ramified_specific

-- =====================================================================
-- §4. KD-SPAN-ФОРМЫ РАЗВЕТВЛЁННЫХ ИДЕАЛОВ: 𝔭 = (q, θ−a)
-- =====================================================================

section spans

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]

/-- ОБЩАЯ KD-span-форма разветвлённого идеала: 𝔭 = (q, θ−a), если образ Q = X−C a
mod q равен X−C r (двойной корень). -/
lemma PramifiedKD_span {a : ℤ} (r : ZMod q) (hr : (X - C r) ^ 2 = f5mod p q)
    (har : (Int.castRingHom (ZMod q)) a = r) :
    ((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K5P p))) =
      Ideal.span ({(q : 𝓞 (K5P p)), omegaK5_int p - (a : 𝓞 (K5P p))} :
        Set (𝓞 (K5P p))) := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5P p)
    (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
  have hQmap : (X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)) = X - C r := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, har]
  have hQ : (X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)) ∈
      RingOfIntegers.monicFactorsMod (omegaK5_int p) q := by
    rw [hQmap]
    exact ram_factor_mem r hr
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K5P p) (θ := omegaK5_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := (X - C a : ℤ[X])) hQ
  have hmemeq : (⟨X - C r, ram_factor_mem r hr⟩ :
        {Q : (ZMod q)[X] // Q ∈ RingOfIntegers.monicFactorsMod (omegaK5_int p) q}) =
      ⟨(X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)), hQ⟩ :=
    Subtype.ext hQmap.symm
  have hae : (Polynomial.aeval (omegaK5_int p) (X - C a : ℤ[X])) =
      omegaK5_int p - (a : 𝓞 (K5P p)) := by
    simp
  calc
    ((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K5P p)))
        = ↑(e.symm ⟨X - C r, ram_factor_mem r hr⟩) := rfl
    _ = ↑(e.symm ⟨(X - C a : ℤ[X]).map (Int.castRingHom (ZMod q)), hQ⟩) := by
        rw [hmemeq]
    _ = Ideal.span ({(q : 𝓞 (K5P p)), omegaK5_int p - (a : 𝓞 (K5P p))} :
          Set (𝓞 (K5P p))) := by
        rw [hspan, hae]

end spans

section spans_specific

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- 𝔭₅ = (5, ω−3): KD-span-форма ветви 5. -/
lemma PramFiveKD_span :
    ((PramFiveKD (p := p) : OverQ p 5) : Ideal (𝓞 (K5P p))) =
      Ideal.span ({(5 : 𝓞 (K5P p)), omegaK5_int p - 3} : Set (𝓞 (K5P p))) := by
  have h := PramifiedKD_span (p := p) (q := 5) (r := (3 : ZMod 5))
    five_sq_double_root (a := 3) (by norm_num)
  simpa [PramFiveKD] using h

/-- 𝔭_p = (p, ω−r), r = 2⁻¹ = (p+1)/2: KD-span-форма ветви p. -/
lemma PramPKD_span :
    ((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K5P p))) =
      Ideal.span ({(p : 𝓞 (K5P p)), omegaK5_int p - ((rootP p : ℤ) : 𝓞 (K5P p))} :
        Set (𝓞 (K5P p))) := by
  have h := PramifiedKD_span (p := p) (q := p) (r := (rootP p : ZMod p))
    p_sq_double_root (a := (rootP p : ℤ)) (by simp)
  simpa [PramPKD] using h

end spans_specific

-- =====================================================================
-- §5. ФОРМЫ РАЗЛОЖЕНИЙ (равенство через нормы и делимость)
-- =====================================================================

section ideal_forms

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- def-цель (расщепление, q ∉ {5,p}): q·𝓞 = 𝔭₁·𝔭₂. -/
def split_ideal_form (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ 𝔭₁ 𝔭₂ : Ideal (𝓞 (K5P p)),
    𝔭₁.IsPrime ∧ 𝔭₂.IsPrime ∧ 𝔭₁ ≠ 𝔭₂ ∧
      (Ideal.span ({((q : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))) = 𝔭₁ * 𝔭₂

/-- def-цель (инерция, q ∉ {5,p}): q·𝓞 = 𝔭. -/
def inert_ideal_form (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K5P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((q : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))) = 𝔭

/-- def-цель (ветвь 5): 5·𝓞 = 𝔭₅². -/
def ramified_five_ideal_form : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K5P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((5 : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))) = 𝔭 ^ 2

/-- def-цель (ветвь p): p·𝓞 = 𝔭_p². -/
def ramified_p_ideal_form : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K5P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))) = 𝔭 ^ 2

end ideal_forms

section cardinality

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- главный идеал (q) в 𝓞 K5p (intCast-форма, как в def-целях). -/
def qIdeal (q : ℕ) : Ideal (𝓞 (K5P p)) :=
  Ideal.span ({((q : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))

/-- ((q : ℤ) : 𝓞) = (q : 𝓞). -/
lemma intCastElem_eq (q : ℕ) : ((q : ℤ) : 𝓞 (K5P p)) = (q : 𝓞 (K5P p)) := by simp

/-- qIdeal q = span {(q : ℕ)-каст}. -/
lemma qIdeal_eq_natCast_span (q : ℕ) :
    qIdeal q = Ideal.span ({(q : 𝓞 (K5P p))} : Set (𝓞 (K5P p))) := by
  unfold qIdeal
  apply congrArg Ideal.span
  ext x
  constructor <;> intro hx <;> simpa [intCastElem_eq q] using hx

/-- finrank ℤ (𝓞 K5p) = 2 (NumberField.RingOfIntegers.rank + finrank_K5P). -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 (K5P p)) = 2 := by
  rw [NumberField.RingOfIntegers.rank, finrank_K5P]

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
private lemma eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 (K5P p))} (hIJ : I ≤ J) (hI0 : I ≠ ⊥)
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
private lemma intCast_mem_of_liesOver {P : Ideal (𝓞 (K5P p))} {q : ℕ}
    (hP : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) : ((q : ℤ) : 𝓞 (K5P p)) ∈ P := by
  have hq : (q : ℤ) ∈ (Ideal.span ({(q : ℤ)} : Set ℤ) : Ideal ℤ) := Ideal.subset_span (by simp)
  letI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := hP
  simpa using
    ((Ideal.mem_of_liesOver (p := (Ideal.span ({(q : ℤ)} : Set ℤ) : Ideal ℤ)) (P := P)
      (x := (q : ℤ))).mp hq)

/-- простой идеал P над (q): (q) ≤ P. -/
private lemma qIdeal_le_of_liesOver {P : Ideal (𝓞 (K5P p))} {q : ℕ}
    (hP : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) : qIdeal q ≤ P := by
  change (Ideal.span ({((q : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p))) : Ideal (𝓞 (K5P p))) ≤ P
  rw [Ideal.span_le]
  intro x hx
  simp at hx
  subst hx
  exact intCast_mem_of_liesOver hP

/-- простой идеал над (q) ненулевой (absNorm = q^{inertia} ≠ 0). -/
private lemma over_not_bot {q : ℕ} [Fact q.Prime] (P : OverQ p q) :
    (P : Ideal (𝓞 (K5P p))) ≠ ⊥ := by
  haveI : (P : Ideal (𝓞 (K5P p))).IsPrime := P.2.1
  haveI : (P : Ideal (𝓞 (K5P p))).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := P.2.2
  intro h0
  have habs : Ideal.absNorm (P : Ideal (𝓞 (K5P p))) = 0 := by
    rw [h0]
    exact Ideal.absNorm_bot
  have hpow := Ideal.pow_inertiaDeg (p := q) (P : Ideal (𝓞 (K5P p)))
  have : q ^ (P : Ideal (𝓞 (K5P p))).inertiaDeg ℤ = 0 := by
    rwa [← hpow] at habs
  exact (pow_ne_zero _ (by exact (Fact.out : Nat.Prime q).ne_zero)) this

/-- простой идеал над (q) максимален (кольцо целых числового поля). -/
private lemma isMaximal_of_over {q : ℕ} [Fact q.Prime] (P : OverQ p q) :
    (P : Ideal (𝓞 (K5P p))).IsMaximal := by
  haveI : (P : Ideal (𝓞 (K5P p))).IsPrime := P.2.1
  exact Ideal.isMaximal_of_isPrime_of_ne_bot (P : Ideal (𝓞 (K5P p))) (over_not_bot P)

end ideal_eq

section ideal_forms_closed

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- РАСЩЕПЛЕНИЕ: q ∉ {5,p}, x — корень f5 mod q ⟹ q·𝓞 = 𝔭₁·𝔭₂. -/
theorem split_ideal_form_closed {q : ℕ} [Fact q.Prime] (hq5 : q ≠ 5) (hpq : q ≠ p)
    {x : ZMod q} (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    split_ideal_form (p := p) (q := q) := by
  let P₁ : OverQ p q := PsplitA (p := p) (q := q) (x := x) hx
  let P₂ : OverQ p q := PsplitB (p := p) (q := q) (x := x) hx
  let 𝔭₁ : Ideal (𝓞 (K5P p)) := (P₁ : OverQ p q)
  let 𝔭₂ : Ideal (𝓞 (K5P p)) := (P₂ : OverQ p q)
  have hP1 : 𝔭₁.IsPrime := P₁.2.1
  have hP2 : 𝔭₂.IsPrime := P₂.2.1
  have hne : 𝔭₁ ≠ 𝔭₂ := by
    simpa [𝔭₁, 𝔭₂, P₁, P₂] using
      (PsplitA_ne_PsplitB (p := p) (q := q) hq5 hpq hx)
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

/-- ИНЕРЦИЯ: q ∉ {5,p}, нет корней f5 mod q ⟹ q·𝓞 = 𝔭 (𝔭 = PinertKD). -/
theorem inert_ideal_form_closed {q : ℕ} [Fact q.Prime] (_hq5 : q ≠ 5) (_hpq : q ≠ p)
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) :
    inert_ideal_form (p := p) (q := q) := by
  let P : OverQ p q := PinertKD (p := p) (q := q) hnroot
  let 𝔭 : Ideal (𝓞 (K5P p)) := (P : OverQ p q)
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

/-- РАЗВЕТВЛЕНИЕ В 5: 5·𝓞 = 𝔭₅², 𝔭₅ = PramFiveKD (span-форма (5, ω−3)). -/
theorem ramified_five_ideal_form_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    ramified_five_ideal_form (p := p) := by
  let P : OverQ p 5 := PramFiveKD (p := p)
  let 𝔭 : Ideal (𝓞 (K5P p)) := (P : OverQ p 5)
  have hIsPrime : 𝔭.IsPrime := P.2.1
  have hnorm𝔭 : Ideal.absNorm 𝔭 = 5 := by
    simpa [𝔭, P] using PramFiveKD_norm (p := p)
  have hnormJ : Ideal.absNorm (𝔭 ^ 2) = 5 ^ 2 := by
    rw [map_pow, hnorm𝔭]
  have h𝔭_span : 𝔭 = Ideal.span ({(5 : 𝓞 (K5P p)), omegaK5_int p - 3} :
      Set (𝓞 (K5P p))) := by
    simpa [𝔭, P] using PramFiveKD_span (p := p)
  have hth : (omegaK5_int p : 𝓞 (K5P p)) ^ 2 =
      omegaK5_int p - (c5 p : 𝓞 (K5P p)) := by
    have hz := theta_sq_sub_c (p := p)
    apply eq_sub_of_add_eq
    calc
      (omegaK5_int p : 𝓞 (K5P p)) ^ 2 + (c5 p : 𝓞 (K5P p)) =
          ((omegaK5_int p : 𝓞 (K5P p)) ^ 2 - omegaK5_int p +
            (c5 p : 𝓞 (K5P p))) + omegaK5_int p := by ring
      _ = omegaK5_int p := by rw [hz, zero_add]
  have h9Z : (9 : ℤ) - (c5 p : ℤ) = 5 * (1 - (p / 4 : ℤ)) := by
    have hc : (c5 p : ℤ) = 5 * (p / 4 : ℤ) + 4 := by
      have h := c5_eq_five_mul_div_four_add_four (p := p) (Fact.out : p % 4 = 3)
      exact_mod_cast h
    rw [hc]
    ring
  have h9 : ((9 : 𝓞 (K5P p)) - (c5 p : 𝓞 (K5P p))) =
      (5 : 𝓞 (K5P p)) * ((1 : 𝓞 (K5P p)) - ((p / 4 : ℤ) : 𝓞 (K5P p))) := by
    have h := congrArg (Int.castRingHom (𝓞 (K5P p))) h9Z
    simpa using h
  have hprod : (omegaK5_int p - 3) ^ 2 = (5 : 𝓞 (K5P p)) *
      (((1 : 𝓞 (K5P p)) - ((p / 4 : ℤ) : 𝓞 (K5P p))) - omegaK5_int p) := by
    calc
      (omegaK5_int p - 3) ^ 2 =
          (omegaK5_int p : 𝓞 (K5P p)) ^ 2 - 6 * omegaK5_int p + 9 := by ring
      _ = (omegaK5_int p - (c5 p : 𝓞 (K5P p))) - 6 * omegaK5_int p + 9 := by rw [hth]
      _ = -5 * omegaK5_int p + ((9 : 𝓞 (K5P p)) - (c5 p : 𝓞 (K5P p))) := by ring
      _ = -5 * omegaK5_int p + (5 : 𝓞 (K5P p)) *
            ((1 : 𝓞 (K5P p)) - ((p / 4 : ℤ) : 𝓞 (K5P p))) := by rw [h9]
      _ = (5 : 𝓞 (K5P p)) *
            (((1 : 𝓞 (K5P p)) - ((p / 4 : ℤ) : 𝓞 (K5P p))) - omegaK5_int p) := by ring
  have hmem22 : (omegaK5_int p - 3) ^ 2 ∈ qIdeal 5 := by
    rw [qIdeal_eq_natCast_span 5, Ideal.mem_span_singleton]
    exact ⟨((1 : 𝓞 (K5P p)) - ((p / 4 : ℤ) : 𝓞 (K5P p))) - omegaK5_int p, hprod⟩
  have hmem11 : (5 : 𝓞 (K5P p)) * (5 : 𝓞 (K5P p)) ∈ qIdeal 5 := by
    rw [qIdeal_eq_natCast_span 5, Ideal.mem_span_singleton]
    exact ⟨(5 : 𝓞 (K5P p)), by ring⟩
  have hmem12 : (5 : 𝓞 (K5P p)) * (omegaK5_int p - 3) ∈ qIdeal 5 := by
    rw [qIdeal_eq_natCast_span 5, Ideal.mem_span_singleton]
    exact ⟨omegaK5_int p - 3, by ring⟩
  have hmem21 : (omegaK5_int p - 3) * (5 : 𝓞 (K5P p)) ∈ qIdeal 5 := by
    rw [qIdeal_eq_natCast_span 5, Ideal.mem_span_singleton]
    exact ⟨omegaK5_int p - 3, by ring⟩
  have hleJ : 𝔭 ^ 2 ≤ qIdeal 5 := by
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
    have hq : 5 ^ 2 ≠ 0 := pow_ne_zero 2 (by norm_num)
    exact hq (by rwa [hnormJ] at hz)
  have heq : 𝔭 ^ 2 = qIdeal 5 :=
    eq_of_le_of_absNorm_eq hleJ hJ0 (hnormJ.trans (absNorm_span_intCast (p := p) 5).symm)
  unfold ramified_five_ideal_form
  refine ⟨𝔭, hIsPrime, ?_⟩
  change qIdeal 5 = 𝔭 ^ 2
  exact heq.symm

/-- РАЗВЕТВЛЕНИЕ В p: p·𝓞 = 𝔭_p², 𝔭_p = PramPKD (span-форма (p, ω−r)). -/
theorem ramified_p_ideal_form_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    ramified_p_ideal_form (p := p) := by
  let P : OverQ p p := PramPKD (p := p)
  let 𝔭 : Ideal (𝓞 (K5P p)) := (P : OverQ p p)
  let r : 𝓞 (K5P p) := ((rootP p : ℤ) : 𝓞 (K5P p))
  have hIsPrime : 𝔭.IsPrime := P.2.1
  have hnorm𝔭 : Ideal.absNorm 𝔭 = p := by
    simpa [𝔭, P] using PramPKD_norm (p := p)
  have hnormJ : Ideal.absNorm (𝔭 ^ 2) = p ^ 2 := by
    rw [map_pow, hnorm𝔭]
  have h𝔭_span : 𝔭 = Ideal.span ({(p : 𝓞 (K5P p)), omegaK5_int p - r} :
      Set (𝓞 (K5P p))) := by
    simpa [𝔭, P, r] using PramPKD_span (p := p)
  have hth : (omegaK5_int p : 𝓞 (K5P p)) ^ 2 =
      omegaK5_int p - (c5 p : 𝓞 (K5P p)) := by
    have hz := theta_sq_sub_c (p := p)
    apply eq_sub_of_add_eq
    calc
      (omegaK5_int p : 𝓞 (K5P p)) ^ 2 + (c5 p : 𝓞 (K5P p)) =
          ((omegaK5_int p : 𝓞 (K5P p)) ^ 2 - omegaK5_int p +
            (c5 p : 𝓞 (K5P p))) + omegaK5_int p := by ring
      _ = omegaK5_int p := by rw [hz, zero_add]
  have hA : (2 : 𝓞 (K5P p)) * r = (p : 𝓞 (K5P p)) + 1 := by
    have h2r : 2 * rootP p = p + 1 := by
      unfold rootP
      apply Nat.mul_div_cancel'
      have hp3 : p % 4 = 3 := Fact.out
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h := congrArg (fun n : ℕ => (n : 𝓞 (K5P p))) h2r
    push_cast at h
    simpa [r] using h
  have hB : r ^ 2 = (c5 p : 𝓞 (K5P p)) + (p : 𝓞 (K5P p)) * ((p / 4 : ℤ) : 𝓞 (K5P p)) := by
    have h := congrArg (Int.castRingHom (𝓞 (K5P p)))
      (rootP_sq_int (p := p) (Fact.out : p % 4 = 3))
    simpa [r] using h
  have hprod : (omegaK5_int p - r) ^ 2 = (p : 𝓞 (K5P p)) *
      (((p / 4 : ℤ) : 𝓞 (K5P p)) - omegaK5_int p) := by
    calc
      (omegaK5_int p - r) ^ 2 =
          (omegaK5_int p : 𝓞 (K5P p)) ^ 2 - 2 * r * omegaK5_int p + r ^ 2 := by ring
      _ = (omegaK5_int p - (c5 p : 𝓞 (K5P p))) - 2 * r * omegaK5_int p +
          ((c5 p : 𝓞 (K5P p)) + (p : 𝓞 (K5P p)) * ((p / 4 : ℤ) : 𝓞 (K5P p))) := by
            rw [hth, hB]
      _ = (omegaK5_int p - (c5 p : 𝓞 (K5P p))) - ((p : 𝓞 (K5P p)) + 1) * omegaK5_int p +
          ((c5 p : 𝓞 (K5P p)) + (p : 𝓞 (K5P p)) * ((p / 4 : ℤ) : 𝓞 (K5P p))) := by
            rw [← hA]
      _ = -((p : 𝓞 (K5P p)) * omegaK5_int p) +
          (p : 𝓞 (K5P p)) * ((p / 4 : ℤ) : 𝓞 (K5P p)) := by ring
      _ = (p : 𝓞 (K5P p)) * (((p / 4 : ℤ) : 𝓞 (K5P p)) - omegaK5_int p) := by ring
  have hmem22 : (omegaK5_int p - r) ^ 2 ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨((p / 4 : ℤ) : 𝓞 (K5P p)) - omegaK5_int p, hprod⟩
  have hmem11 : (p : 𝓞 (K5P p)) * (p : 𝓞 (K5P p)) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨(p : 𝓞 (K5P p)), by ring⟩
  have hmem12 : (p : 𝓞 (K5P p)) * (omegaK5_int p - r) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨omegaK5_int p - r, by ring⟩
  have hmem21 : (omegaK5_int p - r) * (p : 𝓞 (K5P p)) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    exact ⟨omegaK5_int p - r, by ring⟩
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

-- заземление: цели k5p_ground закрыты

/-- ground_goal_ramified_five ЗАКРЫТА (5·𝓞 = 𝔭₅²). -/
theorem ground_ramified_five_closed : ground_goal_ramified_five (p := p) := by
  unfold ground_goal_ramified_five
  rcases ramified_five_ideal_form_closed (p := p) with ⟨𝔭, hprime, heq⟩
  exact ⟨𝔭, hprime, heq⟩

/-- ground_goal_ramified_p ЗАКРЫТА (p·𝓞 = 𝔭_p²). -/
theorem ground_ramified_p_closed : ground_goal_ramified_p (p := p) := by
  unfold ground_goal_ramified_p
  rcases ramified_p_ideal_form_closed (p := p) with ⟨𝔭, hprime, heq⟩
  exact ⟨𝔭, hprime, heq⟩

/-- ground_goal_split ЗАКРЫТА: χ_{−5p}(q) = 1 ⟹ q·𝓞 = 𝔮₁𝔮₂. -/
theorem ground_split_closed (q : ℕ) [Fact q.Prime] : ground_goal_split (p := p) q := by
  intro hq5 hpq hχ
  have hroot : ∃ r : ZMod q, (f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0 :=
    (K5pQR.split_iff_qr (p := p) q hq5 hpq).mpr hχ
  rcases hroot with ⟨r, hr⟩
  have hx : r ^ 2 - r + (c5 p : ZMod q) = 0 := (K5pQR.f5Z_eval₂_eq q r).mp hr
  rcases split_ideal_form_closed (p := p) hq5 hpq hx with ⟨𝔭₁, 𝔭₂, hp1, hp2, _, heq⟩
  exact ⟨𝔭₁, 𝔭₂, hp1, hp2, heq⟩

end ideal_forms_closed

-- =====================================================================
-- §6. QR-СВОДКА, КЛАССИФИКАЦИЯ, ЦЕЛИ k5p_basis_close
-- =====================================================================

section qr_summary

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]

/-- корень f5 mod q ⟺ χ_{−5p}(q) = 1 (q ∉ {5,p}, включая q = 2) — в обозначениях f5mod. -/
theorem root_iff_chi5p (hq5 : q ≠ 5) (hpq : q ≠ p) :
    (∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) ↔ chi5p p (q : ℤ) = 1 := by
  have hstd : (∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) ↔
      (∃ r : ZMod q, (f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) :=
    exists_congr (fun r => (K5pQR.f5Z_eval₂_eq q r).symm)
  rw [hstd]
  exact K5pQR.split_iff_qr (p := p) q hq5 hpq

/-- χ_{−5p}(q) = −1 ⟺ корней f5 mod q нет (q ∉ {5,p}). -/
theorem no_root_iff_chi5p_neg (hq5 : q ≠ 5) (hpq : q ≠ p) :
    chi5p p (q : ℤ) = -1 ↔ ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0 := by
  have hstd : (¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) ↔
      (¬ ∃ r : ZMod q, (f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) :=
    not_congr (exists_congr (fun r => (K5pQR.f5Z_eval₂_eq q r).symm))
  rw [hstd]
  exact K5pQR.inert_iff_qr (p := p) q hq5 hpq

/-- расщепление: корень f5 mod q даёт ДВА РАЗЛИЧНЫХ простых идеала над (q). -/
theorem split_two_over_of_root (hq5 : q ≠ 5) (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 - x + (c5 p : ZMod q) = 0) :
    ∃ P₁ P₂ : OverQ p q, P₁ ≠ P₂ := by
  refine ⟨PsplitA (q := q) hx, PsplitB (q := q) hx, ?_⟩
  intro hsub
  apply PsplitA_ne_PsplitB (p := p) (q := q) hq5 hpq hx
  exact congrArg (fun t : OverQ p q => (t : Ideal (𝓞 (K5P p)))) hsub

/-- инерция: нет корней f5 mod q ⟹ РОВНО один простой идеал над (q). -/
theorem inert_single_over_of_no_root (_hq5 : q ≠ 5) (_hpq : q ≠ p)
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0) :
    ∀ P : OverQ p q, P = PinertKD (q := q) hnroot :=
  fun P => primesOver_inert_eq hnroot P

/-- ДИХОТОМИЯ НОРМ: любой простой над (q) (q ∉ {5,p}) имеет норму q или q²
(расщепление с инерцией 1 / инерция с инерцией 2). -/
theorem primesOver_norm_dichotomy (_hq5 : q ≠ 5) (_hpq : q ≠ p) (P : OverQ p q) :
    Ideal.absNorm ((P : OverQ p q) : Ideal (𝓞 (K5P p))) = q ∨
      Ideal.absNorm ((P : OverQ p q) : Ideal (𝓞 (K5P p))) = q ^ 2 := by
  by_cases hroot : ∃ x : ZMod q, x ^ 2 - x + (c5 p : ZMod q) = 0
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

end qr_summary

section next_file_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k5p_basis_close №1: (1, ω) — ℤ-базис 𝓞 K5p (закрывает `ground_goal_obasis`). -/
def basis_close_goal_obasis : Prop := ground_goal_obasis (p := p)

/-- ЦЕЛЬ k5p_basis_close №2: discr K5p = −5p (через `QuadGeneric.discr_field_of_obasis`
после ℤ-базиса; ср. param_basis_close §1–§2). -/
def basis_close_goal_discr : Prop := ground_goal_discr (p := p)

/-- ПАКЕТ ЦЕЛЕЙ k5p_basis_close: basis_close_goal_obasis ∧ basis_close_goal_discr.
(`ground_goal_ringOfIntegers` УЖЕ закрыт здесь: `ground_ringOfIntegers_closed`;
формы идеалов закрыты в §5; остались ℤ-базис и дискриминант.) -/
def next_file_goals : Prop :=
  basis_close_goal_obasis (p := p) ∧ basis_close_goal_discr (p := p)

end next_file_goals

-- =====================================================================
-- §7. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7): 3-расщепление, 5- и 7-разветвление
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина p = 7: c5 = 9, f5 = X²−X+9, дискриминант −35. -/
example : c5 7 = 9 := by norm_num [c5]

/-- Витрина p = 7, q = 3: χ_{−35}(3) = (3/5)(3/7) = (−1)(−1) = 1 — расщепление. -/
example : chi5p 7 (3 : ℤ) = 1 := by norm_num [chi5p]

/-- 3-расщепление (x = 0 — корень f5 mod 3): 𝔭₁𝔭₂-форма 3·𝓞 = 𝔭₁𝔭₂. -/
example : split_ideal_form (p := 7) (q := 3) :=
  split_ideal_form_closed (p := 7) (q := 3) (by norm_num) (by norm_num)
    (x := 0) (by decide)

/-- Витрина p = 7, q = 2: χ_{−35}(2) = (2/5)(2/7) = (−1)(1) = −1 — инерция. -/
example : chi5p 7 (2 : ℤ) = -1 := by norm_num [chi5p]

/-- 2-инерция: 2·𝓞 = 𝔭 (инертный простой, норма 4). -/
example : inert_ideal_form (p := 7) (q := 2) :=
  inert_ideal_form_closed (p := 7) (q := 2) (by norm_num) (by norm_num) (by decide)

/-- Витрина 5-разветвления: 𝔭₅ = (5, ω−3). -/
example : ((PramFiveKD (p := 7) : OverQ 7 5) : Ideal (𝓞 (K5P 7))) =
    Ideal.span ({(5 : 𝓞 (K5P 7)), omegaK5_int 7 - 3} : Set (𝓞 (K5P 7))) :=
  PramFiveKD_span (p := 7)

/-- Витрина 5-разветвления: 5·𝓞 = 𝔭₅². -/
example : ramified_five_ideal_form (p := 7) := ramified_five_ideal_form_closed (p := 7)

/-- Витрина p-разветвления (p = 7): r = (7+1)/2 = 4. -/
example : rootP 7 = 4 := by norm_num [rootP]

/-- Витрина p-разветвления: 𝔭₇ = (7, ω−4). -/
example : ((PramPKD (p := 7) : OverQ 7 7) : Ideal (𝓞 (K5P 7))) =
    Ideal.span ({(7 : 𝓞 (K5P 7)), omegaK5_int 7 - (4 : 𝓞 (K5P 7))} :
      Set (𝓞 (K5P 7))) := by
  have h := PramPKD_span (p := 7)
  rw [show ((rootP 7 : ℤ) : 𝓞 (K5P 7)) = (4 : 𝓞 (K5P 7)) by norm_num [rootP]] at h
  exact h

/-- Витрина p-разветвления: 7·𝓞 = 𝔭₇². -/
example : ramified_p_ideal_form (p := 7) := ramified_p_ideal_form_closed (p := 7)

/-- Витрина заземления: ground_goal_ramified_five(7) закрыта. -/
example : ground_goal_ramified_five (p := 7) := ground_ramified_five_closed (p := 7)

/-- Витрина заземления: ground_goal_ramified_p(7) закрыта. -/
example : ground_goal_ramified_p (p := 7) := ground_ramified_p_closed (p := 7)

/-- Витрина заземления: ground_goal_split(7, 3) закрыта (χ = 1). -/
example : ground_goal_split (p := 7) 3 := ground_split_closed (p := 7) 3

/-- Витрина классификации: нормы простых над (3) при p = 7 — q или q². -/
example (P : OverQ 7 3) :
    Ideal.absNorm ((P : OverQ 7 3) : Ideal (𝓞 (K5P 7))) = 3 ∨
      Ideal.absNorm ((P : OverQ 7 3) : Ideal (𝓞 (K5P 7))) = 3 ^ 2 :=
  primesOver_norm_dichotomy (p := 7) (q := 3) (by norm_num) (by norm_num) P

/-- Витрина целей следующего файла: next_file_goals(7) разворачивается в конъюнкцию. -/
example : next_file_goals (p := 7) ↔
    (basis_close_goal_obasis (p := 7) ∧ basis_close_goal_discr (p := 7)) :=
  Iff.rfl

end Showcases

end K5pKD
