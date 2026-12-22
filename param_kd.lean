import param_ground
import param_qr
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Tactic

/-!
# param_kd.lean — ПАРАМЕТРИЧЕСКАЯ Kummer–Dedekind КЛАССИФИКАЦИЯ для K_p
(namespace `ParamKD`; импорты: param_ground + param_qr; mathlib @5aedf732)

Для ПРОСТОГО p ≡ 3 (mod 4), K_p = ℚ(ω_p), ω_p² = ω_p − c_p, c_p = (p+1)/4,
f_p = X²−X+c_p (discr 1−4c_p = −p). Параметрическое заземление — в param_ground
(`ParamGround`: ω_p цел, спуск координат, def-цели ground_goal_*); QR-мост
«корень f_p mod q ⟺ (q/p) = 1» — в param_qr (`ParamQR.root_iff_qr` и др.).

ЗДЕСЬ (0 sorry/axiom/admit/unsafe):
  §1. ЗАЗЕМЛЕНИЕ KD-БАЗЫ: (1, ω_p) ℤ-порождает 𝓞 K_p (спуск param_ground)
      ⟹ `adjoin_top_theta` (закрывает `ParamGround.ground_goal_ringOfIntegers`)
      ⟹ exponent(ω_p) = 1 (для ЛЮБОГО простого q: ¬ q ∣ exponent — условие
      применимости KD-биекции) и minpoly ℤ ω_p = fZ p.
  §2. ФОРМА НОРМЫ: `norm_form_closed` — замыкает `ParamGround.norm_form_goal`:
      (a + b·ω_p)·σ(a + b·ω_p) = a² + a·b + c_p·b²  (σ: ω ↦ 1−ω).
  §3. ДВОЙНОЙ КОРЕНЬ mod p: f_p mod p = (X − r)², r = (p+1)/2 в ZMod p
      (2r = 1, r² = c_p) — `double_root_mod_p`.
  §4. KD-КЛАССИФИКАЦИЯ (q — ЛЮБОЕ простое; K = KP p, θ = omegaP_int p,
      minpoly ℤ θ = fZ p; exponent = 1):
      * расщепление (корень x, q ≠ p): РОВНО два простых идеала над (q):
        P⁺ (фактор X−x) и P⁻ (фактор X−(1−x)); инерция 1, норма q, P⁺ ≠ P⁻;
      * инерция (корней нет): fZmod q неприводим, РОВНО один простой идеал
        над (q): инерция 2, норма q²;
      * разветвление q = p: fZmod p = (X−r)² ⟹ РОВНО один простой идеал над (p).
  §5. QR-СВОДКА: root ⟺ (q/p)=1, (q/p)=−1 ⟺ нет корней (переформулировки
      `ParamQR.split_iff_qr`/`ParamQR.inert_iff_qr` в обозначениях fZmod).
  §6. IDEAL-ЦЕЛИ РАЗЛОЖЕНИЙ: точные Prop-формулировки (def-goal)
      `split_ideal_form` / `inert_ideal_form` / `ramified_ideal_form`
      (q·𝓞 = 𝔭₁𝔭₂ / q·𝓞 = 𝔭 / p·𝓞 = 𝔭²), НЕ закрытые: для их доказательства
      нужна механика |𝓞/q𝓞| = q^{[K:ℚ]} (rank-2 ℤ-структуры 𝓞 K_p как
      свободного модуля: эквивалент `Module.finrank ℤ (𝓞 K_p) = 2`, которого
      нет в параметрической форме, т.к. ℤ-базис (1, ω_p) — def-цель
      `ParamGround.ground_goal_obasis`) — см. doc к §6.

Компиляция (cwd = ath/lean; сначала -o param_qr.olean, param_ground.olean):
  LEAN_PATH=ath/lean lake env lean -R . param_kd.lean
-/

set_option maxHeartbeats 800000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial ParamGround

namespace ParamKD

section defs

variable {p : ℕ}

/-- f_p = X²−X+c_p как многочлен над ZMod q (mod-редукция fZ p) -/
def fZmod (p q : ℕ) : (ZMod q)[X] :=
  X ^ 2 - X + C (cP p : ZMod q)

/-- двойной корень f_p mod p: r = (p+1)/2 (2r = 1, r² = c_p в ZMod p) -/
def doubleRoot (p : ℕ) : ℕ := (p + 1) / 2

end defs

section ground_base

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ((k : 𝓞 K_p) : K_p) = (k : K_p) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 (KP p)) : KP p) = (k : KP p) := by
  rfl

/-- alg_rat(k) = (k : K_p): ℚ-вложение целого k -/
lemma alg_rat_int (k : ℤ) : algebraMap ℚ (KP p) (k : ℚ) = (k : KP p) := by
  norm_num

/-- ParamGround.int_elem p k = (k : 𝓞 (KP p)) -/
lemma int_elem_eq_intCast (k : ℤ) : ParamGround.int_elem p k = (k : 𝓞 (KP p)) := by
  apply Subtype.ext
  change algebraMap ℚ (KP p) (k : ℚ) = ((k : 𝓞 (KP p)) : KP p)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

/-- представление целого в 𝓞-терминах: x0 = (a : 𝓞) + (b : 𝓞)·omegaP_int -/
lemma integral_basis_internal (x0 : 𝓞 (KP p)) : ∃ a b : ℤ,
    x0 = ParamGround.int_elem p a + ParamGround.int_elem p b * omegaP_int p := by
  rcases ParamGround.integral_basis_coord (p := p) x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : KP p) = (ParamGround.int_elem p a : KP p) +
      (ParamGround.int_elem p b : KP p) * omegaP p
  rw [hx]
  simp [alg_rat_int]

/-- ℤ[omegaP_int p] = ⊤ (𝓞 K_p = ℤ[ω_p]; закрывает ground_goal_ringOfIntegers) -/
lemma adjoin_top_theta : Algebra.adjoin ℤ ({omegaP_int p} : Set (𝓞 (KP p))) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 (KP p)) := Algebra.adjoin ℤ ({omegaP_int p} : Set (𝓞 (KP p)))
  have hSt : omegaP_int p ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omegaP_int p)
  have hScalar (k : ℤ) : (k : 𝓞 (KP p)) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- ground_goal_ringOfIntegers закрыт: 𝓞 K_p = ℤ[ω_p] -/
theorem ground_ringOfIntegers_closed : ParamGround.ground_goal_ringOfIntegers (p := p) := by
  exact adjoin_top_theta

/-- exponent(ω_p) = 1 -/
lemma exponent_omegaP_one : RingOfIntegers.exponent (omegaP_int p) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omegaP_int p)).mpr adjoin_top_theta

/-- q ∤ exponent(ω_p) для любого ПРОСТОГО q (применимость KD) -/
lemma exponent_theta_not_dvd {q : ℕ} [Fact q.Prime] :
    ¬ q ∣ RingOfIntegers.exponent (omegaP_int p) := by
  rw [exponent_omegaP_one]
  intro h
  have hq1 : q = 1 := Nat.dvd_one.mp h
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  omega

/-- 𝓞 K_p бесконечно (свободный ℤ-модуль ненулевого ранга) -/
instance instInfinite_ringOfIntegers : Infinite (𝓞 (KP p)) :=
  Module.Free.infinite ℤ (𝓞 (KP p))

/-- map (fZ p) в ℚ = fQ p -/
lemma fZ_map_rat : (fZ p).map (algebraMap ℤ ℚ) = fQ p := by
  simp [fZ, fQ]

/-- map (fZ p) в ZMod q = fZmod p q -/
lemma fZ_map_zmod (q : ℕ) : (fZ p).map (Int.castRingHom (ZMod q)) = fZmod p q := by
  unfold fZ fZmod
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]

/-- aeval θ (fZ p) = 0 в кольце целых -/
lemma aeval_theta_fZ : Polynomial.aeval (omegaP_int p) (fZ p) = 0 := by
  have hsub : (omegaP_int p : 𝓞 (KP p)) ^ 2 - omegaP_int p + (cP p : 𝓞 (KP p)) = 0 := by
    apply Subtype.ext
    change (omegaP p) ^ 2 - omegaP p + (cP p : KP p) = 0
    exact omegaP_sq_sub
  simpa [fZ, Polynomial.aeval_def] using hsub

/-- θ = omegaP_int цел над ℤ (как элемент 𝓞 K_p) -/
lemma theta_isIntegral : IsIntegral ℤ (omegaP_int p) :=
  ⟨fZ p, fZ_monic (Fact.out : p % 4 = 3), aeval_theta_fZ⟩

/-- minpoly ℤ ω_p = fZ p (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_eq_fZ : minpoly ℤ (omegaP_int p) = fZ p := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 (KP p))
    ℚ (KP p) (s := omegaP_int p) theta_isIntegral
  have hmap : (minpoly ℤ (omegaP_int p)).map (algebraMap ℤ ℚ) = fQ p := by
    simpa [ParamGround.minpoly_omegaP (p := p)] using hfl.symm
  have hpZmap : (fZ p).map (algebraMap ℤ ℚ) = fQ p := fZ_map_rat
  have hmapeq : (minpoly ℤ (omegaP_int p)).map (algebraMap ℤ ℚ) =
      (fZ p).map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omegaP_int p)).map (algebraMap ℤ ℚ) = fQ p := hmap
      _ = (fZ p).map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- map minpoly ℤ ω_p = fZmod p q -/
lemma minpoly_map_eq_fZmod (q : ℕ) :
    map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaP_int p)) = fZmod p q := by
  rw [minpolyZ_eq_fZ]
  exact fZ_map_zmod q

end ground_base

-- =====================================================================
-- §2. ФОРМА НОРМЫ: (a + b·ω)·σ(a + b·ω) = a² + ab + c·b²
-- =====================================================================

section norm_form

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- σ(u + v·ω) = u + v·(1−ω) для u = alg a, v = alg b -/
lemma sigma_algebraMap_lin (a b : ℚ) :
    sigmaRing (algebraMap ℚ (KP p) a + algebraMap ℚ (KP p) b * omegaP p) =
      algebraMap ℚ (KP p) a + algebraMap ℚ (KP p) b * (1 - omegaP p) := by
  rw [map_add, sigmaRing_algebraMap, map_mul, sigmaRing_algebraMap, sigmaRing_omegaP]

/-- ЗАКРЫТИЕ norm_form_goal: Norm(a+bω) = a²+ab+c_p b² -/
theorem norm_form_closed : ParamGround.norm_form_goal (p := p) := by
  unfold ParamGround.norm_form_goal
  intro a b
  rw [sigma_algebraMap_lin]
  have hprod : (algebraMap ℚ (KP p) a + algebraMap ℚ (KP p) b * omegaP p) *
      (algebraMap ℚ (KP p) a + algebraMap ℚ (KP p) b * (1 - omegaP p)) =
        algebraMap ℚ (KP p) a ^ 2 + algebraMap ℚ (KP p) a * algebraMap ℚ (KP p) b +
          (algebraMap ℚ (KP p) b ^ 2) * (omegaP p * (1 - omegaP p)) := by
    ring
  rw [hprod, omega_mul_conj]
  have hc : (cP p : KP p) = algebraMap ℚ (KP p) (cP p : ℚ) :=
    (natCast_eq_ratCast (cP p)).symm
  rw [hc]
  rw [← map_pow (algebraMap ℚ (KP p)) a, ← map_mul (algebraMap ℚ (KP p)) a b]
  rw [← map_pow (algebraMap ℚ (KP p)) b]
  rw [mul_comm (algebraMap ℚ (KP p) (b ^ 2))]
  rw [← map_mul (algebraMap ℚ (KP p)) (cP p : ℚ) (b ^ 2)]
  rw [← map_add (algebraMap ℚ (KP p)) (a ^ 2) (a * b)]
  rw [← map_add (algebraMap ℚ (KP p)) (a ^ 2 + a * b)]

end norm_form

-- =====================================================================
-- §3. ДВОЙНОЙ КОРЕНЬ mod p: f_p mod p = (X−r)², r = (p+1)/2
-- =====================================================================

section double_root

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- p ≠ 2 при p ≡ 3 (mod 4) -/
lemma p_ne_two : p ≠ 2 := ParamQR.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)

/-- 2r = 1 в ZMod p (r = (p+1)/2) -/
lemma doubleRoot_two_mul : (2 : ZMod p) * (doubleRoot p : ZMod p) = 1 := by
  have hp3 : p % 4 = 3 := Fact.out
  have hpar : (p + 1) % 2 = 0 := by omega
  have hdvd : 2 ∣ p + 1 := Nat.dvd_iff_mod_eq_zero.mpr hpar
  have hn : 2 * ((p + 1) / 2) = p + 1 := Nat.mul_div_cancel' hdvd
  calc
    (2 : ZMod p) * (doubleRoot p : ZMod p) = (((2 * ((p + 1) / 2) : ℕ)) : ZMod p) := by
      simp [doubleRoot, Nat.cast_mul]
    _ = ((p + 1 : ℕ) : ZMod p) := by rw [hn]
    _ = 1 := by simp

/-- r² = c_p в ZMod p -/
lemma doubleRoot_sq : (doubleRoot p : ZMod p) ^ 2 = (cP p : ZMod p) := by
  let x : ZMod p := doubleRoot p
  have h2x : (2 : ZMod p) * x = 1 := doubleRoot_two_mul
  have h4x : (4 : ZMod p) * x ^ 2 = 1 := by
    calc
      (4 : ZMod p) * x ^ 2 = (2 * x) ^ 2 := by ring
      _ = 1 := by rw [h2x]; norm_num
  have h4c : (4 : ZMod p) * (cP p : ZMod p) = 1 := by
    have hn4 : 4 * cP p = p + 1 := ParamGround.c_mul4_eq (Fact.out : p % 4 = 3)
    calc
      (4 : ZMod p) * (cP p : ZMod p) = (((4 * cP p : ℕ)) : ZMod p) := by
        simp [Nat.cast_mul]
      _ = ((p + 1 : ℕ) : ZMod p) := by rw [hn4]
      _ = 1 := by simp
  have hz : (4 : ZMod p) * (x ^ 2 - (cP p : ZMod p)) = 0 := by
    rw [mul_sub, h4x, h4c]
    norm_num
  have hx : x ^ 2 - (cP p : ZMod p) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (ParamQR.four_ne_zero (p := p) p_ne_two)
  exact sub_eq_zero.mp hx

/-- (X − r)² = f_p mod p: двойной корень (X−r)² = X²−X+c_p -/
lemma fp_sq_double_root :
    (X - C (doubleRoot p : ZMod p)) ^ 2 = fZmod p p := by
  let x : ZMod p := doubleRoot p
  have hsum : x + x = (1 : ZMod p) := by
    calc
      x + x = (2 : ZMod p) * x := by ring
      _ = 1 := doubleRoot_two_mul
  have hprod : x * x = (cP p : ZMod p) := by
    simpa [pow_two] using doubleRoot_sq
  unfold fZmod
  calc
    (X - C x) ^ 2 = (X - C x) * (X - C x) := by rw [pow_two]
    _ = X ^ 2 - (C x + C x) * X + C x * C x := by ring
    _ = X ^ 2 - C (x + x) * X + C (x * x) := by
          rw [← Polynomial.C_add, ← Polynomial.C_mul]
    _ = X ^ 2 - X + C (cP p : ZMod p) := by
          rw [hsum, hprod]; simp

/-- ЗАМЫКАНИЕ ramified-полиномиальной цели: ∃ r, (X−r)² = fZmod p p -/
theorem double_root_mod_p : ∃ r : ZMod p, (X - C r) ^ 2 = fZmod p p :=
  ⟨doubleRoot p, fp_sq_double_root⟩

end double_root

-- =====================================================================
-- §4. KD-КЛАССИФИКАЦИЯ для ЛЮБОГО простого q (K = KP p, θ = omegaP_int p)
-- =====================================================================

section kd

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]

/-- (каст) линейная часть (−X + C c) степени 1 -/
lemma lin_natDegree : (-X + C (cP p : ZMod q) : (ZMod q)[X]).natDegree = 1 := by
  have hlin : (-X + C (cP p : ZMod q) : (ZMod q)[X]) = -(X - C (cP p : ZMod q)) := by ring
  rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

/-- deg fZmod p q = 2 -/
lemma fZmod_natDegree : (fZmod p q).natDegree = 2 := by
  unfold fZmod
  have hdegX2 : (X ^ 2 : (ZMod q)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod q)))
  rw [show (X ^ 2 - X + C (cP p : ZMod q) : (ZMod q)[X]) =
      (X ^ 2 : (ZMod q)[X]) + (-X + C (cP p : ZMod q)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (q := (-X + C (cP p : ZMod q) : (ZMod q)[X]))]
  · exact hdegX2
  · rw [lin_natDegree, hdegX2]
    norm_num

/-- fZmod p q монический -/
lemma fZmod_monic : (fZmod p q).Monic := by
  unfold Monic leadingCoeff
  rw [fZmod_natDegree]
  have hrewrite : fZmod p q = (X ^ 2 : (ZMod q)[X]) + (-X + C (cP p : ZMod q)) := by
    unfold fZmod
    ring
  rw [hrewrite, Polynomial.coeff_add]
  have hX2 : ((X ^ 2 : (ZMod q)[X])).coeff 2 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hX2]
  have hlin0 : (-X + C (cP p : ZMod q) : (ZMod q)[X]).coeff 2 = 0 := by
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lin_natDegree]; norm_num)
  rw [hlin0]
  simp

/-- fZmod p q ≠ 0 -/
lemma fZmod_ne_zero : fZmod p q ≠ 0 := by
  intro h
  have hd : (fZmod p q).natDegree = 0 := by simp [h]
  rw [fZmod_natDegree] at hd
  norm_num at hd

/-- второй корень: x корень ⟹ 1−x корень -/
lemma second_root {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    (1 - x) ^ 2 - (1 - x) + (cP p : ZMod q) = 0 := by
  calc
    (1 - x) ^ 2 - (1 - x) + (cP p : ZMod q) = x ^ 2 - x + (cP p : ZMod q) := by ring
    _ = 0 := hx

/-- x² = x − c из x²−x+c = 0 -/
private lemma sq_eq_sub_c {R : Type*} [Ring R] {x c : R} (hx : x ^ 2 - x + c = 0) :
    x ^ 2 = x - c := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + c = (x ^ 2 - x + c) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- fZmod p q = (X−x)(X−(1−x)) при корне x -/
lemma fZmod_splits {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    fZmod p q = (X - C x) * (X - C (1 - x)) := by
  have hsum : x + (1 - x) = (1 : ZMod q) := by ring
  have hprod : x * (1 - x) = (cP p : ZMod q) := by
    calc
      x * (1 - x) = x - x ^ 2 := by ring
      _ = x - (x - (cP p : ZMod q)) := by rw [sq_eq_sub_c hx]
      _ = (cP p : ZMod q) := by ring
  have hmain : (X - C x) * (X - C (1 - x))
      = (X : (ZMod q)[X]) ^ 2 - X + C (cP p : ZMod q) := by
    calc
      (X - C x) * (X - C (1 - x))
          = X * X - X * C (1 - x) - C x * X + C x * C (1 - x) := by ring
      _ = (X : (ZMod q)[X]) ^ 2 - C (1 - x) * X - C x * X + C (x * (1 - x)) := by
            rw [← pow_two, mul_comm (X : (ZMod q)[X]) (C (1 - x)), ← Polynomial.C_mul]
      _ = (X : (ZMod q)[X]) ^ 2 - (C (1 - x) + C x) * X + C (x * (1 - x)) := by ring
      _ = (X : (ZMod q)[X]) ^ 2 - C ((1 - x) + x) * X + C (x * (1 - x)) := by
            rw [← Polynomial.C_add]
      _ = (X : (ZMod q)[X]) ^ 2 - C (x + (1 - x)) * X + C (x * (1 - x)) := by
            rw [add_comm (1 - x) x]
      _ = (X : (ZMod q)[X]) ^ 2 - X + C (cP p : ZMod q) := by
            rw [hsum, hprod, Polynomial.C_1]
            simp
  unfold fZmod
  exact hmain.symm

/-- x ≠ 1−x при q ≠ p (иначе 2x−1 = 0 ⟹ −p = 0 mod q) -/
lemma root_ne_conj (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 - x + (cP p : ZMod q) = 0) (hxeq : x = 1 - x) : False := by
  have hd : (2 * x - 1) ^ 2 = -(p : ZMod q) := by
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - (cP p : ZMod q)) - 4 * x + 1 := by rw [sq_eq_sub_c hx]
      _ = (1 : ZMod q) - 4 * (cP p : ZMod q) := by ring
      _ = -(p : ZMod q) := ParamQR.cParam_one_sub_neg p q (Fact.out : p % 4 = 3)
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
  have h0 : 0 = -(p : ZMod q) := by
    simpa [hd0] using hd
  have hN : ((-(p : ℤ)) : ZMod q) ≠ 0 :=
    ParamQR.neg_p_ne_zero (p := p) (q := q) (Fact.out : p.Prime) (by exact fun h => hpq h.symm)
  exact hN (by
    calc
      ((-(p : ℤ)) : ZMod q) = -(p : ZMod q) := ParamQR.neg_p_zmod_eq p q
      _ = 0 := h0.symm)

/-- нет корней ⟹ fZmod p q неприводим (deg 2) -/
lemma fZmod_irreducible_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) :
    Irreducible (fZmod p q) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [fZmod_natDegree]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [fZmod] using hx

/-- fZmod p q ∈ monicFactorsMod θ q (нет корней) -/
lemma fZmod_mem_monicFactors_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) :
    fZmod p q ∈ RingOfIntegers.monicFactorsMod (omegaP_int p) q := by
  change fZmod p q ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaP_int p)))).toFinset
  rw [minpoly_map_eq_fZmod q]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (fZmod_ne_zero)]
  exact ⟨fZmod_irreducible_of_no_root hnroot, fZmod_monic, dvd_rfl⟩

/-- (X−Cx) ∈ monicFactorsMod θ q при корне x -/
lemma split_factorA_mem {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omegaP_int p) q := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaP_int p)))).toFinset
  rw [minpoly_map_eq_fZmod q]
  rw [fZmod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (1 - x), rfl⟩⟩

/-- (X−C(1−x)) ∈ monicFactorsMod θ q при корне x -/
lemma split_factorB_mem {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    (X - C (1 - x)) ∈ RingOfIntegers.monicFactorsMod (omegaP_int p) q := by
  change (X - C (1 - x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaP_int p)))).toFinset
  rw [minpoly_map_eq_fZmod q]
  rw [fZmod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (1 - x), Polynomial.monic_X_sub_C (1 - x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- (X−C r) ∈ monicFactorsMod θ p при двойном корне r (q = p) -/
lemma ram_factor_mem (r : ZMod p) (hr : (X - C r) ^ 2 = fZmod p p) :
    (X - C r) ∈ RingOfIntegers.monicFactorsMod (omegaP_int p) p := by
  change (X - C r) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omegaP_int p)))).toFinset
  rw [minpoly_map_eq_fZmod p]
  rw [← hr]
  rw [pow_two]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C r, Polynomial.monic_X_sub_C r, ⟨X - C r, rfl⟩⟩

/-- тип «простой идеал над (q)» -/
abbrev OverQ (p q : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] [Fact q.Prime] : Type :=
  (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 (KP p))

/-- IsPrime-свидетель элемента OverQ -/
lemma isPrime_of_over (Q : OverQ p q) : (Q : Ideal (𝓞 (KP p))).IsPrime := Q.2.1

/-- LiesOver-свидетель элемента OverQ -/
lemma liesOver_of_over (Q : OverQ p q) :
    (Q : Ideal (𝓞 (KP p))).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := Q.2.2

/-- простой идеал над (q) при отсутствии корней (единственный; KD) -/
def PinertKD (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p) (θ := omegaP_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm
      ⟨fZmod p q, fZmod_mem_monicFactors_of_no_root hnroot⟩

/-- первый расщепляющий идеал над (q): фактор X−x -/
def PsplitA {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p) (θ := omegaP_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй расщепляющий идеал над (q): фактор X−(1−x) -/
def PsplitB {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p) (θ := omegaP_int p)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C (1 - x), split_factorB_mem hx⟩

/-- разветвлённый идеал над (p): фактор X−r (r — двойной корень) -/
def PramifiedKD (r : ZMod p) (hr : (X - C r) ^ 2 = fZmod p p) : OverQ p p :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p) (θ := omegaP_int p)
    (p := p) (exponent_theta_not_dvd (q := p))).symm ⟨X - C r, ram_factor_mem r hr⟩

/-- монический неприводимый Q ∈ normalizedFactors A, A неприводим монический ⟹ Q = A -/
private lemma monic_irred_eq_of_mem_normalizedFactors {F : Type} [Field F] [DecidableEq F]
    {A Q : F[X]} (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset)
    (hA : Irreducible A) (hAm : A.Monic) : Q = A := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors A :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F) hA.ne_zero).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  exact Polynomial.eq_of_monic_of_associated hQmon hAm
    (associated_of_dvd_dvd hQdvd (hQirr.dvd_symm hA hQdvd))

/-- монический неприводимый Q | A·B ⟹ Q = A ∨ Q = B -/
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

/-- классификация: монический фактор minpoly mod q (нет корней) равен fZmod p q -/
lemma inert_classify
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaP_int p)))).toFinset) :
    Q = fZmod p q := by
  rw [minpoly_map_eq_fZmod q] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := fZmod p q) hQ
    (fZmod_irreducible_of_no_root hnroot) (fZmod_monic)

/-- классификация: любой простой над (q) равен PinertKD (нет корней) -/
lemma primesOver_inert_eq
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) (P : OverQ p q) :
    P = PinertKD (q := q) hnroot := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p)
    (θ := omegaP_int p) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = fZmod p q := inert_classify hnroot hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨fZmod p q, fZmod_mem_monicFactors_of_no_root hnroot⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PinertKD (q := q) hnroot := rfl

/-- классификация: монический фактор minpoly mod q (корень x) равен X−x или X−(1−x) -/
lemma split_classify {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaP_int p)))).toFinset) :
    Q = X - C x ∨ Q = X - C (1 - x) := by
  rw [minpoly_map_eq_fZmod q] at hQ
  rw [fZmod_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod q) (A := X - C x) (B := X - C (1 - x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (1 - x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (1 - x))

/-- классификация: любой простой над (q) равен PsplitA или PsplitB -/
lemma primesOver_split_eq {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0)
    (P : OverQ p q) :
    P = PsplitA (q := q) hx ∨ P = PsplitB (q := q) hx := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p)
    (θ := omegaP_int p) (p := q) (exponent_theta_not_dvd (q := q))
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

/-- классификация: монический фактор minpoly mod p (двойной корень r) равен X−r -/
lemma ram_classify (r : ZMod p) (hr : (X - C r) ^ 2 = fZmod p p) {Q : (ZMod p)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod p)) (minpoly ℤ (omegaP_int p)))).toFinset) :
    Q = X - C r := by
  rw [minpoly_map_eq_fZmod p] at hQ
  rw [← hr] at hQ
  rw [pow_two] at hQ
  rcases monic_irred_mem_dvd (F := ZMod p) (A := X - C r) (B := X - C r) hQ
    (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero
    (Polynomial.irreducible_X_sub_C r) (Polynomial.irreducible_X_sub_C r)
    (Polynomial.monic_X_sub_C r) (Polynomial.monic_X_sub_C r) with h | h
  · exact h
  · exact h

/-- классификация: любой простой над (p) равен PramifiedKD (двойной корень r) -/
lemma primesOver_ram_eq (r : ZMod p) (hr : (X - C r) ^ 2 = fZmod p p) (P : OverQ p p) :
    P = PramifiedKD r hr := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p)
    (θ := omegaP_int p) (p := p) (exponent_theta_not_dvd (q := p))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = X - C r := ram_classify r hr hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨X - C r, ram_factor_mem r hr⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PramifiedKD r hr := rfl

/-- инерция PinertKD = 2 (степень fZmod p q) -/
lemma PinertKD_inertia
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) :
    (((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (KP p))).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := KP p) (θ := omegaP_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := fZmod p q) (fZmod_mem_monicFactors_of_no_root hnroot)
  rw [fZmod_natDegree] at h'
  simpa [PinertKD] using h'

/-- инерция PsplitA = 1 -/
lemma PsplitA_inertia {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    (((PsplitA hx : OverQ p q) : Ideal (𝓞 (KP p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := KP p) (θ := omegaP_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1 -/
lemma PsplitB_inertia {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    (((PsplitB hx : OverQ p q) : Ideal (𝓞 (KP p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := KP p) (θ := omegaP_int p) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C (1 - x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- инерция PramifiedKD = 1 (степень X−r) -/
lemma PramifiedKD_inertia (r : ZMod p) (hr : (X - C r) ^ 2 = fZmod p p) :
    (((PramifiedKD r hr : OverQ p p) : Ideal (𝓞 (KP p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := KP p) (θ := omegaP_int p) (p := p) (exponent_theta_not_dvd (q := p))
    (Q := X - C r) (ram_factor_mem r hr)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PramifiedKD] using h'

/-- absNorm PinertKD = q² (инертный случай) -/
lemma PinertKD_norm
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) :
    Ideal.absNorm ((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (KP p))) = q ^ 2 := by
  let P : Ideal (𝓞 (KP p)) := (PinertKD hnroot : OverQ p q)
  haveI : P.IsPrime := (PinertKD hnroot : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PinertKD hnroot : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PinertKD_inertia hnroot]

/-- absNorm PsplitA = q -/
lemma PsplitA_norm {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    Ideal.absNorm ((PsplitA hx : OverQ p q) : Ideal (𝓞 (KP p))) = q := by
  let P : Ideal (𝓞 (KP p)) := (PsplitA hx : OverQ p q)
  haveI : P.IsPrime := (PsplitA hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitA hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = q -/
lemma PsplitB_norm {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    Ideal.absNorm ((PsplitB hx : OverQ p q) : Ideal (𝓞 (KP p))) = q := by
  let P : Ideal (𝓞 (KP p)) := (PsplitB hx : OverQ p q)
  haveI : P.IsPrime := (PsplitB hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitB hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitB_inertia hx]
  norm_num

/-- absNorm PramifiedKD = p -/
lemma PramifiedKD_norm (r : ZMod p) (hr : (X - C r) ^ 2 = fZmod p p) :
    Ideal.absNorm ((PramifiedKD r hr : OverQ p p) : Ideal (𝓞 (KP p))) = p := by
  let P : Ideal (𝓞 (KP p)) := (PramifiedKD r hr : OverQ p p)
  haveI : P.IsPrime := (PramifiedKD r hr : OverQ p p).2.1
  haveI : P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := (PramifiedKD r hr : OverQ p p).2.2
  rw [← Ideal.pow_inertiaDeg (p := p) (P := P)]
  rw [PramifiedKD_inertia r hr]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ 1−x при q ≠ p) -/
lemma PsplitA_ne_PsplitB (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    ((PsplitA hx : OverQ p q) : Ideal (𝓞 (KP p))) ≠
      ((PsplitB hx : OverQ p q) : Ideal (𝓞 (KP p))) := by
  intro h
  have hS : (PsplitA (q := q) hx : OverQ p q) = PsplitB (q := q) hx := by
    apply Subtype.ext
    exact h
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p)
    (θ := omegaP_int p) (p := q) (exponent_theta_not_dvd (q := q))
  have hEq : (e (PsplitA hx : OverQ p q)).1 = (e (PsplitB hx : OverQ p q)).1 := by
    exact congrArg (fun x : OverQ p q => (e x).1) hS
  have hfac : (X - C x : (ZMod q)[X]) = X - C (1 - x) := by
    simpa [PsplitA, PsplitB] using hEq
  have hcoeff := congrArg (fun q0 : (ZMod q)[X] => q0.coeff 0) hfac
  have hxeq : x = 1 - x := by
    apply neg_injective
    simpa using hcoeff
  exact (root_ne_conj hpq hx) hxeq

end kd

-- =====================================================================
-- §5. QR-СВОДКА (переформулировки ParamQR в обозначениях fZmod p q)
-- =====================================================================

section qr_summary

variable {p q : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [Fact q.Prime]

/-- корень f_p mod q существует ⟺ χ_p(q) = (q/p) = 1 (q ≠ p, включая q = 2) -/
theorem split_root_iff_qr (hpq : p ≠ q) :
    (∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) ↔ legendreSym p (q : ℤ) = 1 := by
  exact ParamQR.split_iff_qr (p := p) (q := q) (Fact.out : p % 4 = 3) hpq

/-- χ_p(q) = −1 ⟺ корней f_p mod q нет (q ≠ p, включая q = 2) -/
theorem inert_iff_qr (hpq : p ≠ q) :
    legendreSym p (q : ℤ) = -1 ↔ ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0 := by
  exact ParamQR.inert_iff_qr (p := p) (q := q) (Fact.out : p % 4 = 3) hpq

/-- (q/p) = 1 влечёт существование ДВУХ различных простых идеалов над (q) -/
theorem split_two_over_of_root (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    ∃ P₁ P₂ : OverQ p q, P₁ ≠ P₂ := by
  refine ⟨PsplitA (q := q) hx, PsplitB (q := q) hx, ?_⟩
  intro hsub
  apply PsplitA_ne_PsplitB hpq hx
  exact congrArg (fun t : OverQ p q => (t : Ideal (𝓞 (KP p)))) hsub

/-- нет корней ⟹ РОВНО один простой идеал над (q) -/
theorem inert_single_over_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) :
    ∀ P : OverQ p q, P = PinertKD (q := q) hnroot :=
  primesOver_inert_eq hnroot

-- корень f_p mod p (двойной): ровно один простой идеал над (p) —
-- (см. `primesOver_ram_eq` (единственность для любого двойного корня r)
--  и `double_root_mod_p` (существование r) в §4/§3).

end qr_summary

-- =====================================================================
-- §6. IDEAL-ЦЕЛИ РАЗЛОЖЕНИЙ q·𝓞 (def-goal; для закрытия нужна ℤ-ранговая
--      механика |𝓞/q𝓞| = q^2, эквивалентная `ground_goal_obasis`-базису
--      (1, ω_p): свободный ℤ-модуль 𝓞 K_p ранга 2 не выводится в mathlib
--      @5aedf732 из параметрического заземления param_ground)
-- =====================================================================

section ideal_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- def-цель (расщепление, q ≠ p): q·𝓞 = 𝔭₁·𝔭₂ для двух различных простых.
Доказано (выше): корень ⟺ ∃ два различных простых над (q) (инерция 1, норма q).
Осталось: произведение этих двух простых равно q·𝓞 (нужна норма главного
идеала |𝓞/q𝓞| = q^{finrank ℤ (𝓞 K_p)}, finrank = 2 — из (1, ω_p)-базиса). -/
def split_ideal_form (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ 𝔭₁ 𝔭₂ : Ideal (𝓞 (KP p)),
    𝔭₁.IsPrime ∧ 𝔭₂.IsPrime ∧ 𝔭₁ ≠ 𝔭₂ ∧
      (Ideal.span ({((q : ℤ) : 𝓞 (KP p))} : Set (𝓞 (KP p))) : Ideal (𝓞 (KP p))) = 𝔭₁ * 𝔭₂

/-- def-цель (инерция, q ≠ p): q·𝓞 = 𝔭 — простой идеал.
Доказано (выше): нет корней ⟹ ровно один простой 𝔭 над (q), инерция 2, норма q².
Осталось: q·𝓞 = 𝔭 (та же норма-механика). -/
def inert_ideal_form (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (KP p)), 𝔭.IsPrime ∧
    (Ideal.span ({((q : ℤ) : 𝓞 (KP p))} : Set (𝓞 (KP p))) : Ideal (𝓞 (KP p))) = 𝔭

/-- def-цель (разветвление q = p): p·𝓞 = 𝔭².
Доказано (выше): ровно один простой 𝔭 = PramifiedKD (doubleRoot p) над (p),
инерция 1, норма p. Осталось: p·𝓞 = 𝔭² (та же норма-механика). -/
def ramified_ideal_form : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (KP p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (KP p))} : Set (𝓞 (KP p))) : Ideal (𝓞 (KP p))) = 𝔭 ^ 2

-- ramified_goal из param_ground (Prop) синтаксически совпадает с
-- ramified_ideal_form (обе развёрнуты как ∃ 𝔭, IsPrime ∧ span(p) = 𝔭²).

end ideal_goals

end ParamKD
