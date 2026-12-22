#!/usr/bin/env python3
"""_gen_ci7.py — генератор coeff_identity7.lean (K7) из coeff_identity23_final.lean (K23).

Трансляция K23 -> K7 (метод M3G: 11 -> 23 -> 7), плюс:
  * пролог S0: pZ7/minpolyZ_omega7/exponent_omega7_one + общие хелперы (для K7);
  * PowerCoeff7: UFD-счётные инструменты для (𝓞 K7) (порт из analytic_coeff23);
  * §1r: разветвлённый q = 7 разбор (аналог q = 23 в analytic_coeff23 §5);
  * §4: coeffIdentityK7/_conv/iff + zetaK7_unconditional (общая сборка AnalyticFactor).
"""
import re

ATH = 'ath/lean/'

def read(p):
    with open(ATH + p) as f:
        return f.read()

def transform(s, subs):
    for a, b in subs:
        s = s.replace(a, b)
    return s

# ---------- 1. главный источник: coeff_identity23_final.lean ----------
src = read('coeff_identity23_final.lean')

# обрезать шапку (до noncomputable section) и хвост (от zetaK23_unconditional до конца)
i_head = src.index('noncomputable section')
j_tail = src.index('theorem zetaK23_unconditional')
src = src[i_head:j_tail]

subs = [
    ('open AnalyticFactor AnalyticCoeff23 WitnessP23', 'open AnalyticFactor WitnessP7'),
    ('namespace CoeffIdentity23Final', 'namespace CoeffIdentity7'),
    ('localPowerCoeffGoal_K23_twentythree', 'localPowerCoeffGoal_K7_seven'),
    ('chiNat23_two', 'chiNat7_two'),
    ('chiNat23_mul', 'chiNat7_mul'),
    ('divisorSumChiNat23_one', 'divisorSumChiNat7_one'),
    ('AnalyticCoeff23.PowerCoeff23.', 'PowerCoeff7.'),
    ('AnalyticCoeff23.', ''),
    ('coeffIdentityK23', 'coeffIdentityK7'),
    ('WitnessP23', 'WitnessP7'),
    ('omega23_int', 'omega_int'),
    ('omega23', 'omega'),
    ('pZ23', 'pZ7'),
    ('f23', 'f7'),
    ('K23', 'K7'),
    ('twentythree', 'seven'),
    ('legendreSym_23', 'legendreSym_7'),
    ('chiNat 23', 'chiNat 7'),
    ('six_num', 'two_num'),
    ('sq_eq_sub_six', 'sq_eq_sub_two'),
    ('(x - 6)', '(x - 2)'),
    ('hq23', 'hq7'),
    ('χ₂₃', 'χ₇'),
]
src = transform(src, subs)
src = re.sub(r'\b23\b', '7', src)
src = re.sub(r'\(6 : ', '(2 : ', src)
# специальные правки ПОСЛЕ числовой замены (иначе 23->7 съедает 23/2 = 11):
src = src.replace('(7 : ℕ) / 2 = 11', '(7 : ℕ) / 2 = 3')
src = src.replace('11 * (p / 2)', '3 * (p / 2)')
src = src.replace('(p / 2) + 11 * (p / 2) = 12 * (p / 2)', '(p / 2) + 3 * (p / 2) = 4 * (p / 2)')
src = src.replace('(p / 2) + 3 * (p / 2) = 4 * (p / 2)', '(p / 2) + 3 * (p / 2) = 4 * (p / 2)')
src = src.replace('(m := 12)', '(m := 4)')
src = src.replace('(-1 : ℤ) ^ 12 = 1 := by norm_num', '(-1 : ℤ) ^ 4 = 1 := by norm_num')
src = src.replace('rw [h12]', 'rw [h4]')
src = src.replace('have h12 :', 'have h4 :')

# ---------- 2. PowerCoeff7-ядро из analytic_coeff23.lean ----------
ac = read('analytic_coeff23.lean').split('\n')
def block(a, b):
    return '\n'.join(ac[a - 1:b])
b1 = block(165, 391)   # базовые UFD-хелперы + инерция/разветвление (без namespace/end)
b2 = block(961, 1046)  # cand_pow_ne/absNorm_pow_mul (расщепление)
b3 = block(1687, 2039) # мультипликативность aK (partNorm и пр.; без end)
b4 = block(2042, 2046) # top-level aK_mul алиас (вне namespace)

pc_subs = [
    ('namespace PowerCoeff23', 'namespace PowerCoeff7'),
    ('PowerCoeff23.', 'PowerCoeff7.'),
    ('K23', 'K7'),
    ('omega23_int', 'omega_int'),
    ('χ₂₃', 'χ₇'),
]
b1 = transform(b1, pc_subs)
b2 = transform(b2, pc_subs)
b3 = transform(b3, pc_subs)
b4 = transform(b4, pc_subs)

power_coeff = '''-- =====================================================================
-- §0d. PowerCoeff7: UFD-мультимножественные хелперы для 𝓞 K7 (порт
--      AnalyticCoeff23.PowerCoeff23 из analytic_coeff23.lean; 𝓞 K23 -> 𝓞 K7)
-- =====================================================================

''' + 'namespace PowerCoeff7\n\n' + b1 + '\n' + b2 + '\n' + b3 + '\nend PowerCoeff7\n\n' + b4 + '\n'

# ---------- 3. пролог S0 (мой): pZ7-инфраструктура + хелперы ----------
prolog = '''-- =====================================================================
-- §0b. K7-ИНФРАСТРУКТУРА: pZ7 = X²−X+2 = minpoly ℤ omega_int, exponent = 1
--      (порт analytic_coeff §0 из K11-версии: K7 = WitnessP7.K7)
-- =====================================================================

/-- pZ7 = X²−X+2 : минимальный многочлен omega_int над ℤ -/
abbrev pZ7 : ℤ[X] := X ^ 2 - X + (2 : ℤ[X])

lemma pZ7_natDegree : pZ7.natDegree = 2 := by
  unfold pZ7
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

lemma pZ7_monic : pZ7.Monic := by
  unfold Monic leadingCoeff
  rw [pZ7_natDegree]
  norm_num [pZ7, coeff_X_pow, coeff_X, coeff_C]

lemma pZ7_ne_zero : pZ7 ≠ 0 := pZ7_monic.ne_zero

/-- aeval θ pZ7 = 0 в кольце целых -/
lemma aeval_theta_pZ7 : Polynomial.aeval (omega_int : 𝓞 K7) pZ7 = 0 := by
  have hsub : (omega_int : 𝓞 K7) ^ 2 - omega_int + (2 : 𝓞 K7) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega_sq_sub
  simpa [pZ7, Polynomial.aeval_def] using hsub

/-- θ = omega_int цел над ℤ -/
lemma isIntegral_theta7 : IsIntegral ℤ (omega_int : 𝓞 K7) := by
  exact ⟨pZ7, pZ7_monic, aeval_theta_pZ7⟩

/-- minpoly ℤ omega_int = pZ7 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega7 : minpoly ℤ (omega_int : 𝓞 K7) = pZ7 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K7) ℚ K7
    (s := omega_int) isIntegral_theta7
  have hmap : (minpoly ℤ (omega_int : 𝓞 K7)).map (algebraMap ℤ ℚ) = f7 := by
    simpa [minpoly_omega] using hfl.symm
  have hpZmap : pZ7.map (algebraMap ℤ ℚ) = f7 := by
    simp [pZ7, f7]
  have hmapeq : (minpoly ℤ (omega_int : 𝓞 K7)).map (algebraMap ℤ ℚ) =
      pZ7.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega_int : 𝓞 K7)).map (algebraMap ℤ ℚ) = f7 := hmap
      _ = pZ7.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- каст ℤ → ℚ инъективен как кольцо -/
lemma alg_rat_int7 (z : ℤ) : algebraMap ℚ K7 (z : ℚ) = (z : K7) := by
  have hT : (algebraMap ℚ K7).comp (algebraMap ℤ ℚ) = algebraMap ℤ K7 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K7) : K7) = (k : K7) -/
lemma coe_intCast_ringOfIntegers7 (k : ℤ) : ((k : 𝓞 K7) : K7) = (k : K7) := by
  rfl

/-- int_elem k = (k : 𝓞 K7) -/
lemma int_elem_eq_intCast7 (k : ℤ) : int_elem k = (k : 𝓞 K7) := by
  apply Subtype.ext
  change algebraMap ℚ K7 (k : ℚ) = ((k : 𝓞 K7) : K7)
  rw [coe_intCast_ringOfIntegers7]
  exact alg_rat_int7 k

/-- представление целого в 𝓞-терминах: x0 = int_elem a + int_elem b · omega_int -/
lemma integral_basis7_internal (x0 : 𝓞 K7) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega_int := by
  rcases integral_basis x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K7) = (int_elem a : K7) + (int_elem b : K7) * omega
  rw [hx]
  simp

/-- ℤ[omega_int] = ⊤ -/
lemma adjoinZ_top_theta7 : Algebra.adjoin ℤ ({omega_int} : Set (𝓞 K7)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis7_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K7) := Algebra.adjoin ℤ ({omega_int} : Set (𝓞 K7))
  have hSt : omega_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega_int)
  have hScalar (k : ℤ) : (k : 𝓞 K7) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast7 a, int_elem_eq_intCast7 b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω7 = 1 (𝓞 K7 = ℤ[omega_int]: (1, ω) — ℤ-базис, WitnessP7) -/
lemma exponent_omega7_one : RingOfIntegers.exponent (omega_int : 𝓞 K7) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega_int)).mpr adjoinZ_top_theta7

-- =====================================================================
-- §0c. Общие вспомогательные леммы для 𝓞 K7 (подсчёт, классификация)
-- =====================================================================

/-- идеал нормы q (q простое) прост -/
lemma isPrime_of_absNorm_prime (I : Ideal (𝓞 K7)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) : I.IsPrime := by
  refine Ideal.isPrime_of_irreducible_absNorm (I := I) ?_
  rw [hI]
  exact hq

/-- идеал нормы q (q простое) лежит над (q) -/
lemma mem_primesOver_of_absNorm_prime (I : Ideal (𝓞 K7)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) :
    I ∈ (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K7) := by
  refine ⟨isPrime_of_absNorm_prime I hq hI, ?_⟩
  have hqprime : (Ideal.absNorm I).Prime := by rwa [hI]
  have hspan : Ideal.span ({(Ideal.absNorm I : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K7)) :=
    Ideal.span_singleton_absNorm hqprime
  refine ⟨?_⟩
  change Ideal.span ({(q : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K7))
  simpa [hI] using hspan

/-- Nat.card α = 2, если α имеет ровно два различных элемента, покрывающих всё. -/
lemma card_two_of_pair {α : Type*} {x y : α} (hxy : x ≠ y) (hcover : ∀ z : α, z = x ∨ z = y) :
    Nat.card α = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨x, y, hxy, ?_⟩
  ext z
  simp [hcover z]

/-- Nat.card α = 1, если α имеет единственный элемент. -/
lemma card_one_of_unique {α : Type*} {x : α} (hcover : ∀ y : α, y = x) :
    Nat.card α = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨x, hcover⟩

/-- Nat.card пустого типа = 0. -/
lemma natCard_eq_zero_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 := by
  letI : Fintype α := ⟨∅, by intro a; exact False.elim (h.false a)⟩
  rw [Nat.card_eq_fintype_card]
  rfl

/-- произведение линейных факторов: (X−Ca)(X−Cb) = X² − C(a+b)X + C(ab). -/
lemma mul_X_sub_C_X_sub_C {F : Type*} [Field F] (a b : F) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- IsPrime-свидетель для простого идеала над q из KD-классификации -/
lemma isPrime_of_primesOver {q : ℕ} (Q : (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K7)) :
    (Q : Ideal (𝓞 K7)).IsPrime := Q.2.1

'''

# ---------- 4. §1r: разветвлённый q = 7 (мой; аналог analytic_coeff23 §5 q23) ----------
ramified = '''-- =====================================================================
-- §1r. РАЗВЕТВЛЁННЫЙ q = 7: X²−X+2 mod 7 = (X−4)² → один простой над (7),
--      инерция 1: ровно один идеал нормы 7^k (P7KD^k): a_{7^k} = 1.
--      (7 | discr K7 = −7: 7 разветвлён в K7; аналог q = 23 в analytic_coeff23 §5)
-- =====================================================================

/-- q7a = X−4 ∈ (ZMod 7)[X] -/
abbrev q7a : (ZMod 7)[X] := X - C (4 : ZMod 7)

lemma q7a_natDegree : q7a.natDegree = 1 := by
  rw [q7a]
  exact Polynomial.natDegree_X_sub_C (4 : ZMod 7)

lemma q7a_monic : q7a.Monic := by
  rw [q7a]
  exact Polynomial.monic_X_sub_C (4 : ZMod 7)

lemma q7a_ne_zero : q7a ≠ 0 := q7a_monic.ne_zero

lemma q7a_irreducible : Irreducible (q7a : (ZMod 7)[X]) := by
  rw [q7a]
  exact Polynomial.irreducible_X_sub_C (4 : ZMod 7)

/-- (2 : (ZMod 7)[X]) = C 2 (как нат-каст) -/
lemma c7eq_cast : (C (2 : ZMod 7) : (ZMod 7)[X]) = (2 : (ZMod 7)[X]) := by
  rw [show (2 : ZMod 7) = ((2 : ℕ) : ZMod 7) by norm_num]
  rw [show (2 : (ZMod 7)[X]) = ((2 : ℕ) : (ZMod 7)[X]) by norm_num]
  exact Polynomial.C_eq_natCast (R := ZMod 7) (n := 2)

/-- pZ7 mod 7 = (X−4)² (4 — двойной корень: 2·4−1 = 7 ≡ 0, f7(4) = 14 ≡ 0) -/
lemma pZ7_mod7 : map (Int.castRingHom (ZMod 7)) pZ7 = q7a * q7a := by
  have hsum : (4 + 4 : ZMod 7) = 1 := by decide
  have hprod : (4 * 4 : ZMod 7) = 2 := by decide
  calc
    map (Int.castRingHom (ZMod 7)) pZ7
        = (X ^ 2 - X + (2 : (ZMod 7)[X])) := by
            simp [pZ7]
    _ = X ^ 2 - X + C (2 : ZMod 7) := by
            exact congrArg (fun t : (ZMod 7)[X] => X ^ 2 - X + t) c7eq_cast.symm
    _ = X ^ 2 - C (1 : ZMod 7) * X + C (2 : ZMod 7) := by
            simp
    _ = X ^ 2 - C (4 + 4 : ZMod 7) * X + C ((4 * 4 : ZMod 7)) := by
            rw [← hsum, ← hprod]
    _ = q7a * q7a := by
            rw [q7a]
            exact (mul_X_sub_C_X_sub_C (4 : ZMod 7) (4 : ZMod 7)).symm

/-- q7a ∈ monicFactorsMod ω7 7 -/
lemma q7a_mem_monicFactors : q7a ∈ RingOfIntegers.monicFactorsMod (omega_int : 𝓞 K7) 7 := by
  change q7a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset
  rw [minpolyZ_omega7]
  rw [pZ7_mod7]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q7a_ne_zero q7a_ne_zero)]
  exact ⟨q7a_irreducible, q7a_monic, ⟨q7a, rfl⟩⟩

/-- простой идеал над (7) (Kummer–Dedekind; единственный, разветвлённый) -/
def P7KD : (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K7) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7) (θ := omega_int) (p := 7) exponent_omega7_one).symm
    ⟨q7a, q7a_mem_monicFactors⟩

private lemma q7_classify {Q : (ZMod 7)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega_int : 𝓞 K7)))).toFinset) :
    Q = q7a := by
  rw [minpolyZ_omega7, pZ7_mod7] at hQ
  rcases monic_irred_mem_dvd (F := ZMod 7) (A := q7a) (B := q7a) hQ
    q7a_ne_zero q7a_ne_zero q7a_irreducible q7a_irreducible q7a_monic q7a_monic with
    h | h
  · exact h
  · exact h

/-- классификация: любой простой над (7) равен P7KD -/
lemma primesOver_seven_eq (P : Ideal (𝓞 K7))
    (hP : P ∈ (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K7)) :
    P = (P7KD : Ideal (𝓞 K7)) := by
  let S : Type := (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K7)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K7)
    (θ := omega_int) (p := 7) exponent_omega7_one
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q7a := q7_classify hQm
  have hsub : P' = P7KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q7a, q7a_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P7KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K7))) hsub

/-- инерция P7KD равна 1 (степень q7a) -/
lemma P7KD_inertia : ((P7KD : Ideal (𝓞 K7)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K7) (θ := omega_int) (p := 7) exponent_omega7_one (Q := q7a) q7a_mem_monicFactors
  rw [q7a_natDegree] at h'
  simpa [P7KD] using h'

/-- absNorm P7KD = 7 -/
lemma P7KD_norm : Ideal.absNorm (P7KD : Ideal (𝓞 K7)) = 7 := by
  rw [← Ideal.pow_inertiaDeg (p := 7) (P := (P7KD : Ideal (𝓞 K7)))]
  rw [P7KD_inertia]
  norm_num

/-- a_{7^k}(K7) = 1 для всех k: 7 разветвлено, N(P7KD) = 7. -/
theorem aK_K7_seven_pow (k : ℕ) : aK K7 (7 ^ k) = 1 :=
  aK_ramified_pow (q := 7) (P := (P7KD : Ideal (𝓞 K7))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 7: zetaCoeff K7 (7^k) = 1. -/
theorem zetaCoeff_K7_seven_pow (k : ℕ) : zetaCoeff K7 (7 ^ k) = (1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K7_seven_pow k]
  norm_num

/-- χ₇(7) = 0 (7 ≡ 0 mod 7; χ обнуляется на нуле). -/
lemma chiNat7_seven : chiNat 7 7 = (0 : ℂ) := by
  unfold chiNat
  rw [AnalyticL.chi_p_apply]
  have h0 : ((7 : ℕ) : ZMod 7) = 0 := by decide
  rw [h0]
  simp

/-- критерий Эйлера: (a/7) = +1, если a^3 ≡ 1 (mod 7), a ≠ 0. -/
lemma legendreSym_7_one_of_pow {a : ℕ} (ha : (a : ZMod 7) ≠ 0)
    (hpow : (a : ZMod 7) ^ 3 = (1 : ZMod 7)) : legendreSym 7 (a : ℤ) = 1 := by
  have hc : ((legendreSym 7 (a : ℤ) : ℤ) : ZMod 7) = (a : ZMod 7) ^ (7 / 2) :=
    legendreSym.eq_pow (p := 7) (a := (a : ℤ))
  rw [show 7 / 2 = 3 by norm_num, hpow] at hc
  rcases legendreSym.eq_one_or_neg_one (p := 7) (a := (a : ℤ)) ha with h1 | hm1
  · exact h1
  · rw [hm1] at hc
    norm_num at hc
    exact False.elim ((by decide : (1 : ZMod 7) ≠ (-1 : ZMod 7)) hc.symm)

/-- (2/7) = +1: 2^3 = 8 ≡ 1 (mod 7) — 2 вычет (3² = 9 ≡ 2; 2 расщепляется в K7). -/
lemma legendreSym_7_two : legendreSym 7 (2 : ℤ) = 1 :=
  legendreSym_7_one_of_pow (a := 2) (by decide) (by decide)

/-- χ₇(2) = +1 (2 расщепляется в K7: χ₇(2) = (2/7) = 1). -/
lemma chiNat7_two : chiNat 7 2 = (1 : ℂ) := by
  calc
    chiNat 7 2 = (legendreSym 7 ((2 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 7) (a := 2)
    _ = (1 : ℂ) := by
      norm_num [legendreSym_7_two]

/-- у f7 mod 2 есть корень x = 0 (0²−0+2 = 2 = 0 в F₂): χ₇(2) = 1. -/
lemma root_mod_two : ∃ x : ZMod 2, x ^ 2 - x + (2 : ZMod 2) = 0 := by
  exact ⟨0, by decide⟩

/-- W-D2 для q = 7 (разветвлено, χ₇(7) = 0): a_{7^k} = Σ_{i=0}^k 0^i = 1. -/
theorem localPowerCoeffGoal_K7_seven : Nat.Prime 7 → ∀ k : ℕ,
    zetaCoeff K7 (7 ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 7 7) ^ i := by
  intro hq k
  rw [zetaCoeff_K7_seven_pow]
  rw [chiNat7_seven]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp

'''

# ---------- 5. сборка ----------
marker_s1 = '-- §1. KD-КЛАССИФИКАЦИЯ'
idx_s1 = src.index(marker_s1)
marker_s2 = '-- §2. ПРОСТЫЕ СТЕПЕНИ'
idx_s2 = src.index(marker_s2)

head = '''import coeff_identity_final
import witness_p7
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# coeff_identity7.lean — ФИНАЛЬНАЯ СБОРКА coefficient identity для K7
(namespace `CoeffIdentity7`; машина res-K7c; mathlib @5aedf732; метод M3G:
повтор coeff_identity_final.lean (K11) / coeff_identity23_final.lean (K23))

ЦЕЛЬ (закрывается в конце файла):
  `theorem coeffIdentityK7_proved : coeffIdentityK7`
т.е. для ВСЕХ n ≠ 0: a_n(K7) = Σ_{d | n} χ₇(d)  (a_n — число целых идеалов
нормы n в 𝓞 K7; χ₇ = квадратичный характер mod 7: χ₇(q) = (q/7) для q ≠ 7,
χ₇(7) = 0). Поле K7 = WitnessP7.K7 = ℚ[X]/(X²−X+2) ≅ ℚ(√−7), ω7 = (1+√−7)/2,
f7 = X²−X+2, discr K7 = −7 (WitnessP7.discr_neg_seven); classNumber K7 = 1
(WitnessP7.witness7_classNumber_one).

Отличия от K23 (что меняется):
  * константа полинома 6 → 2 (f7 = X²−X+2);
  * простое 23 → 7; дискриминант −23 → −7;
  * разветвлённый корень 12 → 4 (mod 7: X²−X+2 = (X−4)²);
  * (7/2) = 3 (вместо (23/2) = 11) в квадратичной взаимности
    (−7/p) = χ₄(p)·(−1)^{3·(p/2)}·(p/7), и χ₄(p)·(−1)^{3(p/2)} = 1 (4 чётно);
  * q = 2 расщепляется в K7 (χ₇(2) = (2/7) = +1: 2 = 3² mod 7), как в K23,
    в отличие от K11 (где 2 инертен);
  * q = 7 разветвлён (единственный простой P7KD = (7, ω−4), N = 7): a_{7^k} = 1.

Структура (зеркало coeff_identity23_final.lean, адаптировано под K7):
  §0.  КВАДРАТИЧНО-ВЗАИМНОСТНЫЙ МОСТ для произвольного простого p:
       корень f7 = X²−X+2 mod p ⟺ (p/7) = 1 (p ≠ 2,7): (2x−1)² = 4(x²−x)+1 = −7;
  §0b. K7-инфраструктура: minpoly ℤ ω7 = X²−X+2, exponent = 1 (𝓞 K7 = ℤ[ω7]);
  §0c. общие хелперы (isPrime/mem_primesOver/card-счёт) для 𝓞 K7;
  §0d. PowerCoeff7: UFD-мультимножественные инструменты для 𝓞 K7 (порт
       AnalyticCoeff23.PowerCoeff23: инерция/разветвление/расщепление/мультипликативность);
  §1.  KD-КЛАССИФИКАЦИЯ для ПРОИЗВОЛЬНОГО простого p (Kummer–Dedekind для
       K7/θ = omega_int): инерция (один P нормы p²: a_{p^k} = (1+(−1)^k)/2,
       a_p = 0), расщепление (корень x, p ≠ 7: ровно два P⁺/P⁻ нормы p:
       a_{p^k} = k+1; корень x = 1−x лишь при p = 7 — разветвление);
  §1r. РАЗВЕТВЛЁННЫЙ q = 7: P7KD = (X−4)-идеал, N(P7KD) = 7, a_{7^k} = 1;
  §2.  ПРОСТЫЕ СТЕПЕНИ для ЛЮБОГО простого q: zetaCoeff K7 (q^k) = Σ_{i=0}^k χ₇(q)^i
       (q = 7: разветвлено, χ = 0; χ(q) = 1: расщепление (q = 2 — прямо: χ₇(2) = 1;
       q ≠ 2 — QR-мост); χ(q) = −1: инерция (q ≠ 2 автоматически, т.к. (2/7) = 1));
  §3.  СБОРКА: индукция по n (мультипликативность a_n: PowerCoeff7.aK_mul_of_coprime;
       сумма по делителям χ₇ мультипликативна: χ₇ — гомоморфизм);
  §4.  ИТОГ: coeffIdentityK7_proved : coeffIdentityK7 и (безусловно)
       ζ_K7(s) = ζ(s)·L(s,χ₇) при Re s > 1 (общая сборка
       `AnalyticFactor.dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`,
       p = 7, K = K7).

0 sorry/axiom/admit/unsafe; компиляция: LEAN_PATH=... lake env lean -R .
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

'''

tail = '''
-- =====================================================================
-- §4. ИТОГ-ТЕОРЕМЫ: ζ_K7 = ζ·L(χ₇) (Re s > 1) БЕЗУСЛОВНО из coeffIdentityK7_proved
-- =====================================================================

/-- ζ_K7 = ζ·L(χ₇) на Re s > 1 БЕЗУСЛОВНО (сборка коэффициентного тождества:
общая теорема `dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff`,
инстанцированная p = 7, K = K7 — аналог zetaK23_unconditional в coeff_identity23_final). -/
theorem zetaK7_unconditional {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K7 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 7) s := by
  exact dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff (p := 7) (K := K7)
    (fun {n} hn => (coeffIdentityK7_iff_conv.mp coeffIdentityK7_proved) hn) hs

/-- L(1,χ₇) = π/√7 и residue ζ_K7 = π/√7: residue K7 = π/√7 БЕЗУСЛОВНО доказан
в analytic_special7 (LEAN_STATUS.md); сборка L(1,χ₇) из zetaK7_unconditional
через specialValue-of-factorization-мост для 7 — за M3G. -/

end CoeffIdentity7
'''

# coeffIdentityK7 def'ы вставляются ПЕРЕД теоремой coeffIdentityK7_proved:
tail_defs = '''
-- (def coeffIdentityK7/_conv/iff объявлены здесь, перед теоремой-целью: §4-финал)

/-- КОЭФФИЦИЕНТНАЯ ЛЕММА (цель W-D2/E-A для K7): a_n(ζ_K7) = Σ_{d | n} χ₇(d)
для n ≠ 0 (χ₇ = chiNat 7: χ₇(q) = (q/7) для q ≠ 7, χ₇(7) = 0). -/
def coeffIdentityK7 : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K7 n = ∑ d ∈ n.divisors, chiNat 7 d

/-- вариант в форме свёртки Дирихле (равносилен `coeffIdentityK7`). -/
def coeffIdentityK7_conv : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K7 n = dirichletConv 7 n

/-- равносильность двух формулировок коэффициентной леммы
(`dirichletConv_eq_divisorSum`: свёртка 1⍟χ — в точности сумма по делителям). -/
lemma coeffIdentityK7_iff_conv : coeffIdentityK7 ↔ coeffIdentityK7_conv := by
  unfold coeffIdentityK7 coeffIdentityK7_conv
  constructor
  · intro h n hn
    rw [dirichletConv_eq_divisorSum (p := 7) n]
    exact h hn
  · intro h n hn
    rw [← dirichletConv_eq_divisorSum (p := 7) n]
    exact h hn

'''

# порядок: head + [QR §0 + namespace] + S0/S0c/S0d(PowerCoeff7) + §1 KD + §1r + §2/§3 + tail
part1 = src[:idx_s1]                                  # header-файла + §0 QR (и namespace/opens)
part2 = src[idx_s1:idx_s2]                            # §1 KD (+ §1b, §1c)
part3 = src[idx_s2:]                                  # §2 + §3 (+ private coeffIdentity_ind)
idx_proved = part3.index('theorem coeffIdentityK7_proved')
part3 = part3[:idx_proved] + tail_defs + part3[idx_proved:]

final = head + part1 + prolog + power_coeff + part2 + ramified + part3 + tail

with open(ATH + 'coeff_identity7.lean', 'w') as f:
    f.write(final)

print('OK lines:', final.count(chr(10)))
# быстрая проверка остатков K23/6/23
import sys
for bad in ['K23', 'omega23', 'pZ23', 'f23', 'chiNat 23', 'CoeffIdentity23', 'AnalyticCoeff23', '(6 :', '23']:
    n = final.count(bad)
    if n:
        print('REMAIN', repr(bad), n)
