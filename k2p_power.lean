import k2p_basis_close
import param_power

/-!
# k2p_power.lean — UFD-МЕХАНИКА PowerCoeff и ЛОКАЛЬНЫЕ χ-ФОРМУЛЫ для K2p = ℚ(√−2p)
(namespace `K2pPower`; пятый файл K2p-конвейера; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

ПОРТ `k5p_power.lean` на ФУНДАМЕНТАЛЬНЫЙ дискриминант −8p (K2p = ℚ(√−2p), ω² = −2p,
шаблон T2): счёт идеалов aK(K2p, n) = #{I : absNorm I = n} и локальные
χ_{−8p}-формулы для ζ_{K2p}(s) = ζ(s)·L(s, χ_{−8p}), χ_{−8p} = χ₈·(·/p)
(значения: `K2pGround.chi2p p (a : ℤ) = χ₈(a)·(a/p)`).

МЕХАНИЗМ: общий UFD-слой (`ParamPower.PowerCoeff`: aK_inert_pow_general,
aK_inert_pow_odd_general, aK_split_pow_general, aK_ramified_pow_general,
zetaCoeff_inert_pow_general, aK_mul_of_coprime_general) ПАРАМЕТРИЧЕСКИЙ по
произвольному `[Field K] [NumberField K]`; порт = инстанцирование при K := K2P p.

ВСТРОЕННАЯ KD-КЛАССИФИКАЦИЯ (§3): файл `k2p_kd` в конвейере ещё не выделен,
поэтому KD-факты для K2p доказываются здесь (по образцу k5p_kd §1–§3, но для
БЕЗ-СДВИГОВОГО шаблона f2 = X² + 2p, ω² = −2p; корни x и −x, x² = −2p):
  * заземление KD-базы — из `k2p_basis_close` (𝓞 = ℤ[ω], exponent(ω) = 1);
  * РАЗВЕТВЛЕНИЕ 2 (НОВОЕ vs K5p!): f2 mod 2 = X², двойной корень x = 0
    ⟹ единственный простой 𝔭₂ = PramTwoKD, N(𝔭₂) = 2 (`primesOver_two_eq`);
  * РАЗВЕТВЛЕНИЕ p: f2 mod p = X², двойной корень x = 0
    ⟹ единственный простой 𝔭_p = PramPKD, N(𝔭_p) = p (`primesOver_p_eq`);
  * РАСЩЕПЛЕНИЕ q ∉ {2, p} (корень x): ДВА простых P⁺ (X−x), P⁻ (X+x),
    N = q, P⁺ ≠ P⁻ (`primesOver_split_eq`, `PsplitA_ne_PsplitB`);
  * ИНЕРЦИЯ q ∉ {2, p} (корней нет): один P, инерция 2, N = q²
    (`primesOver_inert_eq`).
Кирпичи §1–2 (aK-механика, «общие формулы простых степеней») — дословный перенос
k5p_power с K5P ↦ K2P; §4 закрывает `local_power_goal_K2p`:
    ∀ q простое, k: zetaCoeff (K2P p) (q^k) = Σ_{i=0}^{k} χ_{−8p}(q)^i,
где локальные значения дают МОСТЫ k2p_qr:
  q = 2      : χ = 0 (chi2p_two), aK = 1   (разветвление 2, §3);
  q = p      : χ = 0 (chi2p_self), aK = 1  (разветвление p, §3);
  корень есть: χ = +1 (root_iff_qr), aK = k+1     (расщепление);
  корней нет : χ = −1 (inert_iff_qr), aK = (1+(−1)^k)/2 (инерция).

ВНИМАНИЕ (грабли): в отличие от K5p ЗДЕСЬ q = 2 разветвлено (2 | −8p), поэтому
χ_{−8p}(2) = 0 и случай q = 2 — НЕ расщепление/инерция, а отдельная ветвь
(аналог ветви 5 в K5p).

§5: цели k2p_identity (`aK_mul_goal_K2p` ЗАКРЫТА; `coeff_identity_goal_K2p` —
остаток: сборка сильной индукцией, перенос §1–3 param_identity с χ_p ↦ chi2p).
§6: витрины p = 7: aK(1..8) = 1, 1, 2, 1, 2, 2, 1, 1 — сверено независимым
перебором идеалов в HNF-базисе 𝓞 = ℤ[ω], ω² = −14 (python, 2026-09-11);
p = 23: aK(3) = 0, aK(9) = 1 (инерция 3), aK(5) = 2 (расщепление 5).

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k2p_power.lean
-/

set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticFactor
open K2pGround

namespace K2pPower

-- =====================================================================
-- §0. ЭЛЕМЕНТАРНЫЕ СУММЫ (χ = 0 / χ = 1 / χ = −1 в локальных формулах)
-- =====================================================================

/-- Σ_{i=0}^{k} 1^i = k+1 (расщепление: χ(q) = 1). -/
lemma sum_one_pow_range (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (1 : ℂ) ^ i) = (k + 1 : ℂ) := by
  simp

/-- Σ_{i=0}^{k} 0^i = 1 (разветвление: χ(q) = 0; 0^0 = 1). -/
lemma sum_zero_pow_range (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (0 : ℂ) ^ i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp

-- =====================================================================
-- §1. aK ДЛЯ K2p: ОПРЕДЕЛЕНИЕ (СЧЁТ ИДЕАЛОВ НОРМЫ n) И БАЗА
-- =====================================================================

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- aK2p p n = число целых идеалов 𝓞(K2p) нормы n (K2p = ℚ(√−2p)):
инстанцирование общего `AnalyticFactor.aK` при K := K2P p. -/
abbrev aK2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (n : ℕ) : ℕ :=
  aK (K2P p) n

/-- aK2p 0 = 1: единственный идеал нормы 0 — нулевой (⊥). -/
lemma aK2p_zero : aK (K2P p) 0 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊥, Ideal.absNorm_bot⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hI)

/-- aK2p 1 = 1: единственный идеал нормы 1 — единичный (⊤). -/
lemma aK2p_one : aK (K2P p) 1 = 1 := by
  unfold aK
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊤, Ideal.absNorm_top⟩, ?_⟩
  rintro ⟨I, hI⟩
  exact Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI)

-- =====================================================================
-- §2. ОБЩИЕ ФОРМУЛЫ ПРОСТЫХ СТЕПЕНЕЙ (инстанцирование ParamPower.PowerCoeff
--     при K := K2P p; данные о q передаются гипотезами, как в param_power)
-- =====================================================================

/-- порт `PowerCoeff.aK_inert_pow_general`: инертное q (единственный простой P
над (q), N(P) = q²) ⟹ aK2p (q^{2j}) = 1 (единственный идеал P^j). -/
theorem aK2p_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K2P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K2P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K2P p) (q ^ (2 * j)) = 1 :=
  ParamPower.PowerCoeff.aK_inert_pow_general (K := K2P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_inert_pow_odd_general`: при инертном q идеалов нормы
q^{2j+1} нет. -/
theorem aK2p_inert_pow_odd {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K2P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K2P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK (K2P p) (q ^ (2 * j + 1)) = 0 :=
  ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K2P p) hq P hPnorm hPcover j

/-- порт `PowerCoeff.aK_split_pow_general`: расщеплённое q (A ≠ B простые над
(q), N(A) = N(B) = q) ⟹ aK2p (q^k) = k+1 (идеалы A^i·B^{k−i}). -/
theorem aK2p_split_pow {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 (K2P p)))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 (K2P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) (k : ℕ) :
    aK (K2P p) (q ^ k) = k + 1 :=
  ParamPower.PowerCoeff.aK_split_pow_general (K := K2P p) hq A B hAnorm hBnorm
    hAB hApr hBpr hcover k

/-- порт `PowerCoeff.aK_ramified_pow_general`: разветвлённое q (единственный
простой P над (q), N(P) = q) ⟹ aK2p (q^k) = 1 (единственный идеал P^k). -/
theorem aK2p_ramified_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K2P p)))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 (K2P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK (K2P p) (q ^ k) = 1 :=
  ParamPower.PowerCoeff.aK_ramified_pow_general (K := K2P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.zetaCoeff_inert_pow_general`: ζ-форма инерции
zetaCoeff (K2P p) (q^k) = (1+(−1)^k)/2. -/
theorem zetaCoeff2p_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 (K2P p)))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (K2P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff (K2P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K2P p) hq P hPnorm hPcover k

/-- порт `PowerCoeff.aK_mul_of_coprime_general`: мультипликативность aK2p по
взаимно простым сомножителям (m, n ≠ 0). -/
theorem aK2p_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    aK (K2P p) (m * n) = aK (K2P p) m * aK (K2P p) n :=
  ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K2P p) hm hn hcop

-- =====================================================================
-- §3. ВСТРОЕННАЯ KD-КЛАССИФИКАЦИЯ ДЛЯ K2p = ℚ(√−2p), ω² = −2p
--     (файл k2p_kd ещё не выделен; объекты PramTwoKD/PramPKD/PinertKD/PsplitA/PsplitB,
--      нормы q/q²/2/p и единственность простых над (q); по образцу k5p_kd §1–§3)
-- =====================================================================

section kd_base

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
variable {q : ℕ} [Fact q.Prime]

/-- f2 mod q = X² + 2p как многочлен над ZMod q. -/
def f2mod (p q : ℕ) : (ZMod q)[X] :=
  X ^ 2 + C (((2 * p : ℕ)) : ZMod q)

/-- (X − C x)·(X − C y) = X² − C (x+y)·X + C (x·y) (любое коммутативное кольцо). -/
lemma X_sub_C_mul_X_sub_C {R : Type*} [CommRing R] (x y : R) :
    (X - C x) * (X - C y) = (X : R[X]) ^ 2 - C (x + y) * X + C (x * y) := by
  calc
    (X - C x) * (X - C y) = X * X - X * C y - C x * X + C x * C y := by ring
    _ = (X : R[X]) ^ 2 - C y * X - C x * X + C (x * y) := by
          rw [← pow_two, mul_comm (X : R[X]) (C y), ← Polynomial.C_mul]
    _ = (X : R[X]) ^ 2 - (C y + C x) * X + C (x * y) := by ring
    _ = (X : R[X]) ^ 2 - C (y + x) * X + C (x * y) := by rw [← Polynomial.C_add]
    _ = (X : R[X]) ^ 2 - C (x + y) * X + C (x * y) := by rw [add_comm y x]

/-- map f2Z в ℚ = f2 (X² + 2p). -/
lemma f2Z_map_rat (p : ℕ) : (f2Z p).map (algebraMap ℤ ℚ) = f2 p := by
  unfold f2Z f2
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 1
  rw [map_natCast, Nat.cast_mul]
  norm_num

/-- map f2Z в (ZMod q)[X] = f2mod p q. -/
lemma f2Z_map_zmod (p q : ℕ) : (f2Z p).map (Int.castRingHom (ZMod q)) = f2mod p q := by
  unfold f2Z f2mod
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 1
  rw [map_natCast]

/-- ω² + (2p : 𝓞) = 0 (Subtype-форма; база KD-классификации). -/
lemma theta_sq_add :
    (omegaK2_int p : 𝓞 (K2P p)) ^ 2 + ((2 * p : ℕ) : 𝓞 (K2P p)) = 0 := by
  apply Subtype.ext
  change (omegaK2 p) ^ 2 + ((2 * p : ℕ) : K2P p) = 0
  exact omegaK2_sq_add_nat p

/-- aeval θ (f2Z p) = 0 в кольце целых. -/
lemma aeval_theta_f2Z : Polynomial.aeval (omegaK2_int p) (f2Z p) = 0 := by
  simpa [f2Z, Polynomial.aeval_def] using theta_sq_add (p := p)

/-- θ = omegaK2_int цел над ℤ. -/
lemma theta_isIntegral : IsIntegral ℤ (omegaK2_int p) :=
  ⟨f2Z p, f2Z_monic p, aeval_theta_f2Z (p := p)⟩

/-- minpoly ℤ ω = f2Z p (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ). -/
lemma minpolyZ_eq_f2Z : minpoly ℤ (omegaK2_int p) = f2Z p := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 (K2P p))
    ℚ (K2P p) (s := omegaK2_int p) (theta_isIntegral (p := p))
  have hmap : (minpoly ℤ (omegaK2_int p)).map (algebraMap ℤ ℚ) = f2 p := by
    simpa [minpoly_omegaK2 (p := p)] using hfl.symm
  have hmapeq : (minpoly ℤ (omegaK2_int p)).map (algebraMap ℤ ℚ) =
      (f2Z p).map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omegaK2_int p)).map (algebraMap ℤ ℚ) = f2 p := hmap
      _ = (f2Z p).map (algebraMap ℤ ℚ) := (f2Z_map_rat p).symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- map minpoly ℤ ω = f2mod p q. -/
lemma minpoly_map_eq_f2mod :
    map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)) = f2mod p q := by
  rw [minpolyZ_eq_f2Z]
  exact f2Z_map_zmod p q

/-- deg f2mod p q = 2. -/
lemma f2mod_natDegree : (f2mod p q).natDegree = 2 := by
  unfold f2mod
  exact Polynomial.natDegree_X_pow_add_C

/-- f2mod p q моничен. -/
lemma f2mod_monic : (f2mod p q).Monic := by
  unfold f2mod
  exact Polynomial.monic_X_pow_add_C (n := 2) (a := (((2 * p : ℕ)) : ZMod q))
    (by norm_num : (2 : ℕ) ≠ 0)

/-- f2mod p q ≠ 0. -/
lemma f2mod_ne_zero : f2mod p q ≠ 0 := by
  intro h
  have hd : (f2mod p q).natDegree = 0 := by simp [h]
  rw [f2mod_natDegree] at hd
  norm_num at hd

/-- нет корней ⟹ f2mod p q неприводим (deg 2). -/
lemma f2mod_irreducible_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    Irreducible (f2mod p q) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f2mod_natDegree]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f2mod] using hx

/-- f2mod p q ∈ monicFactorsMod θ q (нет корней). -/
lemma f2mod_mem_monicFactors_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    f2mod p q ∈ RingOfIntegers.monicFactorsMod (omegaK2_int p) q := by
  change f2mod p q ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)))).toFinset
  rw [minpoly_map_eq_f2mod]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff f2mod_ne_zero]
  exact ⟨f2mod_irreducible_of_no_root hnroot, f2mod_monic, dvd_rfl⟩

/-- f2mod раскладывается при корне x: f2mod = (X−x)(X−(−x)) (x² = −2p). -/
lemma f2mod_splits {x : ZMod q}
    (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    f2mod p q = (X - C x) * (X - C (-x)) := by
  have hsq : x ^ 2 = -(((2 * p : ℕ)) : ZMod q) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hx
  have hsum : x + (-x) = (0 : ZMod q) := by ring
  have hprod : x * (-x) = (((2 * p : ℕ)) : ZMod q) := by
    calc
      x * (-x) = -(x * x) := by rw [mul_neg]
      _ = -(x ^ 2) := by rw [pow_two]
      _ = -(-(((2 * p : ℕ)) : ZMod q)) := by rw [hsq]
      _ = (((2 * p : ℕ)) : ZMod q) := by simp
  calc
    f2mod p q = (X : (ZMod q)[X]) ^ 2 + C (((2 * p : ℕ)) : ZMod q) := rfl
    _ = (X : (ZMod q)[X]) ^ 2 - C (x + (-x)) * X + C (x * (-x)) := by
          rw [hsum, hprod]
          simp
    _ = (X - C x) * (X - C (-x)) := (X_sub_C_mul_X_sub_C x (-x)).symm

/-- (X−Cx) ∈ monicFactorsMod θ q при корне x. -/
lemma split_factorA_mem {x : ZMod q}
    (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod (omegaK2_int p) q := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)))).toFinset
  rw [minpoly_map_eq_f2mod]
  rw [f2mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero
      (Polynomial.monic_X_sub_C (-x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x,
    ⟨X - C (-x), rfl⟩⟩

/-- (X−C(−x)) ∈ monicFactorsMod θ q при корне x. -/
lemma split_factorB_mem {x : ZMod q}
    (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    (X - C (-x)) ∈ RingOfIntegers.monicFactorsMod (omegaK2_int p) q := by
  change (X - C (-x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)))).toFinset
  rw [minpoly_map_eq_f2mod]
  rw [f2mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero
      (Polynomial.monic_X_sub_C (-x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (-x), Polynomial.monic_X_sub_C (-x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- (X−Cr) ∈ monicFactorsMod θ q при двойном корне r: (X−Cr)² = f2mod p q. -/
lemma ram_factor_mem (r : ZMod q) (hr : (X - C r) ^ 2 = f2mod p q) :
    (X - C r) ∈ RingOfIntegers.monicFactorsMod (omegaK2_int p) q := by
  change (X - C r) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)))).toFinset
  rw [minpoly_map_eq_f2mod]
  rw [← hr]
  rw [pow_two]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C r, Polynomial.monic_X_sub_C r, ⟨X - C r, rfl⟩⟩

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

/-- классификация: монический фактор minpoly mod q (нет корней) равен f2mod p q. -/
lemma inert_classify
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)))).toFinset) :
    Q = f2mod p q := by
  rw [minpoly_map_eq_f2mod] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := f2mod p q) hQ
    (f2mod_irreducible_of_no_root hnroot) f2mod_monic

/-- классификация: монический фактор minpoly mod q (корень x) равен X−x или X−(−x). -/
lemma split_classify {x : ZMod q}
    (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)))).toFinset) :
    Q = X - C x ∨ Q = X - C (-x) := by
  rw [minpoly_map_eq_f2mod] at hQ
  rw [f2mod_splits hx] at hQ
  exact monic_irred_mem_dvd (F := ZMod q) (A := X - C x) (B := X - C (-x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (-x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (-x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (-x))

/-- классификация: монический фактор minpoly mod q (двойной корень r) равен X−r. -/
lemma ram_classify (r : ZMod q) (hr : (X - C r) ^ 2 = f2mod p q)
    {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ (omegaK2_int p)))).toFinset) :
    Q = X - C r := by
  rw [minpoly_map_eq_f2mod] at hQ
  rw [← hr] at hQ
  rw [pow_two] at hQ
  rcases monic_irred_mem_dvd (F := ZMod q) (A := X - C r) (B := X - C r) hQ
    (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero
    (Polynomial.irreducible_X_sub_C r) (Polynomial.irreducible_X_sub_C r)
    (Polynomial.monic_X_sub_C r) (Polynomial.monic_X_sub_C r) with h | h
  · exact h
  · exact h

/-- тип «простой идеал над (q)». -/
abbrev OverQ (p q : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] [Fact q.Prime] : Type :=
  (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 (K2P p))

/-- IsPrime-свидетель элемента OverQ. -/
lemma isPrime_of_over (Q : OverQ p q) : (Q : Ideal (𝓞 (K2P p))).IsPrime := Q.2.1

/-- LiesOver-свидетель элемента OverQ. -/
lemma liesOver_of_over (Q : OverQ p q) :
    (Q : Ideal (𝓞 (K2P p))).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := Q.2.2

/-- простой идеал над (q) при отсутствии корней (единственный; KD). -/
def PinertKD (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p) (θ := omegaK2_int p)
    (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))).symm
      ⟨f2mod p q, f2mod_mem_monicFactors_of_no_root hnroot⟩

/-- первый расщепляющий идеал над (q): фактор X−x. -/
def PsplitA {x : ZMod q} (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p) (θ := omegaK2_int p)
    (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))).symm
      ⟨X - C x, split_factorA_mem hx⟩

/-- второй расщепляющий идеал над (q): фактор X−(−x). -/
def PsplitB {x : ZMod q} (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p) (θ := omegaK2_int p)
    (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))).symm
      ⟨X - C (-x), split_factorB_mem hx⟩

/-- разветвлённый идеал над (q): фактор X−r (r — двойной корень). -/
def PramifiedKD (r : ZMod q) (hr : (X - C r) ^ 2 = f2mod p q) : OverQ p q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p) (θ := omegaK2_int p)
    (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))).symm
      ⟨X - C r, ram_factor_mem r hr⟩

/-- классификация: любой простой над (q) равен PinertKD (нет корней). -/
lemma primesOver_inert_eq
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (P : OverQ p q) :
    P = PinertKD (q := q) hnroot := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p)
    (θ := omegaK2_int p) (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = f2mod p q := inert_classify hnroot hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨f2mod p q, f2mod_mem_monicFactors_of_no_root hnroot⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PinertKD (q := q) hnroot := rfl

/-- классификация: любой простой над (q) равен PsplitA или PsplitB (корень x). -/
lemma primesOver_split_eq {x : ZMod q}
    (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (P : OverQ p q) :
    P = PsplitA (q := q) hx ∨ P = PsplitB (q := q) hx := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p)
    (θ := omegaK2_int p) (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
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
lemma primesOver_ram_eq (r : ZMod q) (hr : (X - C r) ^ 2 = f2mod p q) (P : OverQ p q) :
    P = PramifiedKD (q := q) r hr := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p)
    (θ := omegaK2_int p) (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = X - C r := ram_classify r hr hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨X - C r, ram_factor_mem r hr⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PramifiedKD (q := q) r hr := rfl

/-- инерция PinertKD = 2 (степень f2mod p q). -/
lemma PinertKD_inertia
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    (((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (K2P p))).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K2P p) (θ := omegaK2_int p) (p := q)
    (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
    (Q := f2mod p q) (f2mod_mem_monicFactors_of_no_root hnroot)
  rw [f2mod_natDegree] at h'
  simpa [PinertKD] using h'

/-- инерция PsplitA = 1. -/
lemma PsplitA_inertia {x : ZMod q} (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    (((PsplitA hx : OverQ p q) : Ideal (𝓞 (K2P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K2P p) (θ := omegaK2_int p) (p := q)
    (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1. -/
lemma PsplitB_inertia {x : ZMod q} (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    (((PsplitB hx : OverQ p q) : Ideal (𝓞 (K2P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K2P p) (θ := omegaK2_int p) (p := q)
    (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
    (Q := X - C (-x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- инерция PramifiedKD = 1 (степень X−r). -/
lemma PramifiedKD_inertia (r : ZMod q) (hr : (X - C r) ^ 2 = f2mod p q) :
    (((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K2P p))).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K2P p) (θ := omegaK2_int p) (p := q)
    (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
    (Q := X - C r) (ram_factor_mem r hr)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PramifiedKD] using h'

/-- absNorm PinertKD = q² (инертный случай). -/
lemma PinertKD_norm
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    Ideal.absNorm ((PinertKD hnroot : OverQ p q) : Ideal (𝓞 (K2P p))) = q ^ 2 := by
  let P : Ideal (𝓞 (K2P p)) := (PinertKD hnroot : OverQ p q)
  haveI : P.IsPrime := (PinertKD hnroot : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PinertKD hnroot : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PinertKD_inertia hnroot]

/-- absNorm PsplitA = q. -/
lemma PsplitA_norm {x : ZMod q} (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    Ideal.absNorm ((PsplitA hx : OverQ p q) : Ideal (𝓞 (K2P p))) = q := by
  let P : Ideal (𝓞 (K2P p)) := (PsplitA hx : OverQ p q)
  haveI : P.IsPrime := (PsplitA hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitA hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = q. -/
lemma PsplitB_norm {x : ZMod q} (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    Ideal.absNorm ((PsplitB hx : OverQ p q) : Ideal (𝓞 (K2P p))) = q := by
  let P : Ideal (𝓞 (K2P p)) := (PsplitB hx : OverQ p q)
  haveI : P.IsPrime := (PsplitB hx : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PsplitB hx : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitB_inertia hx]
  norm_num

/-- absNorm PramifiedKD = q. -/
lemma PramifiedKD_norm (r : ZMod q) (hr : (X - C r) ^ 2 = f2mod p q) :
    Ideal.absNorm ((PramifiedKD r hr : OverQ p q) : Ideal (𝓞 (K2P p))) = q := by
  let P : Ideal (𝓞 (K2P p)) := (PramifiedKD r hr : OverQ p q)
  haveI : P.IsPrime := (PramifiedKD r hr : OverQ p q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := (PramifiedKD r hr : OverQ p q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PramifiedKD_inertia r hr]
  norm_num

/-- x ≠ −x при корне x и q ∉ {2, p} (иначе −2p ≡ 0 mod q) — вход PsplitA ≠ PsplitB. -/
lemma root_ne_neg {x : ZMod q} (hq2 : q ≠ 2) (hpq : q ≠ p)
    (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (hxeq : x = -x) : False := by
  have hsq : x ^ 2 = -(((2 * p : ℕ)) : ZMod q) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hx
  have hxx : x + x = 0 := by
    have h1 : x + x = (-x) + x := congrArg (fun t : ZMod q => t + x) hxeq
    rw [h1, neg_add_cancel]
  have h2x : (2 : ZMod q) * x = 0 := by
    rw [show (2 : ZMod q) * x = x + x by ring, hxx]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hq_eq : 2 = q :=
      (Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 2) (Fact.out : Nat.Prime q).ne_one).mp hd
    exact hq2 hq_eq.symm
  have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left h2ne
  have h0 : -(((2 * p : ℕ)) : ZMod q) = 0 := by
    rw [← hsq, hx0]
    simp
  exact (K2pQR.neg_2p_ne_zero (p := p) (q := q) hq2 hpq) h0

/-- PsplitA ≠ PsplitB (x ≠ −x при q ∉ {2,p}). -/
lemma PsplitA_ne_PsplitB (hq2 : q ≠ 2) (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) :
    ((PsplitA hx : OverQ p q) : Ideal (𝓞 (K2P p))) ≠
      ((PsplitB hx : OverQ p q) : Ideal (𝓞 (K2P p))) := by
  intro h
  have hS : (PsplitA (q := q) hx : OverQ p q) = PsplitB (q := q) hx := by
    apply Subtype.ext
    exact h
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K2P p)
    (θ := omegaK2_int p) (p := q) (K2pBasisClose.exponent_theta_not_dvd (p := p) (q := q))
  have hEq : (e (PsplitA hx : OverQ p q)).1 = (e (PsplitB hx : OverQ p q)).1 := by
    exact congrArg (fun x : OverQ p q => (e x).1) hS
  have hfac : (X - C x : (ZMod q)[X]) = X - C (-x) := by
    simpa [PsplitA, PsplitB] using hEq
  have hcoeff := congrArg (fun q0 : (ZMod q)[X] => q0.coeff 0) hfac
  have hxeq : x = -x := neg_injective (by simpa using hcoeff)
  exact (root_ne_neg hq2 hpq hx) hxeq

end kd_base

-- =====================================================================
-- §3b. ВЕТВИ РАЗВЕТВЛЕНИЯ 2 И p: 𝔭₂ = PramTwoKD, 𝔭_p = PramPKD
-- =====================================================================

section ramified_specific

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- f2 mod 2 = (X−0)² (2p ≡ 0 mod 2; НОВОЕ vs K5p: 2 | D = −8p). -/
lemma two_double_root : (X - C (0 : ZMod 2)) ^ 2 = f2mod p 2 := by
  have hc : (((2 * p : ℕ)) : ZMod 2) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (2 * p) 2).mpr ⟨p, ?_⟩
    ring
  unfold f2mod
  rw [hc]
  simp

/-- f2 mod p = (X−0)² (2p ≡ 0 mod p). -/
lemma p_double_root : (X - C (0 : ZMod p)) ^ 2 = f2mod p p := by
  have hc : (((2 * p : ℕ)) : ZMod p) = 0 := by
    refine (ZMod.natCast_eq_zero_iff (2 * p) p).mpr ⟨2, ?_⟩
    ring
  unfold f2mod
  rw [hc]
  simp

/-- 𝔭₂ — единственный простой над (2): фактор X−0, f2 mod 2 = X². -/
def PramTwoKD : OverQ p 2 :=
  PramifiedKD (q := 2) (r := (0 : ZMod 2)) two_double_root

/-- 𝔭_p — единственный простой над (p): фактор X−0, f2 mod p = X². -/
def PramPKD : OverQ p p :=
  PramifiedKD (q := p) (r := (0 : ZMod p)) p_double_root

/-- норма 𝔭₂ = 2. -/
lemma PramTwoKD_norm :
    Ideal.absNorm ((PramTwoKD (p := p) : OverQ p 2) : Ideal (𝓞 (K2P p))) = 2 := by
  have h := PramifiedKD_norm (p := p) (q := 2) (r := (0 : ZMod 2)) two_double_root
  simpa [PramTwoKD] using h

/-- норма 𝔭_p = p. -/
lemma PramPKD_norm :
    Ideal.absNorm ((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K2P p))) = p := by
  have h := PramifiedKD_norm (p := p) (q := p) (r := (0 : ZMod p)) p_double_root
  simpa [PramPKD] using h

/-- единственность: любой простой над (2) равен 𝔭₂. -/
lemma primesOver_two_eq (P : OverQ p 2) : P = PramTwoKD (p := p) := by
  have h := primesOver_ram_eq (p := p) (q := 2) (r := (0 : ZMod 2)) two_double_root P
  simpa [PramTwoKD] using h

/-- единственность: любой простой над (p) равен 𝔭_p. -/
lemma primesOver_p_eq (P : OverQ p p) : P = PramPKD (p := p) := by
  have h := primesOver_ram_eq (p := p) (q := p) (r := (0 : ZMod p)) p_double_root P
  simpa [PramPKD] using h

end ramified_specific

-- =====================================================================
-- §4. ПОЛНЫЕ ИНСТАНЦИАЦИИ (без свободных данных) И ЛОКАЛЬНЫЕ χ_{−8p}-ФОРМУЛЫ
-- =====================================================================

section instantiations

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- РАЗВЕТВЛЕНИЕ 2: aK (2^k) = 1 (𝔭₂ = PramTwoKD, N(𝔭₂) = 2,
единственность — `primesOver_two_eq`). -/
theorem aK2p_two_pow (k : ℕ) : aK (K2P p) (2 ^ k) = 1 := by
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K2P p) (q := 2)
    (by norm_num : Nat.Prime 2)
    (P := ((PramTwoKD (p := p) : OverQ p 2) : Ideal (𝓞 (K2P p))))
    (PramTwoKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (primesOver_two_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАЗВЕТВЛЕНИЕ p: aK (p^k) = 1 (𝔭_p = PramPKD, N(𝔭_p) = p,
единственность — `primesOver_p_eq`). -/
theorem aK2p_p_pow (k : ℕ) : aK (K2P p) (p ^ k) = 1 := by
  refine ParamPower.PowerCoeff.aK_ramified_pow_general (K := K2P p) (q := p)
    (Fact.out : p.Prime)
    (P := ((PramPKD (p := p) : OverQ p p) : Ideal (𝓞 (K2P p))))
    (PramPKD_norm (p := p)) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val (primesOver_p_eq (p := p) ⟨Q, hQpr, hQlies⟩)

/-- РАСЩЕПЛЕНИЕ q ∉ {2,p} (корень f2 mod q есть): aK (q^k) = k+1
(A = PsplitA, B = PsplitB — нормы q, A ≠ B; покрытие — `primesOver_split_eq`). -/
theorem aK2p_split_of_root {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hpq : q ≠ p)
    {x : ZMod q} (hx : x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    aK (K2P p) (q ^ k) = k + 1 := by
  let A : Ideal (𝓞 (K2P p)) :=
    ((PsplitA (p := p) (q := q) hx : OverQ p q) : Ideal (𝓞 (K2P p)))
  let B : Ideal (𝓞 (K2P p)) :=
    ((PsplitB (p := p) (q := q) hx : OverQ p q) : Ideal (𝓞 (K2P p)))
  have hAnorm : Ideal.absNorm A = q := PsplitA_norm (p := p) (q := q) hx
  have hBnorm : Ideal.absNorm B = q := PsplitB_norm (p := p) (q := q) hx
  have hAB : A ≠ B := PsplitA_ne_PsplitB (p := p) (q := q) hq2 hpq hx
  have hApr : A.IsPrime := (PsplitA (p := p) (q := q) hx : OverQ p q).2.1
  have hBpr : B.IsPrime := (PsplitB (p := p) (q := q) hx : OverQ p q).2.1
  have hcover : ∀ (Q : Ideal (𝓞 (K2P p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B := by
    intro Q hQpr hQlies
    rcases primesOver_split_eq (p := p) (q := q) hx ⟨Q, hQpr, hQlies⟩ with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  exact ParamPower.PowerCoeff.aK_split_pow_general (K := K2P p) (q := q)
    (Fact.out : q.Prime) A B hAnorm hBnorm hAB hApr hBpr hcover k

/-- ИНЕРЦИЯ q ∉ {2,p} (корней f2 mod q нет), чётная степень: aK (q^{2j}) = 1
(P = PinertKD, N(P) = q², единственность — `primesOver_inert_eq`). -/
theorem aK2p_inert_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (j : ℕ) :
    aK (K2P p) (q ^ (2 * j)) = 1 := by
  refine ParamPower.PowerCoeff.aK_inert_pow_general (K := K2P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((PinertKD (p := p) (q := q) hnroot : OverQ p q) : Ideal (𝓞 (K2P p))))
    (PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ q ∉ {2,p} (корней нет), нечётная степень: идеалов нормы q^{2j+1} нет. -/
theorem aK2p_inert_odd_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (j : ℕ) :
    aK (K2P p) (q ^ (2 * j + 1)) = 0 := by
  refine ParamPower.PowerCoeff.aK_inert_pow_odd_general (K := K2P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((PinertKD (p := p) (q := q) hnroot : OverQ p q) : Ideal (𝓞 (K2P p))))
    (PinertKD_norm (p := p) (q := q) hnroot) ?_ j
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

/-- ИНЕРЦИЯ в форме `if Even k then 1 else 0` (порт `ParamPower.aK_pow_inert`). -/
theorem aK2p_inert_pow_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    aK (K2P p) (q ^ k) = if Even k then 1 else 0 := by
  classical
  by_cases hE : Even k
  · have hif : (if Even k then 1 else 0) = 1 := by simp [hE]
    rw [hif]
    rcases hE with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    exact aK2p_inert_of_no_root hnroot j
  · have hif : (if Even k then 1 else 0) = 0 := by simp [hE]
    rw [hif]
    rcases Nat.even_or_odd k with h | h
    · exact absurd h hE
    · rcases h with ⟨j, hj⟩
      have hk : k = 2 * j + 1 := by omega
      rw [hk]
      exact aK2p_inert_odd_of_no_root hnroot j

/-- ζ-ФОРМА инерции для K2p: zetaCoeff (q^k) = (1+(−1)^k)/2 (P = PinertKD). -/
theorem zetaCoeff2p_inert_of_no_root {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0) (k : ℕ) :
    zetaCoeff (K2P p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  refine ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K2P p) (q := q)
    (Fact.out : q.Prime)
    (P := ((PinertKD (p := p) (q := q) hnroot : OverQ p q) : Ideal (𝓞 (K2P p))))
    (PinertKD_norm (p := p) (q := q) hnroot) ?_ k
  intro Q hQpr hQlies
  exact congrArg Subtype.val
    (primesOver_inert_eq (p := p) (q := q) hnroot ⟨Q, hQpr, hQlies⟩)

-- ---------------------------------------------------------------------
-- ЛОКАЛЬНЫЕ χ_{−8p}-ФОРМУЛЫ: χ_{−8p} = χ₈·(·/p) (`chi2p`)
-- ---------------------------------------------------------------------

/-- χ_{−8p}(2) = χ₈(2)·(2/p) = 0 (РАЗВЕТВЛЕНИЕ 2; НОВОЕ vs K5p: 2 | −8p). -/
lemma chi2p_two : chi2p p (2 : ℤ) = 0 := K2pQR.chi2p_two (p := p)

/-- χ_{−8p}(p) = (p/p)·… = 0 (разветвление p). -/
lemma chi2p_p : chi2p p (p : ℤ) = 0 := K2pQR.chi2p_self (p := p)

/-- Локальная цель k2p_identity (G4-кирпич): для любого простого q и k:
  zetaCoeff (K2P p) (q^k) = Σ_{i=0}^{k} χ_{−8p}(q)^i,  χ_{−8p}(q) = chi2p p q.
Разбор: q = 2 — разветвление (χ = 0, aK = 1; НОВОЕ vs K5p!); q = p — разветвление
(χ = 0, aK = 1); корень f2 mod q есть — расщепление (χ = +1 по `root_iff_qr`,
aK = k+1); корней нет — инерция (χ = −1 по `inert_iff_qr`, aK = (1+(−1)^k)/2). -/
def local_power_goal_K2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ q : ℕ, q.Prime → ∀ k : ℕ,
    zetaCoeff (K2P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi2p p (q : ℤ) : ℂ) ^ i

/-- ГЛАВНАЯ ТЕОРЕМА §4: локальные χ_{−8p}-формулы ДОКАЗАНЫ для K2p (КИРПИЧ
`local_power_goal_K2p` закрыт) — инстанцирование встроенной KD-классификации §3
и QR-мостов k2p_qr, без свободных гипотез. -/
theorem local_power_goal_K2p_proved : local_power_goal_K2p p := by
  intro q hq k
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq2 : q = 2
  · -- q = 2: РАЗВЕТВЛЕНИЕ (χ = 0, aK (2^k) = 1)
    rw [hq2]
    have hchiC : (chi2p p (((2 : ℕ)) : ℤ) : ℂ) = 0 := by
      rw [show (((2 : ℕ)) : ℤ) = (2 : ℤ) by norm_num, chi2p_two (p := p)]
      norm_num
    unfold zetaCoeff
    rw [aK2p_two_pow (p := p) k, hchiC, sum_zero_pow_range k]
    norm_num
  · by_cases hpq : q = p
    · -- q = p: разветвление (χ = 0, aK (p^k) = 1)
      rw [hpq]
      have hchiC : (chi2p p ((p : ℕ) : ℤ) : ℂ) = 0 := by
        rw [chi2p_p (p := p)]
        norm_num
      unfold zetaCoeff
      rw [aK2p_p_pow (p := p) k, hchiC, sum_zero_pow_range k]
      norm_num
    · by_cases hroot : ∃ x : ZMod q, x ^ 2 + (((2 * p : ℕ)) : ZMod q) = 0
      · -- расщепление: χ = +1 (root_iff_qr), aK (q^k) = k+1
        rcases hroot with ⟨x, hx⟩
        have hchi : chi2p p (q : ℤ) = 1 :=
          (K2pQR.root_iff_qr (p := p) (q := q) hq2 hpq).mp ⟨x, hx⟩
        have hchiC : (chi2p p (q : ℤ) : ℂ) = 1 := by
          rw [hchi]
          norm_num
        unfold zetaCoeff
        rw [aK2p_split_of_root (p := p) (q := q) hq2 hpq hx k, hchiC,
          sum_one_pow_range k]
        push_cast
        ring
      · -- инерция: χ = −1 (inert_iff_qr), aK = (1+(−1)^k)/2
        have hnr : ¬ ∃ r : ZMod q, (f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0 := by
          rintro ⟨r, hr⟩
          exact hroot ⟨r, (K2pQR.f2Z_eval₂_eq (p := p) q r).mp hr⟩
        have hchi : chi2p p (q : ℤ) = -1 :=
          (K2pQR.inert_iff_qr (p := p) (q := q) hq2 hpq).mpr hnr
        have hchiC : (chi2p p (q : ℤ) : ℂ) = -1 := by
          rw [hchi]
          norm_num
        rw [zetaCoeff2p_inert_of_no_root (p := p) (q := q) hroot k, hchiC]
        exact (sum_negOne_pow_range k).symm

/-- Развёрнутая форма кирпича G4 (для k2p_identity): локальная χ-формула
простых степеней при любом простом q. -/
theorem zetaCoeff2p_local (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K2P p) (q ^ k) =
      ∑ i ∈ Finset.range (k + 1), (chi2p p (q : ℤ) : ℂ) ^ i :=
  local_power_goal_K2p_proved q hq k

end instantiations

-- =====================================================================
-- §5. ЦЕЛИ k2p_identity: мультипликативность и коэффициентное тождество
-- =====================================================================

section identity_goals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- КИРПИЧ k2p_identity: мультипликативность aK2p по взаимно простым m, n
(безусловная форма, как `ParamIdentity.aK_mul_goal`; случаи m = 0 / n = 0
закрыты aK(0) = aK(1) = 1). ЗАКРЫТ ниже. -/
def aK_mul_goal_K2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ m n : ℕ, Nat.Coprime m n →
    aK (K2P p) (m * n) = aK (K2P p) m * aK (K2P p) n

/-- КИРПИЧ `aK_mul_goal_K2p` ДОКАЗАН: мультипликативность aK2p по взаимно
простым (включая вырожденные m = 0: Coprime 0 n ⟹ n = 1, и симметрично). -/
theorem aK_mul_goal_K2p_proved : aK_mul_goal_K2p p := by
  intro m n hcop
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn1
    simp [aK2p_zero (p := p), aK2p_one (p := p)]
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      simp [aK2p_zero (p := p), aK2p_one (p := p)]
    · exact ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K2P p)
        (ne_of_gt hmpos) (ne_of_gt hnpos) hcop

/-- ИТОГОВАЯ def-ЦЕЛЬ k2p_identity (G5, форма K2p): ∀ n ≠ 0:
  a_n(K2p) = Σ_{d | n} χ_{−8p}(d),  χ_{−8p}(d) = χ₈(d)·(d/p).
ОСТАТОК для k2p_identity: сборка сильной индукцией из кирпичей
`local_power_goal_K2p` (ЗАКРЫТ в §4) и `aK_mul_goal_K2p` (ЗАКРЫТ выше) —
дословный перенос §1–3 `param_identity.lean` (χ_p ↦ chi2p, KP p ↦ K2P p);
учёт χ₂-ветви не нужен: chi2p сам обнуляется на чётных. -/
def coeff_identity_goal_K2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    zetaCoeff (K2P p) n = ∑ d ∈ n.divisors, (chi2p p (d : ℤ) : ℂ)

/-- ОСТАТОЧНАЯ ЦЕЛЬ k2p_identity: из двух кирпичей (локальные χ-формулы и
мультипликативность aK) вывести коэффициентное тождество — форма
`ParamIdentity.coeff_identity_param` для K2p. -/
def coeff_identity_reduction_goal_K2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  local_power_goal_K2p p → aK_mul_goal_K2p p → coeff_identity_goal_K2p p

end identity_goals

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7: aK(1..8) сверено перебором HNF-идеалов ℤ[ω],
--     ω² = −14; p = 23: инерция 3 и расщепление 5)
-- =====================================================================

section Showcases

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина определения: aK2p 7 0 = 1 (нулевой идеал) и aK2p 7 1 = 1. -/
example : aK2p 7 0 = 1 := aK2p_zero (p := 7)
example : aK2p 7 1 = 1 := aK2p_one (p := 7)

/-- Витрина p = 7: χ_{−56}(2) = χ₈(2)·(2/7) = 0 — РАЗВЕТВЛЕНИЕ 2 (новое vs K5p). -/
example : chi2p 7 (2 : ℤ) = 0 := K2pQR.chi2p_two (p := 7)

/-- aK(2) = 1: 2 разветвлено (𝔭₂ = PramTwoKD, N = 2). -/
example : aK (K2P 7) 2 = 1 := by
  have h := aK2p_two_pow (p := 7) 1
  norm_num at h
  exact h

/-- aK(4) = 1: 2² (единственный идеал 𝔭₂²). -/
example : aK (K2P 7) 4 = 1 := by
  have h := aK2p_two_pow (p := 7) 2
  norm_num at h
  exact h

/-- aK(8) = 1: 2³. -/
example : aK (K2P 7) 8 = 1 := by
  have h := aK2p_two_pow (p := 7) 3
  norm_num at h
  exact h

/-- Витрина p = 7: χ_{−56}(3) = χ₈(3)·(3/7) = (−1)(−1) = 1 — расщепление. -/
example : chi2p 7 (3 : ℤ) = 1 := by norm_num [chi2p]

/-- aK(3) = 2: 3 расщепляется (x = 1 — корень X²+14 ≡ X²+2 mod 3). -/
example : aK (K2P 7) 3 = 2 := by
  have hx : (1 : ZMod 3) ^ 2 + (((2 * 7 : ℕ)) : ZMod 3) = 0 := by decide
  have h := aK2p_split_of_root (p := 7) (q := 3) (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- aK(5) = 2: 5 расщепляется (x = 1 — корень X²+14 ≡ X²+4 mod 5). -/
example : aK (K2P 7) 5 = 2 := by
  have hx : (1 : ZMod 5) ^ 2 + (((2 * 7 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK2p_split_of_root (p := 7) (q := 5) (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- aK(7) = 1: p = 7 разветвлено (𝔭₇ = PramPKD, N = 7). -/
example : aK (K2P 7) 7 = 1 := by
  have h := aK2p_p_pow (p := 7) 1
  norm_num at h
  exact h

/-- Сверка мультипликативности: aK(6) = aK(2)·aK(3) = 1·2 = 2. -/
example : aK (K2P 7) 6 = 2 := by
  have hmul := aK_mul_goal_K2p_proved (p := 7) 2 3 (by norm_num)
  have h2 : aK (K2P 7) 2 = 1 := by
    have h := aK2p_two_pow (p := 7) 1
    norm_num at h
    exact h
  have hx : (1 : ZMod 3) ^ 2 + (((2 * 7 : ℕ)) : ZMod 3) = 0 := by decide
  have h3 : aK (K2P 7) 3 = 2 := by
    have h := aK2p_split_of_root (p := 7) (q := 3) (by norm_num) (by norm_num) hx 1
    norm_num at h
    exact h
  rw [hmul, h2, h3]

/-- Сверка локальной χ-формулы с таблицей: zetaCoeff(3) = 1 + χ(3) = 2. -/
example : zetaCoeff (K2P 7) 3 = 2 := by
  have h := zetaCoeff2p_local (p := 7) (q := 3) (by norm_num) 1
  norm_num [chi2p] at h
  exact h

/-- Витрина p = 23: χ_{−184}(3) = χ₈(3)·(3/23) = (−1)·1 = −1 — инерция. -/
example : chi2p 23 (3 : ℤ) = -1 := by norm_num [chi2p]

/-- aK(3) = 0 при p = 23: 3 инертно, нечётная степень. -/
example : aK (K2P 23) 3 = 0 := by
  have hnroot : ¬ ∃ x : ZMod 3, x ^ 2 + (((2 * 23 : ℕ)) : ZMod 3) = 0 := by decide
  have h := aK2p_inert_odd_of_no_root (p := 23) (q := 3) hnroot 0
  norm_num at h
  exact h

/-- aK(9) = 1 при p = 23: 3² (единственный идеал P инертного простого, N(P) = 9). -/
example : aK (K2P 23) 9 = 1 := by
  have hnroot : ¬ ∃ x : ZMod 3, x ^ 2 + (((2 * 23 : ℕ)) : ZMod 3) = 0 := by decide
  have h := aK2p_inert_of_no_root (p := 23) (q := 3) hnroot 1
  norm_num at h
  exact h

/-- Витрина p = 23: χ_{−184}(5) = χ₈(5)·(5/23) = (−1)(−1) = 1 — расщепление. -/
example : chi2p 23 (5 : ℤ) = 1 := by norm_num [chi2p]

/-- aK(5) = 2 при p = 23: 5 расщепляется (x = 2 — корень X²+46 ≡ X²+1 mod 5). -/
example : aK (K2P 23) 5 = 2 := by
  have hx : (2 : ZMod 5) ^ 2 + (((2 * 23 : ℕ)) : ZMod 5) = 0 := by decide
  have h := aK2p_split_of_root (p := 23) (q := 5) (by norm_num) (by norm_num) hx 1
  norm_num at h
  exact h

/-- Витрина p = 3: aK(1..4) = 1 (2 и 3 = p разветвлены, 4 = 2²). -/
example : aK (K2P 3) 2 = 1 := by
  have h := aK2p_two_pow (p := 3) 1
  norm_num at h
  exact h
example : aK (K2P 3) 3 = 1 := by
  have h := aK2p_p_pow (p := 3) 1
  norm_num at h
  exact h
example : aK (K2P 3) 4 = 1 := by
  have h := aK2p_two_pow (p := 3) 2
  norm_num at h
  exact h

end Showcases

-- =====================================================================
-- СВОДКА (k2p_identity, следующий файл конвейера)
-- ---------------------------------------------------------------------
-- В ЭТОМ файле закрыто:
--   * aK-механика K2p (§1–2): aK2p, aK2p_zero/one, все *_pow-формулы,
--     aK2p_mul_of_coprime;
--   * встроенная KD-классификация (§3): разветвления 2 (PramTwoKD) и p
--     (PramPKD), расщепление/инерция q ∉ {2,p}, нормы q/q²/2/p, единственность;
--   * полные инстанциации (§4): aK2p_two_pow, aK2p_p_pow, aK2p_split_of_root,
--     aK2p_inert[_odd]_of_no_root;
--   * КИРПИЧ G4 (§4): local_power_goal_K2p ЗАКРЫТ — для каждого простого q
--     zetaCoeff (K2P p) (q^k) = Σ χ_{−8p}(q)^i, χ_{−8p}(q) = chi2p p q;
--   * КИРПИЧ hmul (§5): aK_mul_goal_K2p ЗАКРЫТ безусловно.
--
-- ОСТАЁТСЯ k2p_identity (⇒ `coeff_identity_goal_K2p`):
--   1. chi2p МУЛЬТИПЛИКАТИВНОСТЬ: chi2p p (a·b) = chi2p p a · chi2p p b
--      (χ₈ через ZMod.χ₈_mul + legendreSym.mul; цель `K2pBasisClose.identity_chi_mul_goal`);
--   2. ℂ-версия для ℕ-делителей + `divisorSumChi_mul` (перенос param_identity);
--   3. сильная индукция по n (n = q^e·m) — даёт `coeff_identity_goal_K2p`
--      (см. `coeff_identity_reduction_goal_K2p`; оба кирпича УЖЕ доказаны здесь);
--   4. (аналитика) ζ_{K2p} = ζ·L(s, χ_{−8p}) при ЧЁТНОМ модуле 8p — надстройка
--      над glueM (χ обнуляется на чётных); риск №2 плана OCTAL_CONDUIT_PLAN §2.3.
--
-- Итог: математического остатка в UFD-части нет; витрины p = 7: aK(1..8) =
-- 1, 1, 2, 1, 2, 2, 1, 1 (сверено питоном: HNF-идеалы ℤ[√−14], 2026-09-11).
-- =====================================================================

end K2pPower
