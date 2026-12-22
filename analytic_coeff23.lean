import p23_primes_tmp
import analytic_factor
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-!
# analytic_coeff23.lean — блок W-D1/W-D2 для K23: ЛОКАЛЬНЫЕ КОЭФФИЦИЕНТНЫЕ ФАКТЫ
(namespace `AnalyticCoeff23`)

Полный аналог `analytic_coeff.lean` (K11) для K23 = ℚ(√−23): доказывает БЕЗУСЛОВНО
(0 sorry/axiom/admit/unsafe) локальные значения a_q(K23) = #{целые идеалы 𝓞 K23
нормы q} для q = 2, 3, 5, 7, 23 через классификацию простых идеалов над (q)
(Kummer–Dedekind: `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` для
θ = omega23_int, minpoly ℤ θ = pZ23 = X²−X+6, exponent θ = 1 — вся KD-база
импортируется из WitnessP23 / p23_primes_tmp):

  mod 2:  X·(X+1)   → два простых над (2), инерция 1:  a_2  = 2 (χ₂₃(2) = 1);
  mod 3:  X·(X−1)   → два простых над (3), инерция 1:  a_3  = 2 (χ₂₃(3) = 1);
  mod 5:  X²−X+1 неприводим → один простой, инерция 2: a_5  = 0 (χ₂₃(5) = −1);
  mod 7:  X²−X+6 неприводим → один простой, инерция 2: a_7  = 0 (χ₂₃(7) = −1);
  mod 23: (X−12)²  → один простой над (23), разветвлён: a_23 = 1 (χ₂₃(23) = 0).

Значения χ₂₃(q) = (q/23): критерий Эйлера q^11 mod 23: 2^11 ≡ 1, 3^11 ≡ 1,
5^11 ≡ −1, 7^11 ≡ −1, χ₂₃(23) = 0 (проверено python: q=2→1, 3→1, 5→22, 7→22).

Структура (зеркало analytic_coeff.lean):
  §0  — общие хелперы (кардинальности, простые над (q) из нормы, UFD-мультимножества);
  §1–5 — классификации q = 2,3,5,7,23 (простые над (q) + нормы) и значения a_q;
  §6  — namespace `PowerCoeff23`: степенные локальные факторы (инертные q=5,7:
        (1+(−1)^k)/2, разветвлённое q=23: 1, расщепляющиеся q=2,3: k=1,2,3);
  §7  — χ₂₃-значения, цели W-D1/W-D2 (`localCoeffGoal_K23`, `localPowerCoeffGoal_K23`);
  §8  — мультипликативность a_n (aK_mul для взаимно простых m,n: UFD-разложение
        идеалов нормы mn на части норм m и n) — общая по числовому полю;
  §9  — коэффициентная лемма `coeffIdentityK23` (формулировка + редукции, n = 1);
  §10 — ζ-сборка ζ_K23 = ζ·L(χ₂₃) при Re s > 1 из коэффициентного тождества
        (`zetaK23_eq_riemannZeta_mul_LFunction_of_coeff`, `zetaFactorGoal_K23_of_coeff`).
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open WitnessP23
open AnalyticFactor

namespace AnalyticCoeff23

-- инстансы простоты для полей ZMod 5/7/23 и для `chiNat 23`
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

-- =====================================================================
-- §0. Общие вспомогательные леммы (подсчёт, классификация факторов)
-- =====================================================================

/-- идеал нормы q (q простое) прост: absNorm q = простое ⟹ I прост
(`Ideal.isPrime_of_irreducible_absNorm`; Irreducible ↔ Nat.Prime на ℕ). -/
lemma isPrime_of_absNorm_prime (I : Ideal (𝓞 K23)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) : I.IsPrime := by
  refine Ideal.isPrime_of_irreducible_absNorm (I := I) ?_
  rw [hI]
  exact hq

/-- идеал нормы q (q простое) лежит над (q): span {(q : ℤ)} = I.comap ...
(`Ideal.span_singleton_absNorm`). -/
lemma mem_primesOver_of_absNorm_prime (I : Ideal (𝓞 K23)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) :
    I ∈ (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K23) := by
  refine ⟨isPrime_of_absNorm_prime I hq hI, ?_⟩
  have hqprime : (Ideal.absNorm I).Prime := by rwa [hI]
  have hspan : Ideal.span ({(Ideal.absNorm I : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K23)) :=
    Ideal.span_singleton_absNorm hqprime
  refine ⟨?_⟩
  change Ideal.span ({(q : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K23))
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

/-- классификация: Q ∈ normalizedFactors (A·B), A, B неприводимы монические → Q = A ∨ Q = B. -/
private lemma monic_irred_mem_dvd {F : Type} [Field F] [DecidableEq F] {A B Q : F[X]}
    (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors (A * B)).toFinset)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA : Irreducible A) (hB : Irreducible B)
    (hAm : A.Monic) (hBm : B.Monic) :
    Q = A ∨ Q = B := by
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

/-- классификация: Q ∈ normalizedFactors A, A неприводим монический → Q = A. -/
private lemma monic_irred_eq_of_mem_normalizedFactors {F : Type} [Field F] [DecidableEq F]
    {A Q : F[X]} (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset)
    (hA : Irreducible A) (hAm : A.Monic) : Q = A := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors A :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F) hA.ne_zero).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  exact Polynomial.eq_of_monic_of_associated hQmon hAm
    (associated_of_dvd_dvd hQdvd (hQirr.dvd_symm hA hQdvd))

/-- IsPrime-свидетель для простого идеала над q из KD-классификации -/
lemma isPrime_of_primesOver {q : ℕ} (Q : (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    (Q : Ideal (𝓞 K23)).IsPrime := Q.2.1

/-- 2, 3, 5, 7, 23 не делят exponent ω23 (exponent = 1: 𝓞 K23 = ℤ[ω23]) -/
lemma hp5 : ¬ (5 : ℕ) ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  norm_num

lemma hp7 : ¬ (7 : ℕ) ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  norm_num

lemma hp23 : ¬ (23 : ℕ) ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  norm_num

-- =====================================================================
-- §0b. UFD-мультимножественные хелперы для 𝓞 K23 (общие, зеркало
-- `AnalyticCoeff.PowerCoeff` из analytic_coeff.lean, но для 𝓞 K23)
-- =====================================================================

namespace PowerCoeff23

/-- сокращение: normalizedFactors (UFD-разложение) целого идеала 𝓞 K23 -/
abbrev nf (I : Ideal (𝓞 K23)) : Multiset (Ideal (𝓞 K23)) :=
  UniqueFactorizationMonoid.normalizedFactors I

/-- произведение мультимножества одинаковых элементов — степень -/
lemma multiset_prod_eq_pow_card {α : Type*} [CommMonoid α] {M : Multiset α} {a : α}
    (ha : ∀ x ∈ M, x = a) : M.prod = a ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
      simp only [Multiset.prod_cons, Multiset.card_cons]
      rw [ih (fun y hy => ha y (by simp [hy]))]
      rw [ha x (by simp)]
      rw [pow_succ, mul_comm]

/-- мультипликативность absNorm на мультимножестве идеалов -/
lemma absNorm_multiset_prod (M : Multiset (Ideal (𝓞 K23))) :
    Ideal.absNorm M.prod = (M.map Ideal.absNorm).prod := by
  exact map_multiset_prod Ideal.absNorm M

/-- идеал ненулевой нормы отличен от ⊥ -/
lemma ne_bot_of_absNorm {I : Ideal (𝓞 K23)} {m : ℕ} (hm : m ≠ 0)
    (hI : Ideal.absNorm I = m) : I ≠ ⊥ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- идеал нормы ≠ 1 отличен от ⊤ -/
lemma ne_top_of_absNorm {I : Ideal (𝓞 K23)} {m : ℕ} (hm : m ≠ 1)
    (hI : Ideal.absNorm I = m) : I ≠ ⊤ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- 1 < q для простого q -/
lemma prime_one_lt {q : ℕ} (hq : q.Prime) : 1 < q :=
  lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)

/-- q² ≠ 1 для простого q -/
lemma pow_two_ne_one {q : ℕ} (hq : q.Prime) : q ^ 2 ≠ 1 := by
  intro h
  have hq2 : 2 ≤ q := Nat.Prime.two_le hq
  have hq4 : 4 ≤ q ^ 2 := by simpa [pow_two] using (Nat.mul_le_mul hq2 hq2)
  omega

/-- простой делитель идеала нормы q^k лежит над (q):
absNorm (P ∩ ℤ) — простое число, делящее absNorm P ∣ absNorm I = q^k,
значит равно q, и (по свойству "under") P.LiesOver (q). -/
lemma liesOver_of_mem_nf_of_absNorm {I : Ideal (𝓞 K23)} {q k : ℕ}
    (hq : q.Prime) (hI : Ideal.absNorm I = q ^ k) {P : Ideal (𝓞 K23)}
    (hPm : P ∈ nf I) :
    P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
  have hP := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hP.2) bot_le)
  haveI : P.IsPrime := hP.1
  haveI : NeZero P := ⟨hP0⟩
  have hNP : Ideal.absNorm P ∣ q ^ k := by
    simpa [hI] using (Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hP.2)
  have hNu : Ideal.absNorm (P.under ℤ) ∣ q ^ k :=
    dvd_trans (Int.absNorm_under_dvd_absNorm (S := 𝓞 K23) P) hNP
  have huprime : (Ideal.absNorm (P.under ℤ)).Prime := Nat.absNorm_under_prime (P := P)
  have huq : Ideal.absNorm (P.under ℤ) ∣ q := huprime.dvd_of_dvd_pow hNu
  have hu : Ideal.absNorm (P.under ℤ) = q :=
    (Nat.prime_dvd_prime_iff_eq huprime hq).mp huq
  exact ⟨by
    calc
      (Ideal.span ({(q : ℤ)} : Set ℤ)) =
          (Ideal.span ({(Ideal.absNorm (P.under ℤ) : ℤ)} : Set ℤ)) := by
        exact congrArg (fun t : ℤ => (Ideal.span ({(t)} : Set ℤ)))
          (congrArg (fun n : ℕ => (n : ℤ)) hu.symm)
      _ = P.under ℤ := (Int.liesOver_span_absNorm P).over⟩

/-- базовое разложение: все простые делители I (нормы q^k) равны P, N(P) = q^d:
I = P^c с d·c = k (счёт норм на мультимножестве делителей). -/
lemma eq_pow_of_single_factor {I : Ideal (𝓞 K23)} {q d k : ℕ} (hq : 1 < q)
    (P : Ideal (𝓞 K23)) (hPnorm : Ideal.absNorm P = q ^ d)
    (hI : Ideal.absNorm I = q ^ k)
    (hPm : ∀ Q ∈ nf I, Q = P) : ∃ c : ℕ, d * c = k ∧ I = P ^ c := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k (by omega)) hI
  let M := nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q ^ d := by
    intro Q hQm
    rw [hPm Q hQm]
    exact hPnorm
  have hNprod : (M.map Ideal.absNorm).prod = (q ^ d) ^ M.card := by
    rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q ^ d)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ (d * M.card) = q ^ k := by
    calc
      q ^ (d * M.card) = (q ^ d) ^ M.card := by rw [pow_mul]
      _ = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ k := hI
  have hdc : d * M.card = k := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  refine ⟨M.card, hdc, ?_⟩
  calc
    I = M.prod := hprod.symm
    _ = P ^ M.card := multiset_prod_eq_pow_card (M := M) (a := P) (fun Q hQm => hPm Q hQm)

/-- разветвлённый случай: единственный простой P (N(P) = q) над (q):
всякий идеал нормы q^k равен P^k. -/
lemma ideal_eq_pow_ramified {q k : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K23))
    (hPnorm : Ideal.absNorm P = q) {I : Ideal (𝓞 K23)}
    (hI : Ideal.absNorm I = q ^ k) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ k := by
  have hPnorm1 : Ideal.absNorm P = q ^ 1 := by simpa using hPnorm
  rcases eq_pow_of_single_factor (q := q) (d := 1) (k := k) hq P hPnorm1 hI hPm with ⟨c, hc, hIeq⟩
  have hck : c = k := by omega
  rw [hck] at hIeq
  exact hIeq

/-- инертный случай (N(P) = q²), чётная степень: идеал нормы q^{2j} равен P^j. -/
lemma ideal_eq_pow_inert_even {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K23))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K23)}
    (hI : Ideal.absNorm I = q ^ (2 * j)) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ j := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j) hq P hPnorm hI hPm with ⟨c, hc, hIeq⟩
  have hcj : c = j := by omega
  rw [hcj] at hIeq
  exact hIeq

/-- инертный случай, нечётная степень: идеалов нормы q^{2j+1} нет. -/
lemma no_ideal_inert_odd {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K23))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K23)}
    (hI : Ideal.absNorm I = q ^ (2 * j + 1)) (hPm : ∀ Q ∈ nf I, Q = P) : False := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j + 1) hq P hPnorm hI hPm with ⟨c, hc, _⟩
  omega

/-- инертное простое q (единственный простой P над (q), N(P) = q²):
ровно один идеал нормы q^{2j}: P^j. -/
theorem aK_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K23))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K23 (q ^ (2 * j)) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K23) // Ideal.absNorm I = q ^ (2 * j)}
  let Ij : S := ⟨P ^ j, by
    rw [map_pow, hPnorm]
    rw [pow_mul]⟩
  have hcov : ∀ I : S, I = Ij := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero (2 * j) hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact ideal_eq_pow_inert_even (q := q) (j := j) (prime_one_lt hq) P hPnorm hI hPm
  exact card_one_of_unique (x := Ij) hcov

/-- инертное простое q: идеалов нормы q^{2j+1} нет. -/
theorem aK_inert_pow_odd {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K23))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K23 (q ^ (2 * j + 1)) = 0 := by
  unfold aK
  have hEmpty : IsEmpty {I : Ideal (𝓞 K23) // Ideal.absNorm I = q ^ (2 * j + 1)} := by
    refine ⟨fun I => ?_⟩
    rcases I with ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero (2 * j + 1) hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact no_ideal_inert_odd (q := q) (j := j) (prime_one_lt hq) P hPnorm hI hPm
  exact natCard_eq_zero_of_isEmpty hEmpty

/-- разветвлённое простое q (единственный простой P над (q), N(P) = q):
ровно один идеал нормы q^k: P^k (для всех k). -/
theorem aK_ramified_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K23))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK K23 (q ^ k) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K23) // Ideal.absNorm I = q ^ k}
  let Ik : S := ⟨P ^ k, by
    rw [map_pow, hPnorm]⟩
  have hcov : ∀ I : S, I = Ik := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact ideal_eq_pow_ramified (q := q) (k := k) (prime_one_lt hq) P hPnorm hI hPm
  exact card_one_of_unique (x := Ik) hcov

/-- общая ζ-форма для инертного q: zetaCoeff K23 (q^k) = (1+(−1)^k)/2
(1 при чётном k — единственный идеал, 0 при нечётном). -/
theorem zetaCoeff_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K23))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff K23 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  unfold zetaCoeff
  rcases Nat.even_or_odd k with h | h
  · rcases h with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    rw [aK_inert_pow hq P hPnorm hPcover j]
    norm_num
  · rcases h with ⟨j, hj⟩
    rw [hj]
    rw [aK_inert_pow_odd hq P hPnorm hPcover j]
    norm_num
    have h1 : (-1 : ℂ) ^ (2 * j) = 1 := by
      rw [pow_mul]
      norm_num
    have hneg : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, h1]
      norm_num
    rw [hneg]
    norm_num

end PowerCoeff23

-- =====================================================================
-- §1. q = 2: X²−X+6 mod 2 = X·(X+1) → два простых над (2) (расщепляется),
-- инерция 1: ровно два идеала нормы 2: a_2 = 2.
-- (KD-классификация P2 = (2,ω), Pbar2 = (2,1−ω) — из WitnessP23/p23_primes_tmp.)
-- =====================================================================

/-- элементы типа {идеалы нормы 2}: P2 = (2,ω) и Pbar2 = (2,1−ω) -/
def I2a : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 2} := ⟨P2, P2_absNorm_two⟩

def I2b : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 2} := ⟨Pbar2, Pbar2_absNorm_two⟩

/-- P2 ≠ Pbar2 (разные факторы X и X+1; из WitnessP23) -/
lemma I2a_ne_I2b : I2a ≠ I2b := by
  intro h
  exact P2_ne_Pbar2 (by simpa [I2a, I2b] using congrArg Subtype.val h)

/-- любой идеал нормы 2 равен I2a или I2b -/
lemma norm2_cover : ∀ I : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 2},
    I = I2a ∨ I = I2b := by
  rintro ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  rcases primesOver_two_eq I hov with h2a | h2b
  · left
    apply Subtype.ext
    change I = P2
    exact h2a
  · right
    apply Subtype.ext
    change I = Pbar2
    exact h2b

/-- a_2(K23) = 2: 2 расщепляется (23 ≡ 7 mod 8 ⟹ χ₂₃(2) = 1). -/
theorem aK_K23_two : aK K23 2 = 2 := by
  unfold aK
  exact card_two_of_pair (x := I2a) (y := I2b) I2a_ne_I2b norm2_cover

/-- ζ-коэффициент: zetaCoeff K23 2 = 2. -/
theorem zetaCoeff_K23_two : zetaCoeff K23 2 = (2 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_two]
  norm_num

-- =====================================================================
-- §2. q = 3: X²−X+6 mod 3 = X·(X−1) → два простых над (3) (расщепляется),
-- инерция 1: ровно два идеала нормы 3: a_3 = 2.
-- (KD-идеалы Q3KD = (3,ω), Q3bKD = (3,1−ω) — из WitnessP23/p23_primes_tmp.)
-- =====================================================================

/-- элементы типа {идеалы нормы 3}, отвечающие двум простым над (3) -/
def I3a : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 3} := ⟨(Q3KD : Ideal (𝓞 K23)), Q3KD_norm⟩

def I3b : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 3} := ⟨(Q3bKD : Ideal (𝓞 K23)), Q3bKD_norm⟩

/-- Q3KD ≠ Q3bKD (разные факторы X и X−1) -/
lemma Q3KD_ne_Q3bKD : (Q3KD : Ideal (𝓞 K23)) ≠ (Q3bKD : Ideal (𝓞 K23)) := by
  intro h
  let S : Type := (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := 3) hp3
  have hEq : (e Q3KD).1 = (e Q3bKD).1 := by
    have hS : (Q3KD : S) = Q3bKD := by
      apply Subtype.ext
      exact h
    exact congrArg (fun x : S => (e x).1) hS
  have hfac : (q3a : (ZMod 3)[X]) = q3b := by
    simpa [Q3KD, Q3bKD] using hEq
  have hcoeff := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) hfac
  norm_num [q3a, q3b] at hcoeff

lemma I3a_ne_I3b : I3a ≠ I3b := by
  intro h
  exact Q3KD_ne_Q3bKD (by simpa [I3a, I3b] using congrArg Subtype.val h)

/-- любой идеал нормы 3 равен I3a или I3b -/
lemma norm3_cover : ∀ I : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 3},
    I = I3a ∨ I = I3b := by
  rintro ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  rcases primesOver_three_eq I hov with h3a | h3b
  · left
    apply Subtype.ext
    change I = (Q3KD : Ideal (𝓞 K23))
    exact h3a
  · right
    apply Subtype.ext
    change I = (Q3bKD : Ideal (𝓞 K23))
    exact h3b

/-- a_3(K23) = 2: χ₂₃(3) = 1 (3 расщепляется: 3^11 ≡ 1 mod 23). -/
theorem aK_K23_three : aK K23 3 = 2 := by
  unfold aK
  exact card_two_of_pair (x := I3a) (y := I3b) I3a_ne_I3b norm3_cover

/-- ζ-коэффициент: zetaCoeff K23 3 = 2. -/
theorem zetaCoeff_K23_three : zetaCoeff K23 3 = (2 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_three]
  norm_num

-- =====================================================================
-- §3. q = 5: X²−X+6 mod 5 = X²−X+1 неприводим → один простой над (5),
-- инерция 2 → НЕТ идеалов нормы 5: a_5 = 0.
-- =====================================================================

/-- q5irr = X²−X+1 ∈ (ZMod 5)[X] -/
abbrev q5irr : (ZMod 5)[X] := X ^ 2 - X + C (1 : ZMod 5)

lemma q5irr_natDegree : (q5irr : (ZMod 5)[X]).natDegree = 2 := by
  rw [show q5irr = X ^ 2 + (-X + C (1 : ZMod 5)) by
    unfold q5irr
    ring]
  have hdegX2 : (X ^ 2 : (ZMod 5)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 5)))
  have hdeglin : (-X + C (1 : ZMod 5)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 5))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + C (1 : ZMod 5))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

/-- q5irr не имеет корней в F₅ -/
lemma q5irr_no_root (x : ZMod 5) : q5irr.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 5) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 5 := ZMod.val_lt x
  interval_cases x.val <;> simp [q5irr] <;> decide

lemma q5irr_irreducible : Irreducible (q5irr : (ZMod 5)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q5irr_natDegree]
    norm_num
  · intro x hx
    exact q5irr_no_root x (IsRoot.def.mp hx)

lemma q5irr_coeff0 : q5irr.coeff 0 = (1 : ZMod 5) := by
  rw [show q5irr = X ^ 2 - X + C (1 : ZMod 5) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q5irr_coeff1 : q5irr.coeff 1 = -1 := by
  rw [show q5irr = X ^ 2 - X + C (1 : ZMod 5) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q5irr_coeff2 : q5irr.coeff 2 = (1 : ZMod 5) := by
  rw [show q5irr = X ^ 2 - X + C (1 : ZMod 5) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q5irr_monic : (q5irr : (ZMod 5)[X]).Monic := by
  unfold Monic leadingCoeff
  rw [q5irr_natDegree, q5irr_coeff2]

lemma q5irr_ne_zero : q5irr ≠ 0 := q5irr_monic.ne_zero

/-- pZ23 mod 5 = X²−X+1 -/
lemma pZ23_mod5 : map (Int.castRingHom (ZMod 5)) pZ23 = q5irr := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q5irr_coeff0]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [q5irr_coeff1]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [q5irr_coeff2]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ23.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ23_natDegree]; omega)
    have hz2 : q5irr.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q5irr_natDegree]; omega)
    simp [hz1, hz2]

/-- q5irr ∈ monicFactorsMod ω23 5 -/
lemma q5irr_mem_monicFactors : q5irr ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 5 := by
  change q5irr ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 5)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod5]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q5irr_ne_zero]
  exact ⟨q5irr_irreducible, q5irr_monic, dvd_rfl⟩

/-- простой идеал над (5) (Kummer–Dedekind; единственный) -/
def P5KD : (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 5) hp5).symm
    ⟨q5irr, q5irr_mem_monicFactors⟩

private lemma q5_classify {Q : (ZMod 5)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 5)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset) :
    Q = q5irr := by
  rw [minpolyZ_omega23, pZ23_mod5] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := q5irr) hQ q5irr_irreducible q5irr_monic

/-- классификация: любой простой над (5) равен P5KD -/
lemma primesOver_five_eq (P : Ideal (𝓞 K23))
    (hP : P ∈ (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    P = (P5KD : Ideal (𝓞 K23)) := by
  let S : Type := (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := 5) hp5
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q5irr := q5_classify hQm
  have hsub : P' = P5KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q5irr, q5irr_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P5KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub

/-- инерция P5KD равна 2 (степень q5irr) -/
lemma P5KD_inertia : ((P5KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 5) hp5 (Q := q5irr) q5irr_mem_monicFactors
  rw [q5irr_natDegree] at h'
  simpa [P5KD] using h'

/-- absNorm P5KD = 5² = 25 -/
lemma P5KD_norm : Ideal.absNorm (P5KD : Ideal (𝓞 K23)) = 25 := by
  rw [← Ideal.pow_inertiaDeg (p := 5) (P := (P5KD : Ideal (𝓞 K23)))]
  rw [P5KD_inertia]
  norm_num

/-- нет идеалов нормы 5 в 𝓞 K23 (единственный простой над (5) имеет норму 25) -/
lemma no_ideal_norm_five : IsEmpty {I : Ideal (𝓞 K23) // Ideal.absNorm I = 5} := by
  refine ⟨fun I => ?_⟩
  rcases I with ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  have hI5 : I = (P5KD : Ideal (𝓞 K23)) := primesOver_five_eq I hov
  rw [hI5] at hI
  rw [P5KD_norm] at hI
  norm_num at hI

/-- a_5(K23) = 0: χ₂₃(5) = −1 (5 инертно: 5^11 ≡ −1 mod 23). -/
theorem aK_K23_five : aK K23 5 = 0 := by
  unfold aK
  exact natCard_eq_zero_of_isEmpty no_ideal_norm_five

/-- ζ-коэффициент: zetaCoeff K23 5 = 0. -/
theorem zetaCoeff_K23_five : zetaCoeff K23 5 = (0 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_five]
  norm_num

-- =====================================================================
-- §4. q = 7: X²−X+6 mod 7 неприводим → один простой над (7),
-- инерция 2 → НЕТ идеалов нормы 7: a_7 = 0.
-- =====================================================================

/-- q7irr = X²−X+6 ∈ (ZMod 7)[X] (6 ≡ −1 mod 7: X²−X+6 = X²−X−C 1) -/
abbrev q7irr : (ZMod 7)[X] := X ^ 2 - X + C (6 : ZMod 7)

lemma q7irr_natDegree : (q7irr : (ZMod 7)[X]).natDegree = 2 := by
  rw [show q7irr = X ^ 2 + (-X + C (6 : ZMod 7)) by
    unfold q7irr
    ring]
  have hdegX2 : (X ^ 2 : (ZMod 7)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 7)))
  have hdeglin : (-X + C (6 : ZMod 7)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (6 : ZMod 7))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + C (6 : ZMod 7))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

/-- q7irr не имеет корней в F₇ -/
lemma q7irr_no_root (x : ZMod 7) : q7irr.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 7) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 7 := ZMod.val_lt x
  interval_cases x.val <;> simp [q7irr] <;> decide

lemma q7irr_irreducible : Irreducible (q7irr : (ZMod 7)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q7irr_natDegree]
    norm_num
  · intro x hx
    exact q7irr_no_root x (IsRoot.def.mp hx)

lemma q7irr_coeff0 : q7irr.coeff 0 = (6 : ZMod 7) := by
  rw [show q7irr = X ^ 2 - X + C (6 : ZMod 7) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q7irr_coeff1 : q7irr.coeff 1 = -1 := by
  rw [show q7irr = X ^ 2 - X + C (6 : ZMod 7) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q7irr_coeff2 : q7irr.coeff 2 = (1 : ZMod 7) := by
  rw [show q7irr = X ^ 2 - X + C (6 : ZMod 7) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q7irr_monic : (q7irr : (ZMod 7)[X]).Monic := by
  unfold Monic leadingCoeff
  rw [q7irr_natDegree, q7irr_coeff2]

lemma q7irr_ne_zero : q7irr ≠ 0 := q7irr_monic.ne_zero

/-- pZ23 mod 7 = X²−X+6 -/
lemma pZ23_mod7 : map (Int.castRingHom (ZMod 7)) pZ23 = q7irr := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q7irr_coeff0]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn1 : n = 1
  · subst n
    rw [q7irr_coeff1]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [q7irr_coeff2]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ23.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ23_natDegree]; omega)
    have hz2 : q7irr.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q7irr_natDegree]; omega)
    simp [hz1, hz2]

/-- q7irr ∈ monicFactorsMod ω23 7 -/
lemma q7irr_mem_monicFactors : q7irr ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 7 := by
  change q7irr ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod7]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q7irr_ne_zero]
  exact ⟨q7irr_irreducible, q7irr_monic, dvd_rfl⟩

/-- простой идеал над (7) (Kummer–Dedekind; единственный) -/
def P7KD : (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 7) hp7).symm
    ⟨q7irr, q7irr_mem_monicFactors⟩

private lemma q7_classify {Q : (ZMod 7)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset) :
    Q = q7irr := by
  rw [minpolyZ_omega23, pZ23_mod7] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := q7irr) hQ q7irr_irreducible q7irr_monic

/-- классификация: любой простой над (7) равен P7KD -/
lemma primesOver_seven_eq (P : Ideal (𝓞 K23))
    (hP : P ∈ (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    P = (P7KD : Ideal (𝓞 K23)) := by
  let S : Type := (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := 7) hp7
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q7irr := q7_classify hQm
  have hsub : P' = P7KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q7irr, q7irr_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P7KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub

/-- инерция P7KD равна 2 (степень q7irr) -/
lemma P7KD_inertia : ((P7KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 7) hp7 (Q := q7irr) q7irr_mem_monicFactors
  rw [q7irr_natDegree] at h'
  simpa [P7KD] using h'

/-- absNorm P7KD = 7² = 49 -/
lemma P7KD_norm : Ideal.absNorm (P7KD : Ideal (𝓞 K23)) = 49 := by
  rw [← Ideal.pow_inertiaDeg (p := 7) (P := (P7KD : Ideal (𝓞 K23)))]
  rw [P7KD_inertia]
  norm_num

/-- нет идеалов нормы 7 в 𝓞 K23 (единственный простой над (7) имеет норму 49) -/
lemma no_ideal_norm_seven : IsEmpty {I : Ideal (𝓞 K23) // Ideal.absNorm I = 7} := by
  refine ⟨fun I => ?_⟩
  rcases I with ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  have hI7 : I = (P7KD : Ideal (𝓞 K23)) := primesOver_seven_eq I hov
  rw [hI7] at hI
  rw [P7KD_norm] at hI
  norm_num at hI

/-- a_7(K23) = 0: χ₂₃(7) = −1 (7 инертно: 7^11 ≡ −1 mod 23). -/
theorem aK_K23_seven : aK K23 7 = 0 := by
  unfold aK
  exact natCard_eq_zero_of_isEmpty no_ideal_norm_seven

/-- ζ-коэффициент: zetaCoeff K23 7 = 0. -/
theorem zetaCoeff_K23_seven : zetaCoeff K23 7 = (0 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_seven]
  norm_num

-- =====================================================================
-- §5. q = 23: X²−X+6 mod 23 = (X−12)² → один простой над (23) (разветвлён),
-- инерция 1: ровно один идеал нормы 23: a_23 = 1.
-- =====================================================================

/-- q23a = X−12 ∈ (ZMod 23)[X] -/
abbrev q23a : (ZMod 23)[X] := X - C (12 : ZMod 23)

lemma q23a_natDegree : q23a.natDegree = 1 := by
  rw [q23a]
  exact Polynomial.natDegree_X_sub_C (12 : ZMod 23)

lemma q23a_monic : q23a.Monic := by
  rw [q23a]
  exact Polynomial.monic_X_sub_C (12 : ZMod 23)

lemma q23a_ne_zero : q23a ≠ 0 := q23a_monic.ne_zero

lemma q23a_irreducible : Irreducible (q23a : (ZMod 23)[X]) := by
  rw [q23a]
  exact Polynomial.irreducible_X_sub_C (12 : ZMod 23)

/-- (6 : (ZMod 23)[X]) = C 6 (как нат-каст) -/
lemma c23eq_cast : (C (6 : ZMod 23) : (ZMod 23)[X]) = (6 : (ZMod 23)[X]) := by
  rw [show (6 : ZMod 23) = ((6 : ℕ) : ZMod 23) by norm_num]
  rw [show (6 : (ZMod 23)[X]) = ((6 : ℕ) : (ZMod 23)[X]) by norm_num]
  exact Polynomial.C_eq_natCast (R := ZMod 23) (n := 6)

/-- pZ23 mod 23 = (X−12)² -/
lemma pZ23_mod23 : map (Int.castRingHom (ZMod 23)) pZ23 = q23a * q23a := by
  have hsum : (12 + 12 : ZMod 23) = 1 := by decide
  have hprod : (12 * 12 : ZMod 23) = 6 := by decide
  calc
    map (Int.castRingHom (ZMod 23)) pZ23
        = (X ^ 2 - X + (6 : (ZMod 23)[X])) := by
            simp [pZ23]
    _ = X ^ 2 - X + C (6 : ZMod 23) := by
            exact congrArg (fun t : (ZMod 23)[X] => X ^ 2 - X + t) c23eq_cast.symm
    _ = X ^ 2 - C (1 : ZMod 23) * X + C (6 : ZMod 23) := by
            simp
    _ = X ^ 2 - C (12 + 12 : ZMod 23) * X + C ((12 * 12 : ZMod 23)) := by
            rw [← hsum, ← hprod]
    _ = q23a * q23a := by
            rw [q23a]
            exact (mul_X_sub_C_X_sub_C (12 : ZMod 23) (12 : ZMod 23)).symm

/-- q23a ∈ monicFactorsMod ω23 23 -/
lemma q23a_mem_monicFactors : q23a ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 23 := by
  change q23a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 23)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod23]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q23a_ne_zero q23a_ne_zero)]
  exact ⟨q23a_irreducible, q23a_monic, ⟨q23a, rfl⟩⟩

/-- простой идеал над (23) (Kummer–Dedekind; единственный, разветвлённый) -/
def P23KD : (Ideal.span ({(23 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 23) hp23).symm
    ⟨q23a, q23a_mem_monicFactors⟩

private lemma q23_classify {Q : (ZMod 23)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 23)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset) :
    Q = q23a := by
  rw [minpolyZ_omega23, pZ23_mod23] at hQ
  rcases monic_irred_mem_dvd (F := ZMod 23) (A := q23a) (B := q23a) hQ
    q23a_ne_zero q23a_ne_zero q23a_irreducible q23a_irreducible q23a_monic q23a_monic with
    h | h
  · exact h
  · exact h

/-- классификация: любой простой над (23) равен P23KD -/
lemma primesOver_twentythree_eq (P : Ideal (𝓞 K23))
    (hP : P ∈ (Ideal.span ({(23 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    P = (P23KD : Ideal (𝓞 K23)) := by
  let S : Type := (Ideal.span ({(23 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := 23) hp23
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q23a := q23_classify hQm
  have hsub : P' = P23KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q23a, q23a_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P23KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub

/-- инерция P23KD равна 1 (степень q23a) -/
lemma P23KD_inertia : ((P23KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 23) hp23 (Q := q23a) q23a_mem_monicFactors
  rw [q23a_natDegree] at h'
  simpa [P23KD] using h'

/-- absNorm P23KD = 23 -/
lemma P23KD_norm : Ideal.absNorm (P23KD : Ideal (𝓞 K23)) = 23 := by
  rw [← Ideal.pow_inertiaDeg (p := 23) (P := (P23KD : Ideal (𝓞 K23)))]
  rw [P23KD_inertia]
  norm_num

/-- элемент типа {идеалы нормы 23} -/
def I23 : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 23} :=
  ⟨(P23KD : Ideal (𝓞 K23)), P23KD_norm⟩

/-- любой идеал нормы 23 равен I23 -/
lemma norm23_cover : ∀ I : {I : Ideal (𝓞 K23) // Ideal.absNorm I = 23},
    I = I23 := by
  rintro ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(23 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  apply Subtype.ext
  change I = (P23KD : Ideal (𝓞 K23))
  exact primesOver_twentythree_eq I hov

/-- a_23(K23) = 1: χ₂₃(23) = 0 (23 разветвлено). -/
theorem aK_K23_twentythree : aK K23 23 = 1 := by
  unfold aK
  exact card_one_of_unique (x := I23) norm23_cover

/-- ζ-коэффициент: zetaCoeff K23 23 = 1. -/
theorem zetaCoeff_K23_twentythree : zetaCoeff K23 23 = (1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_twentythree]
  norm_num

-- =====================================================================
-- §6. Расщепляющиеся q = 2, 3: идеалы нормы q² и q³
-- =====================================================================
--
-- Над расщепляющимся q ровно два простых идеала A, B (нормы q); идеалы нормы
-- q^k — произведения A^i·B^{k-i}, i = 0..k: q²: B², AB, A² (3 штуки);
-- q³: B³, AB², A²B, A³ (4 штуки). Различия кандидатов — сокращениями в моноиде
-- идеалов (`mul_left_cancel₀`/`mul_right_cancel₀`) + `pow_eq_imp_eq` (A^m = B^m,
-- A, B простые ⟹ A = B: включение A^m ⊆ B и простота B дают A ⊆ B и обратно).
--/

namespace PowerCoeff23

/-- X^m ⊆ X для m ≥ 1 -/
lemma pow_ideal_le_self {X : Ideal (𝓞 K23)} {m : ℕ} (hm : 1 ≤ m) : X ^ m ≤ X := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        simpa
      · have hm1 : 1 ≤ m := by omega
        calc
          X ^ (m + 1) ≤ X ^ m := by
            rw [pow_succ]
            exact Ideal.mul_le_left (I := X ^ m) (J := X)
          _ ≤ X := ih hm1

/-- P простой, m ≥ 1, X^m ⊆ P ⟹ X ⊆ P -/
lemma prime_le_of_pow_le {P X : Ideal (𝓞 K23)} (hP : P.IsPrime) {m : ℕ} (hm : 1 ≤ m)
    (h : X ^ m ≤ P) : X ≤ P := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        simpa using h
      · have hm1 : 1 ≤ m := by omega
        have h' : X ^ m * X ≤ P := by
          simpa [pow_succ] using h
        rcases (hP.mul_le).mp h' with hXm | hX
        · exact ih hm1 hXm
        · exact hX

/-- A^m = B^m (m ≥ 1) для простых A, B ⟹ A = B (через A^m ⊆ B и B^m ⊆ A). -/
lemma pow_eq_imp_eq {A B : Ideal (𝓞 K23)} (hApr : A.IsPrime) (hBpr : B.IsPrime)
    {m : ℕ} (hm : 1 ≤ m) (h : A ^ m = B ^ m) : A = B := by
  have hAB : A ≤ B := by
    refine prime_le_of_pow_le (P := B) (X := A) hBpr hm ?_
    calc
      A ^ m = B ^ m := h
      _ ≤ B := pow_ideal_le_self hm
  have hBA : B ≤ A := by
    refine prime_le_of_pow_le (P := A) (X := B) hApr hm ?_
    calc
      B ^ m = A ^ m := h.symm
      _ ≤ A := pow_ideal_le_self hm
  exact le_antisymm hAB hBA

/-- кандидаты A^i·B^{k-i} (i < j ≤ k) попарно различны при A ≠ B -/
lemma cand_pow_ne {A B : Ideal (𝓞 K23)} {i j k : ℕ} (hij : i < j) (hjk : j ≤ k)
    (hA0 : A ≠ ⊥) (hB0 : B ≠ ⊥) (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime) :
    A ^ i * B ^ (k - i) ≠ A ^ j * B ^ (k - j) := by
  intro h
  have h1 : B ^ (k - i) = B ^ (k - j) * B ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : A ^ j = A ^ i * A ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have hEq' : (A ^ i * B ^ (j - i)) * B ^ (k - j) = (A ^ i * A ^ (j - i)) * B ^ (k - j) := by
    calc
      (A ^ i * B ^ (j - i)) * B ^ (k - j) = A ^ i * (B ^ (j - i) * B ^ (k - j)) := by
        rw [mul_assoc]
      _ = A ^ i * (B ^ (k - j) * B ^ (j - i)) := by
        rw [mul_comm (B ^ (j - i)) (B ^ (k - j))]
      _ = A ^ i * B ^ (k - i) := by
        rw [← h1]
      _ = A ^ j * B ^ (k - j) := h
      _ = (A ^ i * A ^ (j - i)) * B ^ (k - j) := by
        rw [← h2]
  have h3 : A ^ i * B ^ (j - i) = A ^ i * A ^ (j - i) :=
    mul_right_cancel₀ (pow_ne_zero (k - j) hB0) hEq'
  have h4 : B ^ (j - i) = A ^ (j - i) := mul_left_cancel₀ (pow_ne_zero i hA0) h3
  exact hAB (pow_eq_imp_eq hApr hBpr (by omega) h4.symm)

/-- норма A^i·B^j при нормах A = B = q равна q^{i+j} -/
lemma absNorm_pow_mul {A B : Ideal (𝓞 K23)} {q i j : ℕ} (hAn : Ideal.absNorm A = q)
    (hBn : Ideal.absNorm B = q) : Ideal.absNorm (A ^ i * B ^ j) = q ^ (i + j) := by
  rw [map_mul, map_pow, map_pow, hAn, hBn]
  rw [← pow_add]

/-- расщеплённый q, k = 2: всякий идеал нормы q² — это A², A·B или B². -/
lemma eq_sq_candidates {I : Ideal (𝓞 K23)} {q : ℕ} (hq : 1 < q)
    (A B : Ideal (𝓞 K23)) (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hI : Ideal.absNorm I = q ^ 2)
    (hM : ∀ Q ∈ nf I, Q = A ∨ Q = B) :
    I = A ^ 2 ∨ I = A * B ∨ I = B ^ 2 := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 2 (by omega)) hI
  have hI1 : I ≠ ⊤ := ne_top_of_absNorm (by
    have hq2 : 2 ≤ q := by omega
    have hq4 : 4 ≤ q ^ 2 := by simpa [pow_two] using (Nat.mul_le_mul hq2 hq2)
    omega) hI
  let M := nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
    intro Q hQm
    rcases hM Q hQm with hQa | hQb
    · rw [hQa]
      exact hAnorm
    · rw [hQb]
      exact hBnorm
  have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
    rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ M.card = q ^ 2 := by
    calc
      q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ 2 := hI
  have hcard : M.card = 2 := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  rcases Multiset.card_eq_two.mp hcard with ⟨Q1, Q2, hM2⟩
  have hQ1 : Q1 = A ∨ Q1 = B := hM Q1 (by
    change Q1 ∈ M
    rw [hM2]
    simp)
  have hQ2 : Q2 = A ∨ Q2 = B := hM Q2 (by
    change Q2 ∈ M
    rw [hM2]
    simp)
  rcases hQ1 with hQ1a | hQ1b <;> rcases hQ2 with hQ2a | hQ2b
  · left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = A ^ 2 := by rw [hQ1a, hQ2a]; ring
  · right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = A * B := by rw [hQ1a, hQ2b]
  · right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = B * A := by rw [hQ1b, hQ2a]
      _ = A * B := by rw [mul_comm]
  · right; right
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = B ^ 2 := by rw [hQ1b, hQ2b]; ring

/-- произведение трёх элементов из {A, B} — одна из четырёх степеней -/
private lemma mul3_cases {A B Q1 Q2 Q3 : Ideal (𝓞 K23)}
    (h1 : Q1 = A ∨ Q1 = B) (h2 : Q2 = A ∨ Q2 = B) (h3 : Q3 = A ∨ Q3 = B) :
    Q1 * Q2 * Q3 = B ^ 3 ∨ Q1 * Q2 * Q3 = A * B ^ 2 ∨
      Q1 * Q2 * Q3 = A ^ 2 * B ∨ Q1 * Q2 * Q3 = A ^ 3 := by
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b
  · right; right; right
    rw [h1a, h2a, h3a]
    ring
  · right; right; left
    rw [h1a, h2a, h3b]
    ring
  · right; right; left
    rw [h1a, h2b, h3a]
    ring
  · right; left
    rw [h1a, h2b, h3b]
    ring
  · right; right; left
    rw [h1b, h2a, h3a]
    ring
  · right; left
    rw [h1b, h2a, h3b]
    ring
  · right; left
    rw [h1b, h2b, h3a]
    ring
  · left
    rw [h1b, h2b, h3b]
    ring

/-- расщеплённый q, k = 3: всякий идеал нормы q³ — это B³, A·B², A²·B или A³. -/
lemma eq_cube_candidates {I : Ideal (𝓞 K23)} {q : ℕ} (hq : 1 < q)
    (A B : Ideal (𝓞 K23)) (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hI : Ideal.absNorm I = q ^ 3)
    (hM : ∀ Q ∈ nf I, Q = A ∨ Q = B) :
    I = B ^ 3 ∨ I = A * B ^ 2 ∨ I = A ^ 2 * B ∨ I = A ^ 3 := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 3 (by omega)) hI
  let M := nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
    intro Q hQm
    rcases hM Q hQm with hQa | hQb
    · rw [hQa]
      exact hAnorm
    · rw [hQb]
      exact hBnorm
  have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
    rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ M.card = q ^ 3 := by
    calc
      q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ 3 := hI
  have hcard : M.card = 3 := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  rcases Multiset.card_eq_three.mp hcard with ⟨Q1, Q2, Q3, hM3⟩
  have hQ1 : Q1 = A ∨ Q1 = B := hM Q1 (by
    change Q1 ∈ M
    rw [hM3]
    simp)
  have hQ2 : Q2 = A ∨ Q2 = B := hM Q2 (by
    change Q2 ∈ M
    rw [hM3]
    simp)
  have hQ3 : Q3 = A ∨ Q3 = B := hM Q3 (by
    change Q3 ∈ M
    rw [hM3]
    simp)
  rcases mul3_cases hQ1 hQ2 hQ3 with hc | hc | hc | hc
  · left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = B ^ 3 := hc
  · right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = A * B ^ 2 := hc
  · right; right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = A ^ 2 * B := hc
  · right; right; right
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K23))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = A ^ 3 := hc

/-- расщеплённое q: ровно три идеала нормы q²: B², A·B, A². -/
theorem aK_split_sq {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K23))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) :
    aK K23 (q ^ 2) = 3 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K23) // Ideal.absNorm I = q ^ 2}
  letI : Fintype S := Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K23) (q ^ 2))
  let I0 : S := ⟨B ^ 2, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 0) (j := 2))⟩
  let I1 : S := ⟨A * B, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 1) (j := 1))⟩
  let I2 : S := ⟨A ^ 2, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 2) (j := 0))⟩
  have hA0 : A ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hAnorm
  have hB0 : B ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hBnorm
  have hd01 : I0 ≠ I1 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 1) (k := 2) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I1, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd02 : I0 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 2) (k := 2) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd12 : I1 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 1) (j := 2) (k := 2) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I1, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hcov : ∀ I : S, I = I0 ∨ I = I1 ∨ I = I2 := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 2 hq.ne_zero) hI
    have hI1 : I ≠ ⊤ := ne_top_of_absNorm (pow_two_ne_one hq) hI
    have hPm : ∀ Q ∈ nf I, Q = A ∨ Q = B := by
      intro Q hQm
      exact hcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    have hc := eq_sq_candidates (q := q) (prime_one_lt hq) A B hAnorm hBnorm hI hPm
    rcases hc with hA2 | hAB | hB2
    · right; right
      apply Subtype.ext
      exact hA2
    · right; left
      apply Subtype.ext
      exact hAB
    · left
      apply Subtype.ext
      exact hB2
  have hcount : Nat.card S = 3 := by
    rw [Nat.card_eq_fintype_card]
    change (Finset.univ : Finset S).card = 3
    have huniv : (Finset.univ : Finset S) = {I0, I1, I2} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcov w
    rw [huniv]
    simp [hd01, hd02, hd12]
  exact hcount

/-- расщеплённое q: ровно четыре идеала нормы q³: B³, A·B², A²·B, A³. -/
theorem aK_split_cube {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K23))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K23)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) :
    aK K23 (q ^ 3) = 4 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K23) // Ideal.absNorm I = q ^ 3}
  letI : Fintype S := Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K23) (q ^ 3))
  let I0 : S := ⟨B ^ 3, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 0) (j := 3))⟩
  let I1 : S := ⟨A * B ^ 2, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 1) (j := 2))⟩
  let I2 : S := ⟨A ^ 2 * B, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 2) (j := 1))⟩
  let I3 : S := ⟨A ^ 3, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 3) (j := 0))⟩
  have hA0 : A ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hAnorm
  have hB0 : B ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hBnorm
  have hd01 : I0 ≠ I1 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 1) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I1, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd02 : I0 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 2) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd03 : I0 ≠ I3 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 3) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I3, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd12 : I1 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 1) (j := 2) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I1, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd13 : I1 ≠ I3 := by
    intro h
    exact (cand_pow_ne (i := 1) (j := 3) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I1, I3, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd23 : I2 ≠ I3 := by
    intro h
    exact (cand_pow_ne (i := 2) (j := 3) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I2, I3, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hcov : ∀ I : S, I = I0 ∨ I = I1 ∨ I = I2 ∨ I = I3 := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 3 hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = A ∨ Q = B := by
      intro Q hQm
      exact hcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    have hc := eq_cube_candidates (q := q) (prime_one_lt hq) A B hAnorm hBnorm hI hPm
    rcases hc with hB3 | hAB2 | hA2B | hA3
    · left
      apply Subtype.ext
      exact hB3
    · right; left
      apply Subtype.ext
      exact hAB2
    · right; right; left
      apply Subtype.ext
      exact hA2B
    · right; right; right
      apply Subtype.ext
      exact hA3
  have hcount : Nat.card S = 4 := by
    rw [Nat.card_eq_fintype_card]
    change (Finset.univ : Finset S).card = 4
    have huniv : (Finset.univ : Finset S) = {I0, I1, I2, I3} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcov w
    rw [huniv]
    simp [hd01, hd02, hd03, hd12, hd13, hd23]
  exact hcount

end PowerCoeff23

-- =====================================================================
-- §7. Конкретизация степенных локальных факторов для K23
-- =====================================================================

namespace PowerCoeff23

/-- a_{5^{2j}}(K23) = 1: 5 инертно, N(P5KD) = 25 = 5². -/
theorem aK_K23_five_pow_even (j : ℕ) : aK K23 (5 ^ (2 * j)) = 1 :=
  aK_inert_pow (q := 5) (P := (P5KD : Ideal (𝓞 K23))) (by norm_num)
    (by norm_num [P5KD_norm]) (fun Q hQp hQl => primesOver_five_eq Q ⟨hQp, hQl⟩) j

/-- a_{5^{2j+1}}(K23) = 0 -/
theorem aK_K23_five_pow_odd (j : ℕ) : aK K23 (5 ^ (2 * j + 1)) = 0 :=
  aK_inert_pow_odd (q := 5) (P := (P5KD : Ideal (𝓞 K23))) (by norm_num)
    (by norm_num [P5KD_norm]) (fun Q hQp hQl => primesOver_five_eq Q ⟨hQp, hQl⟩) j

/-- a_{7^{2j}}(K23) = 1: 7 инертно, N(P7KD) = 49 = 7². -/
theorem aK_K23_seven_pow_even (j : ℕ) : aK K23 (7 ^ (2 * j)) = 1 :=
  aK_inert_pow (q := 7) (P := (P7KD : Ideal (𝓞 K23))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) j

/-- a_{7^{2j+1}}(K23) = 0 -/
theorem aK_K23_seven_pow_odd (j : ℕ) : aK K23 (7 ^ (2 * j + 1)) = 0 :=
  aK_inert_pow_odd (q := 7) (P := (P7KD : Ideal (𝓞 K23))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) j

/-- a_{23^k}(K23) = 1 для всех k: 23 разветвлено, N(P23KD) = 23. -/
theorem aK_K23_twentythree_pow (k : ℕ) : aK K23 (23 ^ k) = 1 :=
  aK_ramified_pow (q := 23) (P := (P23KD : Ideal (𝓞 K23))) (by norm_num)
    (by norm_num [P23KD_norm]) (fun Q hQp hQl => primesOver_twentythree_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 5: zetaCoeff K23 (5^k) = (1+(−1)^k)/2. -/
theorem zetaCoeff_K23_five_pow (k : ℕ) :
    zetaCoeff K23 (5 ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  zetaCoeff_inert_pow (q := 5) (P := (P5KD : Ideal (𝓞 K23))) (by norm_num)
    (by norm_num [P5KD_norm]) (fun Q hQp hQl => primesOver_five_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 7. -/
theorem zetaCoeff_K23_seven_pow (k : ℕ) :
    zetaCoeff K23 (7 ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  zetaCoeff_inert_pow (q := 7) (P := (P7KD : Ideal (𝓞 K23))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 23: zetaCoeff K23 (23^k) = 1. -/
theorem zetaCoeff_K23_twentythree_pow (k : ℕ) : zetaCoeff K23 (23 ^ k) = (1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_twentythree_pow k]
  norm_num

/-- a_25(K23) = 1 (5²: единственный идеал P5KD нормы 25). -/
theorem aK_K23_twentyfive : aK K23 25 = 1 := by
  have h := aK_K23_five_pow_even 1
  norm_num at h
  exact h

/-- a_125(K23) = 0 (5³: нет идеалов). -/
theorem aK_K23_125 : aK K23 125 = 0 := by
  have h := aK_K23_five_pow_odd 1
  norm_num at h
  exact h

/-- a_49(K23) = 1 (7²). -/
theorem aK_K23_fortyNine : aK K23 49 = 1 := by
  have h := aK_K23_seven_pow_even 1
  norm_num at h
  exact h

/-- a_343(K23) = 0 (7³). -/
theorem aK_K23_343 : aK K23 343 = 0 := by
  have h := aK_K23_seven_pow_odd 1
  norm_num at h
  exact h

/-- a_529(K23) = 1 (23²: единственный идеал P23KD² нормы 529). -/
theorem aK_K23_529 : aK K23 529 = 1 := by
  have h := aK_K23_twentythree_pow 2
  norm_num at h
  exact h

-- ---------------------------------------------------------------------
-- §7a. Расщепляющиеся q = 2, 3: a_{2²} = 3, a_{2³} = 4, a_{3²} = 3, a_{3³} = 4

/-- a_4(K23) = 3: 2 расщепляется (k = 2: P2², P2·Pbar2, Pbar2²). -/
theorem aK_K23_four : aK K23 4 = 3 := by
  have h := aK_split_sq (q := 2) (A := P2) (B := Pbar2)
    (by norm_num) P2_absNorm_two Pbar2_absNorm_two P2_ne_Pbar2
    P2_isPrime Pbar2_isPrime
    (fun Q hQp hQl => primesOver_two_eq Q ⟨hQp, hQl⟩)
  norm_num at h
  exact h

/-- a_8(K23) = 4: идеалы нормы 8: P2³, P2²Pbar2, P2Pbar2², Pbar2³. -/
theorem aK_K23_eight : aK K23 8 = 4 := by
  have h := aK_split_cube (q := 2) (A := P2) (B := Pbar2)
    (by norm_num) P2_absNorm_two Pbar2_absNorm_two P2_ne_Pbar2
    P2_isPrime Pbar2_isPrime
    (fun Q hQp hQl => primesOver_two_eq Q ⟨hQp, hQl⟩)
  norm_num at h
  exact h

/-- a_9(K23) = 3: 3 расщепляется (k = 2: Q3KD², Q3KD·Q3bKD, Q3bKD²). -/
theorem aK_K23_nine : aK K23 9 = 3 := by
  have h := aK_split_sq (q := 3) (A := (Q3KD : Ideal (𝓞 K23))) (B := (Q3bKD : Ideal (𝓞 K23)))
    (by norm_num) Q3KD_norm Q3bKD_norm Q3KD_ne_Q3bKD
    (isPrime_of_primesOver Q3KD) (isPrime_of_primesOver Q3bKD)
    (fun Q hQp hQl => primesOver_three_eq Q ⟨hQp, hQl⟩)
  norm_num at h
  exact h

/-- a_27(K23) = 4: идеалы нормы 27: Q3KD³, Q3KD²Q3bKD, Q3KDQ3bKD², Q3bKD³. -/
theorem aK_K23_twentyseven : aK K23 27 = 4 := by
  have h := aK_split_cube (q := 3) (A := (Q3KD : Ideal (𝓞 K23))) (B := (Q3bKD : Ideal (𝓞 K23)))
    (by norm_num) Q3KD_norm Q3bKD_norm Q3KD_ne_Q3bKD
    (isPrime_of_primesOver Q3KD) (isPrime_of_primesOver Q3bKD)
    (fun Q hQp hQl => primesOver_three_eq Q ⟨hQp, hQl⟩)
  norm_num at h
  exact h

/-- ζ-коэффициент: zetaCoeff K23 4 = 3. -/
theorem zetaCoeff_K23_four : zetaCoeff K23 4 = (3 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_four]
  norm_num

/-- ζ-коэффициент: zetaCoeff K23 8 = 4. -/
theorem zetaCoeff_K23_eight : zetaCoeff K23 8 = (4 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_eight]
  norm_num

/-- ζ-коэффициент: zetaCoeff K23 9 = 3. -/
theorem zetaCoeff_K23_nine : zetaCoeff K23 9 = (3 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_nine]
  norm_num

/-- ζ-коэффициент: zetaCoeff K23 27 = 4. -/
theorem zetaCoeff_K23_twentyseven : zetaCoeff K23 27 = (4 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K23_twentyseven]
  norm_num

end PowerCoeff23

-- =====================================================================
-- §8. Значения χ₂₃(q) = (q/23) (критерий Эйлера q^11 mod 23; W-D1-таблица:
-- 2, 3 расщепляются (χ = 1), 5, 7 инертны (χ = −1), 23 разветвлено (χ = 0))
-- =====================================================================

/-- критерий Эйлера: (a/23) = −1, если a^11 ≡ −1 (mod 23). -/
lemma legendreSym_23_neg_one_of_pow {a : ℕ} (ha : (a : ZMod 23) ≠ 0)
    (hpow : (a : ZMod 23) ^ 11 = (-1 : ZMod 23)) : legendreSym 23 (a : ℤ) = -1 := by
  have hc : ((legendreSym 23 (a : ℤ) : ℤ) : ZMod 23) = (a : ZMod 23) ^ (23 / 2) :=
    legendreSym.eq_pow (p := 23) (a := (a : ℤ))
  rw [show 23 / 2 = 11 by norm_num, hpow] at hc
  rcases legendreSym.eq_one_or_neg_one (p := 23) (a := (a : ℤ)) ha with h1 | hm1
  · rw [h1] at hc
    norm_num at hc
    exact False.elim ((by decide : (1 : ZMod 23) ≠ (-1 : ZMod 23)) hc)
  · exact hm1

/-- критерий Эйлера: (a/23) = +1, если a^11 ≡ 1 (mod 23), a ≠ 0. -/
lemma legendreSym_23_one_of_pow {a : ℕ} (ha : (a : ZMod 23) ≠ 0)
    (hpow : (a : ZMod 23) ^ 11 = (1 : ZMod 23)) : legendreSym 23 (a : ℤ) = 1 := by
  have hc : ((legendreSym 23 (a : ℤ) : ℤ) : ZMod 23) = (a : ZMod 23) ^ (23 / 2) :=
    legendreSym.eq_pow (p := 23) (a := (a : ℤ))
  rw [show 23 / 2 = 11 by norm_num, hpow] at hc
  rcases legendreSym.eq_one_or_neg_one (p := 23) (a := (a : ℤ)) ha with h1 | hm1
  · exact h1
  · rw [hm1] at hc
    norm_num at hc
    exact False.elim ((by decide : (1 : ZMod 23) ≠ (-1 : ZMod 23)) hc.symm)

/-- (2/23) = +1: 2^11 ≡ 1 (mod 23) (23 ≡ 7 mod 8: 2 — квадрат; 2 расщепляется). -/
lemma legendreSym_23_two : legendreSym 23 (2 : ℤ) = 1 :=
  legendreSym_23_one_of_pow (a := 2) (by decide) (by decide)

/-- (3/23) = +1: 3^11 ≡ 1 (mod 23) — 3 вычет (3 расщепляется в K23). -/
lemma legendreSym_23_three : legendreSym 23 (3 : ℤ) = 1 :=
  legendreSym_23_one_of_pow (a := 3) (by decide) (by decide)

/-- (5/23) = −1: 5^11 ≡ −1 (mod 23) — 5 невычет (5 инертен в K23). -/
lemma legendreSym_23_five : legendreSym 23 (5 : ℤ) = -1 :=
  legendreSym_23_neg_one_of_pow (a := 5) (by decide) (by decide)

/-- (7/23) = −1: 7^11 ≡ −1 (mod 23) — 7 невычет (7 инертен в K23). -/
lemma legendreSym_23_seven : legendreSym 23 (7 : ℤ) = -1 :=
  legendreSym_23_neg_one_of_pow (a := 7) (by decide) (by decide)

/-- χ₂₃(2) = +1. -/
lemma chiNat23_two : chiNat 23 2 = (1 : ℂ) := by
  calc
    chiNat 23 2 = (legendreSym 23 ((2 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 23) (a := 2)
    _ = (1 : ℂ) := by
      norm_num [legendreSym_23_two]

/-- χ₂₃(3) = +1. -/
lemma chiNat23_three : chiNat 23 3 = (1 : ℂ) := by
  calc
    chiNat 23 3 = (legendreSym 23 ((3 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 23) (a := 3)
    _ = (1 : ℂ) := by
      norm_num [legendreSym_23_three]

/-- χ₂₃(5) = −1. -/
lemma chiNat23_five : chiNat 23 5 = (-1 : ℂ) := by
  calc
    chiNat 23 5 = (legendreSym 23 ((5 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 23) (a := 5)
    _ = (-1 : ℂ) := by
      norm_num [legendreSym_23_five]

/-- χ₂₃(7) = −1. -/
lemma chiNat23_seven : chiNat 23 7 = (-1 : ℂ) := by
  calc
    chiNat 23 7 = (legendreSym 23 ((7 : ℕ) : ℤ) : ℂ) :=
      chiNat_eq_legendreSym (p := 23) (a := 7)
    _ = (-1 : ℂ) := by
      norm_num [legendreSym_23_seven]

/-- χ₂₃(23) = 0 (23 ≡ 0 mod 23; χ обнуляется на нуле). -/
lemma chiNat23_twentythree : chiNat 23 23 = (0 : ℂ) := by
  unfold chiNat
  rw [AnalyticL.chi_p_apply]
  have h0 : ((23 : ℕ) : ZMod 23) = 0 := by decide
  rw [h0]
  simp

-- =====================================================================
-- §9. Цели W-D1/W-D2: локальные коэффициенты для K23 (q = 2, 3, 5, 7, 23)
-- =====================================================================

/-- W-D1 для простого q (форма a_q): a_q(K23) = #{идеалы нормы q} = 1 + χ₂₃(q).
Содержательно: q расщепляется (χ=1: два простых идеала нормы q), инертен (χ=−1:
нет идеалов нормы q), разветвлён q=23 (χ=0: один). -/
def localCoeffGoal_K23 (q : ℕ) : Prop :=
  Nat.Prime q → zetaCoeff K23 q = 1 + chiNat 23 q

/-- W-D2 для простых степеней: a_{q^k} = 1 + χ(q) + … + χ(q)^k. -/
def localPowerCoeffGoal_K23 (q : ℕ) : Prop :=
  Nat.Prime q → ∀ k : ℕ,
    zetaCoeff K23 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 23 q) ^ i

/-- W-D1, q = 2: a_2 = 1 + χ₂₃(2) = 1 + 1 = 2. -/
theorem localCoeffGoal_K23_two : localCoeffGoal_K23 2 := by
  intro hq
  rw [zetaCoeff_K23_two, chiNat23_two]
  ring

/-- W-D1, q = 3: a_3 = 1 + χ₂₃(3) = 2. -/
theorem localCoeffGoal_K23_three : localCoeffGoal_K23 3 := by
  intro hq
  rw [zetaCoeff_K23_three, chiNat23_three]
  ring

/-- W-D1, q = 5: a_5 = 1 + χ₂₃(5) = 1 + (−1) = 0. -/
theorem localCoeffGoal_K23_five : localCoeffGoal_K23 5 := by
  intro hq
  rw [zetaCoeff_K23_five, chiNat23_five]
  ring

/-- W-D1, q = 7: a_7 = 1 + χ₂₃(7) = 0. -/
theorem localCoeffGoal_K23_seven : localCoeffGoal_K23 7 := by
  intro hq
  rw [zetaCoeff_K23_seven, chiNat23_seven]
  ring

/-- W-D1, q = 23: a_23 = 1 + χ₂₃(23) = 1. -/
theorem localCoeffGoal_K23_twentythree : localCoeffGoal_K23 23 := by
  intro hq
  rw [zetaCoeff_K23_twentythree, chiNat23_twentythree]
  ring

-- W-D2 для q = 5 (инертно, χ₂₃(5) = −1): a_{5^k} = Σ_{i=0}^k (−1)^i
-- (= (1+(−1)^k)/2 — сумма по делителям 5^k через `sum_negOne_pow_range`).
namespace PowerCoeff23

theorem localPowerCoeffGoal_K23_five : localPowerCoeffGoal_K23 5 := by
  intro hq k
  rw [zetaCoeff_K23_five_pow]
  rw [chiNat23_five]
  exact (sum_negOne_pow_range k).symm

/-- W-D2 для q = 7 (инертно, χ₂₃(7) = −1). -/
theorem localPowerCoeffGoal_K23_seven : localPowerCoeffGoal_K23 7 := by
  intro hq k
  rw [zetaCoeff_K23_seven_pow]
  rw [chiNat23_seven]
  exact (sum_negOne_pow_range k).symm

/-- W-D2 для q = 23 (разветвлено, χ₂₃(23) = 0): a_{23^k} = 1+0+…+0 = 1. -/
theorem localPowerCoeffGoal_K23_twentythree : localPowerCoeffGoal_K23 23 := by
  intro hq k
  rw [zetaCoeff_K23_twentythree_pow]
  rw [chiNat23_twentythree]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp

/-- локальный степенной фактор при k = 2 для расщепляющегося q = 2:
a_4 = 1 + χ₂₃(2) + χ₂₃(2)² = 3. -/
theorem localPowerFactor_K23_four : zetaCoeff K23 4 = 1 + chiNat 23 2 + chiNat 23 2 ^ 2 := by
  rw [zetaCoeff_K23_four, chiNat23_two]
  norm_num

/-- локальный степенной фактор при k = 3 для расщепляющегося q = 2:
a_8 = 1 + χ₂₃(2) + χ₂₃(2)² + χ₂₃(2)³ = 4. -/
theorem localPowerFactor_K23_eight :
    zetaCoeff K23 8 = 1 + chiNat 23 2 + chiNat 23 2 ^ 2 + chiNat 23 2 ^ 3 := by
  rw [zetaCoeff_K23_eight, chiNat23_two]
  norm_num

/-- локальный степенной фактор при k = 2 для расщепляющегося q = 3:
a_9 = 1 + χ₂₃(3) + χ₂₃(3)² = 3. -/
theorem localPowerFactor_K23_nine : zetaCoeff K23 9 = 1 + chiNat 23 3 + chiNat 23 3 ^ 2 := by
  rw [zetaCoeff_K23_nine, chiNat23_three]
  norm_num

/-- локальный степенной фактор при k = 3 для расщепляющегося q = 3:
a_27 = 1 + χ₂₃(3) + χ₂₃(3)² + χ₂₃(3)³ = 4. -/
theorem localPowerFactor_K23_twentyseven :
    zetaCoeff K23 27 = 1 + chiNat 23 3 + chiNat 23 3 ^ 2 + chiNat 23 3 ^ 3 := by
  rw [zetaCoeff_K23_twentyseven, chiNat23_three]
  norm_num

end PowerCoeff23

-- =====================================================================
-- §7b. МУЛЬТИПЛИКАТИВНОСТЬ a_n: a_{m·n} = a_m·a_n при gcd(m,n) = 1
-- =====================================================================
--
-- Идеал I нормы m·n (m, n взаимно просты) единственным образом разлагается
-- в произведение I = J·K, где N(J) = m (J — произведение простых делителей
-- I с нормами, делящими m) и N(K) = n (UFD-разложение 𝓞 K23). Это даёт
-- биекцию {идеалы нормы mn} ↔ {идеалы нормы m} × {идеалы нормы n}.

namespace PowerCoeff23

/-- норма простого делителя P ∈ nf I делит норму I -/
lemma absNorm_mem_nf_dvd_absNorm {I P : Ideal (𝓞 K23)} (hI0 : I ≠ ⊥)
    (hP : P ∈ nf I) : Ideal.absNorm P ∣ Ideal.absNorm I := by
  have hfac := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hP
  exact Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hfac.2

/-- p^f | m·n, p ∤ n, p простое ⟹ p^f | m (индукция по f без v_p-механики). -/
lemma pow_prime_dvd_of_dvd_mul {p f m n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (h : p ^ f ∣ m * n) : p ^ f ∣ m := by
  by_cases hf : f = 0
  · subst f
    simp
  · have hcop : (p ^ f).Coprime n := by
      rw [Nat.coprime_pow_left_iff (by omega : 0 < f) p n]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop h

/-- p^f | a·b, gcd(a,b) = 1 ⟹ p^f | a или p^f | b. -/
lemma prime_pow_dvd_or {p f a b : ℕ} (hp : p.Prime) (hab : p ^ f ∣ a * b)
    (hcop : a.Coprime b) : p ^ f ∣ a ∨ p ^ f ∣ b := by
  by_cases hf : f = 0
  · subst f
    left
    simp
  · have hp1 : p ∣ p ^ f := by
      have hp1' : p ^ 1 ∣ p ^ f := pow_dvd_pow p (by omega : 1 ≤ f)
      simpa using hp1'
    have hpab : p ∣ a * b := dvd_trans hp1 hab
    by_cases hpa : p ∣ a
    · left
      have hpb : ¬ p ∣ b := by
        intro hpb
        exact hp.not_dvd_one (by simpa [hcop.gcd_eq_one] using (Nat.dvd_gcd hpa hpb))
      exact pow_prime_dvd_of_dvd_mul hp hpb hab
    · right
      rcases (Nat.Prime.dvd_mul hp).mp hpab with hpa2 | hpb
      · exact False.elim (hpa hpa2)
      · have hab' : p ^ f ∣ b * a := by simpa [mul_comm] using hab
        exact pow_prime_dvd_of_dvd_mul hp hpa hab'

/-- c·d = 1 в ℕ ⟹ c = 1 ∧ d = 1 -/
lemma nat_mul_eq_one {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  by_cases ha0 : a = 0
  · subst a
    norm_num at h
  · by_cases hb0 : b = 0
    · subst b
      norm_num at h
    · have ha1 : 1 ≤ a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha0)
      have hb1 : 1 ≤ b := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb0)
      constructor
      · by_contra hane
        have ha2 : 2 ≤ a := by omega
        have hge : 2 * 1 ≤ a * b := Nat.mul_le_mul ha2 hb1
        omega
      · by_contra hbne
        have hb2 : 2 ≤ b := by omega
        have hge : 1 * 2 ≤ a * b := Nat.mul_le_mul ha1 hb2
        omega

/-- p | произведение мультимножества ⟹ p делит один из элементов. -/
lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) (M : Multiset ℕ)
    (h : p ∣ M.prod) : ∃ x, x ∈ M ∧ p ∣ x := by
  induction M using Multiset.induction_on with
  | empty =>
      simp at h
      have hge : 2 ≤ p := Nat.Prime.two_le hp
      omega
  | cons x xs ih =>
      simp at h
      rcases (Nat.Prime.dvd_mul hp).mp h with hx | hxs
      · exact ⟨x, by simp, hx⟩
      · rcases ih hxs with ⟨y, hy, hpy⟩
        exact ⟨y, by simp [hy], hpy⟩

/-- если все простые делители a не делят b, то gcd(a,b) = 1 -/
lemma coprime_of_forall_prime_dvd_left {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b)
    (h : ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ b) : a.Coprime b := by
  by_contra hcop
  have hgne : a.gcd b ≠ 1 := by
    intro hg1
    apply hcop
    simpa [Nat.Coprime] using hg1
  rcases Nat.exists_prime_and_dvd hgne with ⟨p, hp, hpg⟩
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_right a b)
  exact (h p hp hpa) hpb

/-- простой делитель P идеала нормы m·n (m,n взаимно просты, I ≠ ⊥):
N(P) — p-степень (pow_inertiaDeg по under-простому), делящая m·n ⟹ N(P) | m
или N(P) | n. -/
lemma absNorm_mem_nf_dvd_of_coprime {I : Ideal (𝓞 K23)} {m n : ℕ}
    (hI0 : I ≠ ⊥) (hI : Ideal.absNorm I = m * n) (hcop : Nat.Coprime m n)
    {P : Ideal (𝓞 K23)} (hPm : P ∈ nf I) :
    Ideal.absNorm P ∣ m ∨ Ideal.absNorm P ∣ n := by
  have hfac := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hfac.2) bot_le)
  haveI : P.IsPrime := hfac.1
  haveI : NeZero P := ⟨hP0⟩
  have hNP : Ideal.absNorm P ∣ m * n := by
    simpa [hI] using (absNorm_mem_nf_dvd_absNorm hI0 hPm)
  let u : ℕ := Ideal.absNorm (P.under ℤ)
  have hup : u.Prime := Nat.absNorm_under_prime (P := P)
  haveI hlie : P.LiesOver (Ideal.span ({(u : ℤ)} : Set ℤ)) := by
    change P.LiesOver (Ideal.span ({(Ideal.absNorm (P.under ℤ) : ℤ)} : Set ℤ))
    exact Int.liesOver_span_absNorm P
  have hNpf : u ^ P.inertiaDeg ℤ = Ideal.absNorm P := Ideal.pow_inertiaDeg u P
  have hupm : u ^ P.inertiaDeg ℤ ∣ m ∨ u ^ P.inertiaDeg ℤ ∣ n := by
    exact prime_pow_dvd_or hup (by simpa [hNpf] using hNP) hcop
  rcases hupm with h | h
  · left
    simpa [hNpf] using h
  · right
    simpa [hNpf] using h

/-- «m-часть» идеала: произведение простых делителей с нормами, делящими m -/
noncomputable def partNorm (I : Ideal (𝓞 K23)) (m : ℕ) : Ideal (𝓞 K23) := by
  classical
  exact ((nf I).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m)).prod

/-- дополнение «m-части»: произведение простых делителей с нормами, НЕ делящими m -/
noncomputable def partNormComp (I : Ideal (𝓞 K23)) (m : ℕ) : Ideal (𝓞 K23) := by
  classical
  exact ((nf I).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)).prod

/-- I = (m-часть)·(дополнение) (разбиение UFD-мультимножества фильтром) -/
lemma part_mul_comp {I : Ideal (𝓞 K23)} {m : ℕ} (hI0 : I ≠ ⊥) :
    partNorm I m * partNormComp I m = I := by
  unfold partNorm partNormComp
  have hprod : (nf I).prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  calc
    ((nf I).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m)).prod *
        ((nf I).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)).prod
        = ((nf I).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m) +
            (nf I).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)).prod := by
          exact (Multiset.prod_add ((nf I).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m))
            ((nf I).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m))).symm
    _ = (nf I).prod := by rw [Multiset.filter_add_not]
    _ = I := hprod

/-- норма «m-части» и дополнения: N(J) = m, N(K) = n (для N(I) = m·n) -/
lemma absNorm_part_of_coprime {I : Ideal (𝓞 K23)} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hI0 : I ≠ ⊥) (hI : Ideal.absNorm I = m * n) (hcop : Nat.Coprime m n) :
    Ideal.absNorm (partNorm I m) = m ∧ Ideal.absNorm (partNormComp I m) = n := by
  let J := partNorm I m
  let K := partNormComp I m
  have hJK : J * K = I := by
    unfold J K
    exact part_mul_comp (m := m) hI0
  have hNm : Ideal.absNorm J ∣ m * n := by
    have hIJ : I ≤ J := by
      rw [← hJK]
      exact Ideal.mul_le_left (I := J) (J := K)
    simpa [hI] using (Ideal.absNorm_dvd_absNorm_of_le (I := J) (J := I) hIJ)
  have hNK : Ideal.absNorm K ∣ m * n := by
    have hIK : I ≤ K := by
      rw [← hJK]
      exact Ideal.mul_le_right (I := J) (J := K)
    simpa [hI] using (Ideal.absNorm_dvd_absNorm_of_le (I := K) (J := I) hIK)
  have hmnpos : 0 < m * n := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
  have hJpos : 0 < Ideal.absNorm J := by
    by_contra hz
    have hz0 : Ideal.absNorm J = 0 := by omega
    rcases (by simpa [hz0] using hNm : (0 : ℕ) ∣ m * n) with ⟨c, hc⟩
    exact (ne_of_gt hmnpos) (by simpa using hc)
  have hKpos : 0 < Ideal.absNorm K := by
    by_contra hz
    have hz0 : Ideal.absNorm K = 0 := by omega
    rcases (by simpa [hz0] using hNK : (0 : ℕ) ∣ m * n) with ⟨c, hc⟩
    exact (ne_of_gt hmnpos) (by simpa using hc)
  have hJsup : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm J → p ∣ m := by
    intro p hp hpd
    have hJeq : Ideal.absNorm J =
        (((nf I).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m)).map Ideal.absNorm).prod := by
      unfold J partNorm
      exact absNorm_multiset_prod ((nf I).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m))
    rcases prime_dvd_multiset_prod hp (((nf I).filter (fun P : Ideal (𝓞 K23) =>
      Ideal.absNorm P ∣ m)).map Ideal.absNorm) (by simpa [hJeq] using hpd) with ⟨y, hy, hpy⟩
    rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hxN : Ideal.absNorm x ∣ m := (Multiset.mem_filter.mp hx).2
    exact dvd_trans hpy hxN
  have hJcop : (Ideal.absNorm J).Coprime n := by
    refine coprime_of_forall_prime_dvd_left hJpos (Nat.pos_of_ne_zero hn) ?_
    intro p hp hpa hpb
    exact hp.not_dvd_one (by simpa [hcop.gcd_eq_one] using (Nat.dvd_gcd (hJsup p hp hpa) hpb))
  have hJm : Ideal.absNorm J ∣ m := Nat.Coprime.dvd_of_dvd_mul_right hJcop hNm
  have hKsup : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm K → p ∣ n := by
    intro p hp hpd
    have hKeq : Ideal.absNorm K =
        (((nf I).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)).map Ideal.absNorm).prod := by
      unfold K partNormComp
      exact absNorm_multiset_prod ((nf I).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m))
    rcases prime_dvd_multiset_prod hp (((nf I).filter (fun P : Ideal (𝓞 K23) =>
      ¬ Ideal.absNorm P ∣ m)).map Ideal.absNorm) (by simpa [hKeq] using hpd) with ⟨y, hy, hpy⟩
    rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx1 : x ∈ nf I := (Multiset.mem_filter.mp hx).1
    have hx2 : ¬ Ideal.absNorm x ∣ m := (Multiset.mem_filter.mp hx).2
    rcases absNorm_mem_nf_dvd_of_coprime hI0 hI hcop hx1 with hxm | hxn
    · exact False.elim (hx2 hxm)
    · exact dvd_trans hpy hxn
  have hKcop : (Ideal.absNorm K).Coprime m := by
    refine coprime_of_forall_prime_dvd_left hKpos (Nat.pos_of_ne_zero hm) ?_
    intro p hp hpa hpb
    exact hp.not_dvd_one (by simpa [hcop.gcd_eq_one] using (Nat.dvd_gcd hpb (hKsup p hp hpa)))
  have hKn : Ideal.absNorm K ∣ n := by
    have hNK' : Ideal.absNorm K ∣ n * m := by simpa [mul_comm] using hNK
    exact Nat.Coprime.dvd_of_dvd_mul_right hKcop hNK'
  have hJK' : Ideal.absNorm J * Ideal.absNorm K = m * n := by
    calc
      Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm (J * K) := (map_mul Ideal.absNorm J K).symm
      _ = Ideal.absNorm I := by rw [hJK]
      _ = m * n := hI
  constructor
  · change Ideal.absNorm J = m
    rcases hJm with ⟨c, hc⟩
    rcases hKn with ⟨d, hd⟩
    have hcd : c * d = 1 := by
      have hcalc : (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = Ideal.absNorm J * Ideal.absNorm K := by
        calc
          (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = (Ideal.absNorm J * c) * (Ideal.absNorm K * d) := by ring
          _ = m * n := by rw [hc, hd]
          _ = Ideal.absNorm J * Ideal.absNorm K := hJK'.symm
      exact Nat.mul_left_cancel (Nat.mul_pos hJpos hKpos) (by simpa using hcalc)
    have hc1 : c = 1 := (nat_mul_eq_one hcd).1
    rw [hc, hc1, mul_one]
  · change Ideal.absNorm K = n
    rcases hJm with ⟨c, hc⟩
    rcases hKn with ⟨d, hd⟩
    have hcd : c * d = 1 := by
      have hcalc : (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = Ideal.absNorm J * Ideal.absNorm K := by
        calc
          (Ideal.absNorm J * Ideal.absNorm K) * (c * d) = (Ideal.absNorm J * c) * (Ideal.absNorm K * d) := by ring
          _ = m * n := by rw [hc, hd]
          _ = Ideal.absNorm J * Ideal.absNorm K := hJK'.symm
      exact Nat.mul_left_cancel (Nat.mul_pos hJpos hKpos) (by simpa using hcalc)
    have hd1 : d = 1 := (nat_mul_eq_one hcd).2
    rw [hd, hd1, mul_one]

/-- МУЛЬТИПЛИКАТИВНОСТЬ a_n (W-D2-инфраструктура): число целых идеалов нормы
m·n равно произведению чисел идеалов норм m и n при gcd(m,n) = 1.
(Доказательство: биекция {идеалы нормы mn} ↔ {идеалы нормы m}×{идеалы нормы n}
через UFD-разложение; ниже `aK_mul` — top-level алиас.) -/
theorem aK_mul_of_coprime (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    aK K23 (m * n) = aK K23 m * aK K23 n := by
  classical
  unfold aK
  let S0 := {I : Ideal (𝓞 K23) // Ideal.absNorm I = m * n}
  let S1 := {I : Ideal (𝓞 K23) // Ideal.absNorm I = m}
  let S2 := {I : Ideal (𝓞 K23) // Ideal.absNorm I = n}
  haveI hF0 : Fintype S0 :=
    Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K23) (m * n))
  haveI hF1 : Fintype S1 :=
    Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K23) m)
  haveI hF2 : Fintype S2 :=
    Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K23) n)
  let hleft : S0 → S1 × S2 := fun I =>
    ⟨⟨partNorm I.1 m, (absNorm_part_of_coprime hm hn (ne_bot_of_absNorm (mul_ne_zero hm hn) I.2) I.2 hcop).1⟩,
     ⟨partNormComp I.1 m, (absNorm_part_of_coprime hm hn (ne_bot_of_absNorm (mul_ne_zero hm hn) I.2) I.2 hcop).2⟩⟩
  let hright : S1 × S2 → S0 := fun JK =>
    ⟨JK.1.1 * JK.2.1, by rw [map_mul, JK.1.2, JK.2.2]⟩
  have hleft_inv (I : S0) : hright (hleft I) = I := by
    apply Subtype.ext
    dsimp [hleft, hright]
    exact part_mul_comp (m := m) (ne_bot_of_absNorm (mul_ne_zero hm hn) I.2)
  have hright_inv (JK : S1 × S2) : hleft (hright JK) = JK := by
    rcases JK with ⟨⟨J, hJ⟩, ⟨K, hK⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      dsimp [hleft, hright]
      -- цель: partNorm (J*K) m = J: nf (J*K) = nf J + nf K, фильтр оставляет nf J
      have hJ0 : J ≠ ⊥ := ne_bot_of_absNorm hm hJ
      have hK0 : K ≠ ⊥ := ne_bot_of_absNorm hn hK
      have hM : nf (J * K) = nf J + nf K := UniqueFactorizationMonoid.normalizedFactors_mul hJ0 hK0
      unfold partNorm
      calc
        ((nf (J * K)).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m)).prod
            = ((nf J + nf K).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m)).prod := by
                rw [hM]
        _ = (((nf J).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m)) +
            ((nf K).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m))).prod := by
                rw [Multiset.filter_add]
        _ = ((nf J).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m)).prod := by
                have hKnil : (nf K).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m) = 0 :=
                  Multiset.filter_eq_nil.mpr (by
                    intro x hx
                    have hxN : Ideal.absNorm x ∣ n :=
                      dvd_trans (absNorm_mem_nf_dvd_absNorm hK0 hx) (by simpa [hK] : Ideal.absNorm K ∣ n)
                    intro hxm
                    have hx' : Ideal.absNorm x ∣ m.gcd n := Nat.dvd_gcd hxm hxN
                    have hx1 : x ≠ ⊤ := ((Ideal.mem_normalizedFactors_iff (I := K) hK0).mp hx).1.ne_top
                    have hx2 : Ideal.absNorm x = 1 := by
                      rw [hcop.gcd_eq_one] at hx'
                      exact (Nat.eq_one_of_dvd_one hx')
                    exact hx1 (Ideal.absNorm_eq_one_iff.mp hx2))
                rw [hKnil, add_zero]
        _ = J := by
                have hJf : (nf J).filter (fun P : Ideal (𝓞 K23) => Ideal.absNorm P ∣ m) = nf J := by
                  exact Multiset.filter_eq_self.mpr (by
                    intro x hx
                    exact dvd_trans (absNorm_mem_nf_dvd_absNorm hJ0 hx) (by simpa [hJ] : Ideal.absNorm J ∣ m))
                rw [hJf]
                exact (Ideal.prod_normalizedFactors_eq_self hJ0)
    · apply Subtype.ext
      dsimp [hleft, hright]
      have hJ0 : J ≠ ⊥ := ne_bot_of_absNorm hm hJ
      have hK0 : K ≠ ⊥ := ne_bot_of_absNorm hn hK
      have hM : nf (J * K) = nf J + nf K := UniqueFactorizationMonoid.normalizedFactors_mul hJ0 hK0
      unfold partNormComp
      calc
        ((nf (J * K)).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)).prod
            = ((nf J + nf K).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)).prod := by
                rw [hM]
        _ = (((nf J).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)) +
            ((nf K).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m))).prod := by
                rw [Multiset.filter_add]
        _ = ((nf K).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m)).prod := by
                have hJnil : (nf J).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m) = 0 :=
                  Multiset.filter_eq_nil.mpr (by
                    intro x hx
                    have hxN : Ideal.absNorm x ∣ m :=
                      dvd_trans (absNorm_mem_nf_dvd_absNorm hJ0 hx) (by simpa [hJ] : Ideal.absNorm J ∣ m)
                    intro hxm
                    exact hxm hxN)
                rw [hJnil, zero_add]
        _ = K := by
                have hKf : (nf K).filter (fun P : Ideal (𝓞 K23) => ¬ Ideal.absNorm P ∣ m) = nf K := by
                  exact Multiset.filter_eq_self.mpr (by
                    intro x hx
                    have hxN : Ideal.absNorm x ∣ n :=
                      dvd_trans (absNorm_mem_nf_dvd_absNorm hK0 hx) (by simpa [hK] : Ideal.absNorm K ∣ n)
                    intro hxm
                    have hx' : Ideal.absNorm x ∣ m.gcd n := Nat.dvd_gcd hxm hxN
                    have hx1 : x ≠ ⊤ := ((Ideal.mem_normalizedFactors_iff (I := K) hK0).mp hx).1.ne_top
                    have hx2 : Ideal.absNorm x = 1 := by
                      rw [hcop.gcd_eq_one] at hx'
                      exact (Nat.eq_one_of_dvd_one hx')
                    exact hx1 (Ideal.absNorm_eq_one_iff.mp hx2))
                rw [hKf]
                exact (Ideal.prod_normalizedFactors_eq_self hK0)
  -- счёт: Nat.card S0 = Fintype.card S0 = card (S1 × S2) = card S1 * card S2
  calc
    Nat.card S0 = Fintype.card S0 := Nat.card_eq_fintype_card
    _ = Fintype.card (S1 × S2) := by
      refine Fintype.card_congr ?_
      refine { toFun := hleft, invFun := hright, left_inv := hleft_inv, right_inv := hright_inv }
    _ = Fintype.card S1 * Fintype.card S2 := Fintype.card_prod S1 S2
    _ = Nat.card S1 * Nat.card S2 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end PowerCoeff23

/-- МУЛЬТИПЛИКАТИВНОСТЬ a_n (top-level алиас для AnalyticCoeff23): a_{m·n} =
a_m·a_n при gcd(m,n) = 1 и m,n ≠ 0. -/
theorem aK_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    aK K23 (m * n) = aK K23 m * aK K23 n :=
  PowerCoeff23.aK_mul_of_coprime m n hm hn hcop

-- =====================================================================
-- §9. Коэффициентная лемма coeffIdentityK23: формулировки и редукции
-- =====================================================================

/-- КОЭФФИЦИЕНТНАЯ ЛЕММА (цель W-D2/E-A): a_n(ζ_K23) = Σ_{d | n} χ₂₃(d) для n ≠ 0. -/
def coeffIdentityK23 : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K23 n = ∑ d ∈ n.divisors, chiNat 23 d

/-- вариант в форме свёртки Дирихле (равносилен `coeffIdentityK23`). -/
def coeffIdentityK23_conv : Prop :=
  ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K23 n = dirichletConv 23 n

/-- равносильность двух формулировок коэффициентной леммы
(`dirichletConv_eq_divisorSum`: свёртка 1⍟χ — в точности сумма по делителям). -/
lemma coeffIdentityK23_iff_conv : coeffIdentityK23 ↔ coeffIdentityK23_conv := by
  unfold coeffIdentityK23 coeffIdentityK23_conv
  constructor
  · intro h n hn
    rw [dirichletConv_eq_divisorSum (p := 23) n]
    exact h hn
  · intro h n hn
    rw [← dirichletConv_eq_divisorSum (p := 23) n]
    exact h hn

/-- Σ_{d | 1} χ₂₃(d) = 1 (правые части при n = 1). -/
lemma divisorSumChiNat23_one : ∑ d ∈ (1 : ℕ).divisors, chiNat 23 d = (1 : ℂ) := by
  simp [chiNat]

/-- ПЕРВЫЙ доказанный случай коэффициентной леммы: n = 1 (БЕЗУСЛОВНО). -/
theorem coeffIdentityK23_at_one {n : ℕ} (hn : n = 1) :
    zetaCoeff K23 n = ∑ d ∈ n.divisors, chiNat 23 d := by
  subst n
  rw [zetaCoeff_one, divisorSumChiNat23_one]

/-- локальные факторы из коэффициентной леммы: a_{q^k} = 1 + χ(q) + … + χ(q)^k
для простого q (Σ_{d | q^k} χ(d) = Σ_{i=0}^k χ(q)^i через `Nat.sum_divisors_prime_pow`). -/
theorem localFactor_K23_of_coeffIdentity (h : coeffIdentityK23)
    {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    zetaCoeff K23 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 23 q) ^ i := by
  have hk : q ^ k ≠ 0 := pow_ne_zero k hq.ne_zero
  rw [h hk]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact chiNat_pow 23 q i

/-- расщеплённое простое (χ(q) = 1): a_{q^k} = k + 1. -/
theorem localFactor_split_K23_of_coeffIdentity (h : coeffIdentityK23)
    {q : ℕ} (hq : Nat.Prime q) (hχ : chiNat 23 q = (1 : ℂ)) (k : ℕ) :
    zetaCoeff K23 (q ^ k) = (k + 1 : ℂ) := by
  rw [localFactor_K23_of_coeffIdentity h hq k]
  simp [hχ]

/-- инертное простое (χ(q) = −1): a_{q^k} = Σ_{i=0}^k (−1)^i = (1+(−1)^k)/2. -/
theorem localFactor_inert_K23_of_coeffIdentity (h : coeffIdentityK23)
    {q : ℕ} (hq : Nat.Prime q) (hχ : chiNat 23 q = (-1 : ℂ)) (k : ℕ) :
    zetaCoeff K23 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i := by
  rw [localFactor_K23_of_coeffIdentity h hq k]
  simp [hχ]

/-- разветвлённое q = 23 (χ(23) = 0): a_{23^k} = 1. -/
theorem localFactor_ramified_K23_of_coeffIdentity (h : coeffIdentityK23) (k : ℕ) :
    zetaCoeff K23 (23 ^ k) = (1 : ℂ) := by
  rw [localFactor_K23_of_coeffIdentity h (by decide : Nat.Prime 23) k]
  rw [chiNat23_twentythree]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [pow_succ]

-- =====================================================================
-- §10. ζ-сборка: совпадение коэффициентов ⟹ ζ_K23 = ζ·L(χ₂₃) на Re s > 1
-- =====================================================================

/-- КОНКРЕТИЗАЦИЯ p = 23, K = K23 (цель W-D3 для K23): из коэффициентного
тождества (форма свёртки) ζ_K23(s) = ζ(s)·L(s,χ₂₃) при Re s > 1. -/
theorem zetaK23_eq_riemannZeta_mul_LFunction_of_coeff
    (hcoeff : ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K23 n = dirichletConv 23 n)
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K23 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s :=
  dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff (p := 23) (K := K23) hcoeff hs

/-- инстанциация формулировки-цели `AnalyticL.zetaFactorGoal` (E-B(а)/E-A) для
p = 23, K = K23 (гипотеза discr K23 = −23 доказана в WitnessP23: `discr_K23`). -/
theorem zetaFactorGoal_K23_of_coeff
    (hcoeff : ∀ {n : ℕ}, n ≠ 0 → zetaCoeff K23 n = dirichletConv 23 n) :
    AnalyticL.zetaFactorGoal 23 K23 := by
  intro _hd s hs
  exact zetaK23_eq_riemannZeta_mul_LFunction_of_coeff hcoeff hs

/-- ζ_K23 = ζ·L(χ₂₃) на Re s > 1 из коэффициентной леммы (форма Σ_{d|n}). -/
theorem zetaK23_factor_of_coeffIdentity (h : coeffIdentityK23) {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K23 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 23) s := by
  exact zetaK23_eq_riemannZeta_mul_LFunction_of_coeff (coeffIdentityK23_iff_conv.mp h) hs

/-- проверка типизируемости финальной сборки (Prop-форма цели E-B(а)): -/
example (h : coeffIdentityK23) : AnalyticL.zetaFactorGoal 23 K23 :=
  zetaFactorGoal_K23_of_coeff (coeffIdentityK23_iff_conv.mp h)

-- SECTION_SEP

end AnalyticCoeff23
