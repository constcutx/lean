import analytic_factor
import analytic_special7
import param_ground
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# param_power.lean — ОБЩИЙ UFD/ИДЕАЛЬНЫЙ ПОРТ СЧЁТА a_n = #{идеалы нормы n}
(namespace `ParamPower`; mathlib @5aedf732; проект ath/lean; 0 sorry/axiom/admit/unsafe)

ПОРТ механики PowerCoeff7 (coeff_identity7_final.lean §0c; тот же код в
AnalyticCoeff.PowerCoeff — K11 — и PowerCoeff23) на ПРОИЗВОЛЬНОЕ NumberField K:
замена `Ideal (𝓞 K7)` ↦ `Ideal (𝓞 K)`. Механика полностью абстрактна
(param_audit.lean, вывод (iv)): в доказательствах НЕ используются свойства
конкретного поля — только UFD-структура мультимножества простых множителей
идеала дедекиндовой области 𝓞 K (`normalizedFactors`), нормы, `LiesOver`-над ℤ
и мощности. Новой математики ноль: дословный перенос (локальные биндеры с
именем K в `mul_decomp`/`ideal_eq_of_mul_eq` переименованы в Kp, чтобы не
затенять переменную секции K).

РЕЗУЛЬТАТ (все теоремы параметрические по K [Field K] [NumberField K];
«данные о поведении q в K» — явные гипотезы-интерфейсы, в конвейерах их
доказывала KD-классификация для конкретных полей):

  namespace ParamPower.PowerCoeff — ОБЩИЙ UFD-СЧЁТ:
  * `aK_inert_pow_general`        : инертное q (один простой P над (q), N(P)=q^2):
                                     aK K (q^(2j)) = 1            (1 идеал P^j)
  * `aK_inert_pow_odd_general`    : aK K (q^(2j+1)) = 0          (идеалов нет)
  * `zetaCoeff_inert_pow_general` : zetaCoeff K (q^k) = (1+(-1)^k)/2
  * `aK_ramified_pow_general`     : разветвлённое q (один P над (q), N(P)=q):
                                     aK K (q^k) = 1              (единственный P^k)
  * `aK_split_pow_general`        : расщеплённое q (A != B простые над (q),
                                     N(A)=N(B)=q): aK K (q^k) = k+1
                                     (ровно k+1 идеалов A^i*B^(k-i), i=0..k)
  * `aK_mul_of_coprime_general`   : gcd(m,n)=1, m,n != 0 ⟹
                                     aK K (m*n) = aK K m * aK K n
                                     (биекция {N = m*n} ↔ {N = m} × {N = n}
                                     через m-часть/дополнение UFD-разложения:
                                     `mul_decomp` / `ideal_eq_of_mul_eq`)

  §5 (namespace ParamPower): ЛОКАЛЬНЫЕ χ-ФОРМУЛЫ ДЛЯ K_p = ParamGround.KP p
  (K_p = ℚ(omega_p), f_p = X²−X+c_p, c_p = (p+1)/4, p простое, p % 4 = 3):
  * `aK_pow_split`    : данные расщепления q в K_p (их даст param_kd при
                         (q/p) = 1, т.е. когда у f_p есть корень mod q)
                         ⟹ aK (KP p) (q^k) = k+1
  * `aK_pow_inert`    : данные инерции q в K_p (param_kd при (q/p) = −1)
                         ⟹ aK (KP p) (q^k) = 1 при Even k, 0 при нечётном k
  * `aK_pow_ramified` : данные разветвления q = p (param_kd: f_p mod p = (X−r)²)
                         ⟹ aK (KP p) (p^k) = 1
  * `zetaCoeff_pow_inert` : ζ-форма инерции: zetaCoeff (KP p) (q^k) = (1+(−1)^k)/2
  Данные передаются гипотезами в сигнатурах `*_general`; финальную χ-сборку
  (аналог `localPowerCoeff_general` конвейеров: zetaCoeff K (q^k) =
  ∑_{i=0}^k chiNat p q^i через дихотомию legendreSym + QR-мост) делает
  param_identity.lean.

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . param_power.lean
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticFactor
open ParamGround

namespace ParamPower

-- =====================================================================
-- §1–§4. ОБЩИЙ UFD-СЧЁТ идеалов нормы q^k (порт coeff_identity7_final.lean
--         §0c `PowerCoeff7`: 𝓞 K7 ↦ 𝓞 K; результаты *_general)
-- =====================================================================
namespace PowerCoeff

variable {K : Type*} [Field K] [NumberField K]

/-- сокращение: normalizedFactors (UFD-разложение) целого идеала 𝓞 K -/
abbrev nf (I : Ideal (𝓞 K)) : Multiset (Ideal (𝓞 K)) :=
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
lemma absNorm_multiset_prod (M : Multiset (Ideal (𝓞 K))) :
    Ideal.absNorm M.prod = (M.map Ideal.absNorm).prod := by
  exact map_multiset_prod Ideal.absNorm M

/-- идеал ненулевой нормы отличен от ⊥ -/
lemma ne_bot_of_absNorm {I : Ideal (𝓞 K)} {m : ℕ} (hm : m ≠ 0)
    (hI : Ideal.absNorm I = m) : I ≠ ⊥ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- 1 < q для простого q -/
lemma prime_one_lt {q : ℕ} (hq : q.Prime) : 1 < q :=
  lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)

/-- простой делитель идеала нормы q^k лежит над (q):
absNorm (P ∩ ℤ) — простое число, делящее absNorm P ∣ absNorm I = q^k,
значит равно q, и (по свойству "under") P.LiesOver (q). -/
lemma liesOver_of_mem_nf_of_absNorm {I : Ideal (𝓞 K)} {q k : ℕ}
    (hq : q.Prime) (hI : Ideal.absNorm I = q ^ k) {P : Ideal (𝓞 K)}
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
    dvd_trans (Int.absNorm_under_dvd_absNorm (S := 𝓞 K) P) hNP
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
lemma eq_pow_of_single_factor {I : Ideal (𝓞 K)} {q d k : ℕ} (hq : 1 < q)
    (P : Ideal (𝓞 K)) (hPnorm : Ideal.absNorm P = q ^ d)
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
lemma ideal_eq_pow_ramified {q k : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K))
    (hPnorm : Ideal.absNorm P = q) {I : Ideal (𝓞 K)}
    (hI : Ideal.absNorm I = q ^ k) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ k := by
  have hPnorm1 : Ideal.absNorm P = q ^ 1 := by simpa using hPnorm
  rcases eq_pow_of_single_factor (q := q) (d := 1) (k := k) hq P hPnorm1 hI hPm with ⟨c, hc, hIeq⟩
  have hck : c = k := by omega
  rw [hck] at hIeq
  exact hIeq

/-- инертный случай (N(P) = q²), чётная степень: идеал нормы q^{2j} равен P^j. -/
lemma ideal_eq_pow_inert_even {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K)}
    (hI : Ideal.absNorm I = q ^ (2 * j)) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ j := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j) hq P hPnorm hI hPm with ⟨c, hc, hIeq⟩
  have hcj : c = j := by omega
  rw [hcj] at hIeq
  exact hIeq

/-- инертный случай, нечётная степень: идеалов нормы q^{2j+1} нет. -/
lemma no_ideal_inert_odd {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K)}
    (hI : Ideal.absNorm I = q ^ (2 * j + 1)) (hPm : ∀ Q ∈ nf I, Q = P) : False := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j + 1) hq P hPnorm hI hPm with ⟨c, hc, _⟩
  omega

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

/-- инертное простое q (единственный простой P над (q), N(P) = q²):
ровно один идеал нормы q^{2j}: P^j. -/
theorem aK_inert_pow_general {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K (q ^ (2 * j)) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K) // Ideal.absNorm I = q ^ (2 * j)}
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
theorem aK_inert_pow_odd_general {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K (q ^ (2 * j + 1)) = 0 := by
  unfold aK
  have hEmpty : IsEmpty {I : Ideal (𝓞 K) // Ideal.absNorm I = q ^ (2 * j + 1)} := by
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
theorem aK_ramified_pow_general {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 K)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK K (q ^ k) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K) // Ideal.absNorm I = q ^ k}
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

/-- общая ζ-форма для инертного q: zetaCoeff K (q^k) = (1+(−1)^k)/2
(1 при чётном k — единственный идеал, 0 при нечётном). -/
theorem zetaCoeff_inert_pow_general {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff K (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  unfold zetaCoeff
  rcases Nat.even_or_odd k with h | h
  · rcases h with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    rw [aK_inert_pow_general hq P hPnorm hPcover j]
    norm_num
  · rcases h with ⟨j, hj⟩
    rw [hj]
    rw [aK_inert_pow_odd_general hq P hPnorm hPcover j]
    norm_num
    have h1 : (-1 : ℂ) ^ (2 * j) = 1 := by
      rw [pow_mul]
      norm_num
    have hneg : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, h1]
      norm_num
    rw [hneg]
    norm_num

/-- X^m ⊆ X для m ≥ 1 -/
lemma pow_ideal_le_self {X : Ideal (𝓞 K)} {m : ℕ} (hm : 1 ≤ m) : X ^ m ≤ X := by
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
lemma prime_le_of_pow_le {P X : Ideal (𝓞 K)} (hP : P.IsPrime) {m : ℕ} (hm : 1 ≤ m)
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
lemma pow_eq_imp_eq {A B : Ideal (𝓞 K)} (hApr : A.IsPrime) (hBpr : B.IsPrime)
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
lemma cand_pow_ne {A B : Ideal (𝓞 K)} {i j k : ℕ} (hij : i < j) (hjk : j ≤ k)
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
lemma absNorm_pow_mul {A B : Ideal (𝓞 K)} {q i j : ℕ} (hAn : Ideal.absNorm A = q)
    (hBn : Ideal.absNorm B = q) : Ideal.absNorm (A ^ i * B ^ j) = q ^ (i + j) := by
  rw [map_mul, map_pow, map_pow, hAn, hBn]
  rw [← pow_add]

/-- мультимножество идеалов, все элементы которого равны A или B:
произведение = A^i·B^{(card−i)} для некоторого i ≤ card. -/
lemma multiset_prod_two_color {M : Multiset (Ideal (𝓞 K))} {A B : Ideal (𝓞 K)}
    (hM : ∀ Q ∈ M, Q = A ∨ Q = B) :
    ∃ i ≤ M.card, M.prod = A ^ i * B ^ (M.card - i) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons Q s ih =>
      have hQs : Q = A ∨ Q = B := hM Q (by simp)
      have hcard : (Q ::ₘ s).card = s.card + 1 := by simp
      rcases hQs with hQA | hQB
      · rcases ih (fun y hy => hM y (by simp [hy])) with ⟨i, hi, hs⟩
        refine ⟨i + 1, ?_, ?_⟩
        · simp
          omega
        · have hE : s.card - i = (s.card + 1) - (i + 1) := by omega
          have ha : A * A ^ i = A ^ (i + 1) := (pow_succ' A i).symm
          calc
            (Q ::ₘ s).prod = Q * s.prod := by rw [Multiset.prod_cons]
            _ = A * (A ^ i * B ^ (s.card - i)) := by rw [hQA, hs]
            _ = A * A ^ i * B ^ (s.card - i) := by rw [mul_assoc]
            _ = A ^ (i + 1) * B ^ (s.card - i) := by rw [ha]
            _ = A ^ (i + 1) * B ^ ((s.card + 1) - (i + 1)) := by rw [hE]
            _ = A ^ (i + 1) * B ^ ((Q ::ₘ s).card - (i + 1)) := by rw [← hcard]
      · rcases ih (fun y hy => hM y (by simp [hy])) with ⟨i, hi, hs⟩
        refine ⟨i, ?_, ?_⟩
        · simp
          omega
        · have hE : (s.card - i) + 1 = (s.card + 1) - i := by omega
          have hb : B * B ^ (s.card - i) = B ^ ((s.card - i) + 1) :=
            (pow_succ' B (s.card - i)).symm
          calc
            (Q ::ₘ s).prod = Q * s.prod := by rw [Multiset.prod_cons]
            _ = B * (A ^ i * B ^ (s.card - i)) := by rw [hQB, hs]
            _ = A ^ i * (B * B ^ (s.card - i)) := by ac_rfl
            _ = A ^ i * B ^ ((s.card - i) + 1) := by rw [hb]
            _ = A ^ i * B ^ ((s.card + 1) - i) := by rw [hE]
            _ = A ^ i * B ^ ((Q ::ₘ s).card - i) := by rw [← hcard]

/-- расщеплённое q: идеал I нормы q^k с простыми делителями ⊆ {A, B}
равен A^i·B^{k−i} для некоторого i ≤ k (покрытие кандидатами). -/
lemma eq_pow_mul_candidates {I : Ideal (𝓞 K)} {q k : ℕ} (hq : 1 < q)
    (A B : Ideal (𝓞 K)) (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hI : Ideal.absNorm I = q ^ k)
    (hM : ∀ Q ∈ nf I, Q = A ∨ Q = B) :
    ∃ i ≤ k, I = A ^ i * B ^ (k - i) := by
  by_cases hk0 : k = 0
  · subst k
    have hI1 : I = ⊤ := Ideal.absNorm_eq_one_iff.mp hI
    refine ⟨0, by simp, ?_⟩
    simp [hI1]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k (by omega)) hI
    let M := nf I
    have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
    rcases multiset_prod_two_color (M := M) (A := A) (B := B) hM with ⟨i, hi, hMprod⟩
    have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
      intro Q hQm
      rcases hM Q hQm with hQA | hQB
      · rw [hQA]
        exact hAnorm
      · rw [hQB]
        exact hBnorm
    have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
      rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
      · rw [Multiset.card_map]
      · intro y hy
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hN x hx
    have hpow : q ^ M.card = q ^ k := by
      calc
        q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
        _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
        _ = Ideal.absNorm I := by rw [hprod]
        _ = q ^ k := hI
    have hcard : M.card = k := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
    refine ⟨i, by omega, ?_⟩
    calc
      I = M.prod := hprod.symm
      _ = A ^ i * B ^ (M.card - i) := hMprod
      _ = A ^ i * B ^ (k - i) := by rw [hcard]

/-- расщеплённое простое q (два простых идеала A, B нормы q, A ≠ B):
ровно k+1 идеалов нормы q^k — A^i·B^{k−i}, i = 0..k. -/
theorem aK_split_pow_general {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) (k : ℕ) :
    aK K (q ^ k) = k + 1 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K) // Ideal.absNorm I = q ^ k}
  have hA0 : A ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hAnorm
  have hB0 : B ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hBnorm
  let cand : Fin (k + 1) → S := fun i =>
    ⟨A ^ i.val * B ^ (k - i.val), by
      have hik : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      calc
        Ideal.absNorm (A ^ i.val * B ^ (k - i.val)) = q ^ (i.val + (k - i.val)) :=
          absNorm_pow_mul hAnorm hBnorm (i := i.val) (j := (k - i.val))
        _ = q ^ k := by
          congr 1
          omega⟩
  have hcov : ∀ w : S, ∃ i : Fin (k + 1), w = cand i := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = A ∨ Q = B := by
      intro Q hQm
      exact hcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    rcases eq_pow_mul_candidates (q := q) (k := k) (prime_one_lt hq) A B hAnorm
      hBnorm hI hPm with ⟨i, hik, hIeq⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    apply Subtype.ext
    exact hIeq
  have hcand_inj : Function.Injective cand := by
    intro i j hij
    by_contra hne
    have hvne : i.val ≠ j.val := by
      intro hv
      exact hne (Fin.ext hv)
    have hval : A ^ i.val * B ^ (k - i.val) = A ^ j.val * B ^ (k - j.val) := by
      exact congrArg Subtype.val hij
    have hik : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    by_cases hlt : i.val < j.val
    · exact False.elim (cand_pow_ne (i := i.val) (j := j.val) (k := k) hlt hjk hA0
        hB0 hAB hApr hBpr hval)
    · have hgt : j.val < i.val := by omega
      exact False.elim (cand_pow_ne (i := j.val) (j := i.val) (k := k) hgt hik hA0
        hB0 hAB hApr hBpr hval.symm)
  let e : S ≃ Fin (k + 1) :=
    { toFun := fun w => Classical.choose (hcov w)
      invFun := cand
      left_inv := by
        intro w
        exact (Classical.choose_spec (hcov w)).symm
      right_inv := by
        intro i
        exact hcand_inj ((Classical.choose_spec (hcov (cand i))).symm) }
  calc
    aK K (q ^ k) = Nat.card S := by rfl
    _ = Nat.card (Fin (k + 1)) := Nat.card_congr e
    _ = k + 1 := by
      rw [Nat.card_eq_fintype_card]
      simp

/-- IsPrime-свидетель для простого идеала над q из KD-классификации -/
lemma isPrime_of_primesOver {q : ℕ} (Q : (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K)) :
    (Q : Ideal (𝓞 K)).IsPrime := Q.2.1

-- ---------------------------------------------------------------------
-- МУЛЬТИПЛИКАТИВНОСТЬ a_n: gcd(m,n) = 1 ⟹ a_{m·n} = a_m · a_n
-- (биекция {идеалы нормы mn} ↔ {идеалы нормы m} × {идеалы нормы n} через
-- UFD-разложение и «m-часть» идеала; порт §10 analytic_coeff.lean)
-- ---------------------------------------------------------------------

/-- (P ∩ ℤ)-норма: натуральное простое число под простым идеалом P -/
abbrev underNum (P : Ideal (𝓞 K)) : ℕ := Ideal.absNorm (P.under ℤ)

/-- u(P) простое для простого ненулевого P -/
lemma underNum_prime (P : Ideal (𝓞 K)) [P.IsPrime] [NeZero P] : (underNum P).Prime := by
  simpa [underNum] using (Nat.absNorm_under_prime (P := P))

/-- u(P) | N(P) -/
lemma underNum_dvd_absNorm (P : Ideal (𝓞 K)) : underNum P ∣ Ideal.absNorm P := by
  simpa [underNum] using (Int.absNorm_under_dvd_absNorm (S := 𝓞 K) P)

/-- N(P) = u(P)^{inertiaDeg}: норма простого идеала — степень под-простота -/
lemma absNorm_eq_underNum_pow (P : Ideal (𝓞 K)) [P.IsPrime] :
    Ideal.absNorm P = underNum P ^ P.inertiaDeg ℤ := by
  exact (Ideal.pow_inertiaDeg (p := underNum P) (P := P)).symm

/-- простое p делит произведение мультимножества натуральных чисел
⟹ делит один из сомножителей -/
lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) {M : Multiset ℕ} (h : p ∣ M.prod) :
    ∃ a ∈ M, p ∣ a := by
  induction M using Multiset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using h))
  | cons a s ih =>
      rw [Multiset.prod_cons] at h
      rcases hp.dvd_mul.mp h with hpa | hps
      · exact ⟨a, by simp, hpa⟩
      · rcases ih hps with ⟨b, hb, hpb⟩
        exact ⟨b, by simp [hb], hpb⟩

/-- фильтр по предикату, истинному на всех элементах, — всё мультимножество -/
lemma mset_filter_all {α : Type*} (p : α → Prop) [DecidablePred p] (s : Multiset α)
    (h : ∀ x ∈ s, p x) : s.filter p = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hpa : p a := h a (by simp)
      simp [hpa, ih (fun x hx => h x (by simp [hx]))]

/-- фильтр по предикату, ложному на всех элементах, — пусто -/
lemma mset_filter_none {α : Type*} (p : α → Prop) [DecidablePred p] (s : Multiset α)
    (h : ∀ x ∈ s, ¬ p x) : s.filter p = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hpa : ¬ p a := h a (by simp)
      simp [hpa, ih (fun x hx => h x (by simp [hx]))]

/-- простой делитель P идеала I (I ≠ ⊥): u(P) | N(I) -/
lemma underNum_dvd_absNorm_of_mem_nf {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥)
    {P : Ideal (𝓞 K)} (hPm : P ∈ nf I) :
    underNum P ∣ Ideal.absNorm I := by
  have hP := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  exact dvd_trans (underNum_dvd_absNorm P)
    (Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hP.2)

/-- Q ∈ nf X (N(X) = n), gcd(m,n) = 1: u(Q) ∤ m (иначе u | m и u | n) -/
lemma underNum_not_dvd_of_mem_nf {m n : ℕ} (hn : n ≠ 0)
    {X : Ideal (𝓞 K)} (hX : Ideal.absNorm X = n)
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ nf X) (hcop : Nat.Coprime m n) :
    ¬ underNum Q ∣ m := by
  intro hQm
  have hX0 : X ≠ ⊥ := ne_bot_of_absNorm hn hX
  have hQn0 : underNum Q ∣ Ideal.absNorm X := underNum_dvd_absNorm_of_mem_nf hX0 hQ
  have hQn : underNum Q ∣ n := by rwa [hX] at hQn0
  have hfull := (Ideal.mem_normalizedFactors_iff (I := X) hX0).mp hQ
  have hQ0 : Q ≠ ⊥ := by
    intro hQbot
    exact hX0 (le_antisymm (by simpa [hQbot] using hfull.2) bot_le)
  haveI : Q.IsPrime := hfull.1
  haveI : NeZero Q := ⟨hQ0⟩
  have hu : underNum Q ∣ Nat.gcd m n := Nat.dvd_gcd hQm hQn
  have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
  rw [hgcd] at hu
  exact (underNum_prime Q).not_dvd_one hu

/-- простой делитель P идеала I (N(I) = m·n): u(P) | m или u(P) | n -/
lemma underNum_dvd_of_mem_nf {m n : ℕ} (hmn : m * n ≠ 0)
    {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = m * n) {P : Ideal (𝓞 K)}
    (hPm : P ∈ nf I) : underNum P ∣ m ∨ underNum P ∣ n := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm hmn hI
  have hfull := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hfull.2) bot_le)
  haveI : P.IsPrime := hfull.1
  haveI : NeZero P := ⟨hP0⟩
  have hNu0 : underNum P ∣ Ideal.absNorm I := underNum_dvd_absNorm_of_mem_nf hI0 hPm
  have hNu : underNum P ∣ m * n := by rwa [hI] at hNu0
  exact (underNum_prime P).dvd_mul.mp hNu

/-- Ms ⊆ nf I, все u(Q) | a: p | N(Ms.prod) ⟹ p | a (p простое):
каждый N(Q) = u(Q)^f — степень под-простота. -/
lemma prime_dvd_absNorm_of_mem_nf {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥)
    (a : ℕ) (Ms : Multiset (Ideal (𝓞 K)))
    (hMs : ∀ Q ∈ Ms, Q ∈ nf I) (hQu : ∀ Q ∈ Ms, underNum Q ∣ a)
    {p : ℕ} (hp : p.Prime) (h : p ∣ Ideal.absNorm Ms.prod) : p ∣ a := by
  have hmap : p ∣ (Ms.map Ideal.absNorm).prod := by
    rwa [absNorm_multiset_prod Ms] at h
  rcases prime_dvd_multiset_prod hp hmap with ⟨x, hx, hpx⟩
  rcases Multiset.mem_map.mp hx with ⟨Q, hQ, rfl⟩
  have hQfull := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp (hMs Q hQ)
  have hQ0 : Q ≠ ⊥ := by
    intro hQbot
    exact hI0 (le_antisymm (by simpa [hQbot] using hQfull.2) bot_le)
  haveI : Q.IsPrime := hQfull.1
  haveI : NeZero Q := ⟨hQ0⟩
  have hNQ : Ideal.absNorm Q = underNum Q ^ Q.inertiaDeg ℤ := absNorm_eq_underNum_pow Q
  have hpu : p ∣ underNum Q := by
    rw [hNQ] at hpx
    exact hp.dvd_of_dvd_pow hpx
  exact dvd_trans hpu (hQu Q hQ)

/-- m-часть идеала I: произведение простых делителей с под-простым | m -/
def mPart (m : ℕ) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ((nf I).filter (fun P => underNum P ∣ m)).prod

/-- дополнение: простые делители с под-простым ∤ m (лежат над p | n) -/
def mPartComp (m : ℕ) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ((nf I).filter (fun P => ¬ underNum P ∣ m)).prod

/-- расщепление идеала нормы m·n (m, n взаимно просты): J·K = I с
N(J) = m, N(K) = n (J = m-часть, K = дополнение). -/
lemma mul_decomp {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n)
    (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = m * n) :
    ∃ p : {J : Ideal (𝓞 K) // Ideal.absNorm J = m} ×
          {Kp : Ideal (𝓞 K) // Ideal.absNorm Kp = n}, p.1.1 * p.2.1 = I := by
  classical
  let J := mPart m I
  let Kp := mPartComp m I
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm hmn hI
  have hJK : J * Kp = I := by
    unfold J Kp mPart mPartComp
    calc
      ((nf I).filter (fun P : Ideal (𝓞 K) => underNum P ∣ m)).prod *
          ((nf I).filter (fun P : Ideal (𝓞 K) => ¬ underNum P ∣ m)).prod
          = ((nf I).filter (fun P : Ideal (𝓞 K) => underNum P ∣ m) +
              (nf I).filter (fun P : Ideal (𝓞 K) => ¬ underNum P ∣ m)).prod := by
              rw [← Multiset.prod_add]
      _ = (nf I).prod := by rw [Multiset.filter_add_not]
      _ = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hNJK : Ideal.absNorm J * Ideal.absNorm Kp = m * n := by
    calc
      Ideal.absNorm J * Ideal.absNorm Kp = Ideal.absNorm (J * Kp) := by rw [← map_mul]
      _ = Ideal.absNorm I := by rw [hJK]
      _ = m * n := hI
  -- простые множители N(J) делят m, N(Kp) — n:
  have hJfac : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm J → p ∣ m := by
    intro p hp hpd
    refine prime_dvd_absNorm_of_mem_nf hI0 m
      ((nf I).filter (fun P : Ideal (𝓞 K) => underNum P ∣ m)) ?_ ?_ hp ?_
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).1
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).2
    · simpa [J, mPart] using hpd
  have hKfac : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm Kp → p ∣ n := by
    intro p hp hpd
    refine prime_dvd_absNorm_of_mem_nf hI0 n
      ((nf I).filter (fun P : Ideal (𝓞 K) => ¬ underNum P ∣ m)) ?_ ?_ hp ?_
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).1
    · intro Q hQ
      exact (underNum_dvd_of_mem_nf hmn hI (Multiset.mem_filter.mp hQ).1).resolve_left
        (Multiset.mem_filter.mp hQ).2
    · simpa [Kp, mPartComp] using hpd
  -- gcd(N(J), n) = 1 и gcd(N(Kp), m) = 1:
  have hJcop : Nat.Coprime (Ideal.absNorm J) n := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpn
    have hpm := hJfac p hp hpd
    have hg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  have hKcop : Nat.Coprime (Ideal.absNorm Kp) m := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpm
    have hpn := hKfac p hp hpd
    have hg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  -- N(J) | m, N(Kp) | n (нормы частей + взаимная простота):
  have hNJm : Ideal.absNorm J ∣ m := by
    exact (hJcop.dvd_mul_right).mp ⟨Ideal.absNorm Kp, hNJK.symm⟩
  have hNKn : Ideal.absNorm Kp ∣ n := by
    exact (hKcop.dvd_mul_left).mp ⟨Ideal.absNorm J, by simpa [mul_comm] using hNJK.symm⟩
  rcases hNJm with ⟨c1, hc1⟩
  rcases hNKn with ⟨c2, hc2⟩
  have hEq : Ideal.absNorm J * Ideal.absNorm Kp * (c1 * c2) =
      Ideal.absNorm J * Ideal.absNorm Kp := by
    calc
      Ideal.absNorm J * Ideal.absNorm Kp * (c1 * c2) = m * n := by
        rw [hc1, hc2]
        ring
      _ = Ideal.absNorm J * Ideal.absNorm Kp := hNJK.symm
  have hN0 : Ideal.absNorm J * Ideal.absNorm Kp ≠ 0 := by
    rw [hNJK]
    exact hmn
  have hcc : c1 * c2 = 1 := by
    exact mul_left_cancel₀ hN0 (by simpa using hEq)
  have hc1_1 : c1 = 1 := Nat.eq_one_of_dvd_one ⟨c2, hcc.symm⟩
  have hc2_1 : c2 = 1 := Nat.eq_one_of_dvd_one ⟨c1, by rw [mul_comm, hcc]⟩
  have hJm : Ideal.absNorm J = m := by
    rw [hc1_1] at hc1
    simpa using hc1.symm
  have hKn : Ideal.absNorm Kp = n := by
    rw [hc2_1] at hc2
    simpa using hc2.symm
  exact ⟨(⟨J, hJm⟩, ⟨Kp, hKn⟩), hJK⟩

/-- сокращение: J·K = J'·K' с нормами (m, n) и (m, n), m, n взаимно
просты ⟹ J = J' и K = K' (разложение normalizedFactors + фильтрация
по u(P) | m). -/
lemma ideal_eq_of_mul_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) {J Kp J' K' : Ideal (𝓞 K)}
    (hJ : Ideal.absNorm J = m) (hK : Ideal.absNorm Kp = n)
    (hJ' : Ideal.absNorm J' = m) (hK' : Ideal.absNorm K' = n)
    (hmul : J * Kp = J' * K') : J = J' ∧ Kp = K' := by
  classical
  let p : Ideal (𝓞 K) → Prop := fun P => underNum P ∣ m
  let q : Ideal (𝓞 K) → Prop := fun P => ¬ underNum P ∣ m
  have hJ0 : J ≠ ⊥ := ne_bot_of_absNorm hm hJ
  have hK0 : Kp ≠ ⊥ := ne_bot_of_absNorm hn hK
  have hJ0' : J' ≠ ⊥ := ne_bot_of_absNorm hm hJ'
  have hK0' : K' ≠ ⊥ := ne_bot_of_absNorm hn hK'
  have hnfJK : nf (J * Kp) = nf J + nf Kp :=
    UniqueFactorizationMonoid.normalizedFactors_mul hJ0 hK0
  have hnfJ'K' : nf (J' * K') = nf J' + nf K' :=
    UniqueFactorizationMonoid.normalizedFactors_mul hJ0' hK0'
  have hsum : nf J + nf Kp = nf J' + nf K' := by
    rw [← hnfJK, ← hnfJ'K', hmul]
  -- фильтры p = (u | m):
  have hfilterJ : (nf J).filter p = nf J := by
    apply mset_filter_all
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J := underNum_dvd_absNorm_of_mem_nf hJ0 hQ
    simpa [p] using (by rwa [hJ] at hQd)
  have hfilterJ' : (nf J').filter p = nf J' := by
    apply mset_filter_all
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J' := underNum_dvd_absNorm_of_mem_nf hJ0' hQ
    simpa [p] using (by rwa [hJ'] at hQd)
  have hfilterK : (nf Kp).filter p = 0 := by
    apply mset_filter_none
    intro Q hQ
    simpa [p] using (underNum_not_dvd_of_mem_nf hn hK hQ hcop)
  have hfilterK' : (nf K').filter p = 0 := by
    apply mset_filter_none
    intro Q hQ
    simpa [p] using (underNum_not_dvd_of_mem_nf hn hK' hQ hcop)
  have hfm : (nf J + nf Kp).filter p = (nf J' + nf K').filter p := by
    rw [hsum]
  rw [Multiset.filter_add, Multiset.filter_add] at hfm
  rw [hfilterJ, hfilterK, hfilterJ', hfilterK'] at hfm
  have hnfJ : nf J = nf J' := by simpa using hfm
  have hJeq : J = J' := by
    calc
      J = (nf J).prod := (Ideal.prod_normalizedFactors_eq_self hJ0).symm
      _ = (nf J').prod := by rw [hnfJ]
      _ = J' := Ideal.prod_normalizedFactors_eq_self hJ0'
  -- фильтры q = ¬ (u | m):
  have hfilterJq : (nf J).filter q = 0 := by
    apply mset_filter_none
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J := underNum_dvd_absNorm_of_mem_nf hJ0 hQ
    have hQm : underNum Q ∣ m := by rwa [hJ] at hQd
    simpa [q] using (not_not.mpr hQm)
  have hfilterJ'q : (nf J').filter q = 0 := by
    apply mset_filter_none
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J' := underNum_dvd_absNorm_of_mem_nf hJ0' hQ
    have hQm : underNum Q ∣ m := by rwa [hJ'] at hQd
    simpa [q] using (not_not.mpr hQm)
  have hfilterKq : (nf Kp).filter q = nf Kp := by
    apply mset_filter_all
    intro Q hQ
    simpa [q] using (underNum_not_dvd_of_mem_nf hn hK hQ hcop)
  have hfilterK'q : (nf K').filter q = nf K' := by
    apply mset_filter_all
    intro Q hQ
    simpa [q] using (underNum_not_dvd_of_mem_nf hn hK' hQ hcop)
  have hfq : (nf J + nf Kp).filter q = (nf J' + nf K').filter q := by
    rw [hsum]
  rw [Multiset.filter_add, Multiset.filter_add] at hfq
  rw [hfilterJq, hfilterKq, hfilterJ'q, hfilterK'q] at hfq
  have hnfK : nf Kp = nf K' := by simpa using hfq
  have hKeeeq : Kp = K' := by
    calc
      Kp = (nf Kp).prod := (Ideal.prod_normalizedFactors_eq_self hK0).symm
      _ = (nf K').prod := by rw [hnfK]
      _ = K' := Ideal.prod_normalizedFactors_eq_self hK0'
  exact ⟨hJeq, hKeeeq⟩

/-- МУЛЬТИПЛИКАТИВНОСТЬ: gcd(m,n) = 1 ⟹ a_{m·n}(K) = a_m·a_n -
число идеалов нормы m·n равно произведению чисел идеалов норм m и n. -/
theorem aK_mul_of_coprime_general {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) : aK K (m * n) = aK K m * aK K n := by
  unfold aK
  classical
  let S₁ := {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n}
  let S₂ := {I : Ideal (𝓞 K) // Ideal.absNorm I = m}
  let S₃ := {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  let inv : (S₂ × S₃) → S₁ := fun p =>
    ⟨p.1.1 * p.2.1, by
      calc
        Ideal.absNorm (p.1.1 * p.2.1) = Ideal.absNorm p.1.1 * Ideal.absNorm p.2.1 := by
          rw [map_mul]
        _ = m * n := by rw [p.1.2, p.2.2]⟩
  let e : S₁ ≃ S₂ × S₃ :=
    { toFun := fun I => Classical.choose (mul_decomp hm hn hcop I.1 I.2)
      invFun := inv
      left_inv := by
        intro I
        apply Subtype.ext
        exact (Classical.choose_spec (mul_decomp hm hn hcop I.1 I.2))
      right_inv := by
        intro p
        have hNp : Ideal.absNorm (p.1.1 * p.2.1) = m * n := by
          calc
            Ideal.absNorm (p.1.1 * p.2.1) = Ideal.absNorm p.1.1 * Ideal.absNorm p.2.1 := by
              rw [map_mul]
            _ = m * n := by rw [p.1.2, p.2.2]
        let q := Classical.choose (mul_decomp hm hn hcop (p.1.1 * p.2.1) hNp)
        have hqmul : q.1.1 * q.2.1 = p.1.1 * p.2.1 := by
          simpa [q] using (Classical.choose_spec (mul_decomp hm hn hcop (p.1.1 * p.2.1) hNp))
        apply Prod.ext
        · apply Subtype.ext
          exact (ideal_eq_of_mul_eq hm hn hcop q.1.2 q.2.2 p.1.2 p.2.2 hqmul).1
        · apply Subtype.ext
          exact (ideal_eq_of_mul_eq hm hn hcop q.1.2 q.2.2 p.1.2 p.2.2 hqmul).2 }
  change Nat.card S₁ = Nat.card S₂ * Nat.card S₃
  calc
    Nat.card S₁ = Nat.card (S₂ × S₃) := Nat.card_congr e
    _ = Nat.card S₂ * Nat.card S₃ := by rw [Nat.card_prod]

end PowerCoeff
-- =====================================================================
-- §5. ПРИМЕНЕНИЕ К K_p = ℚ(omega_p) (ParamGround.KP p): ЛОКАЛЬНЫЕ χ-ФОРМУЛЫ
--      Данные о поведении простого q в K_p передаются ЯВНЫМИ ГИПОТЕЗАМИ
--      (те же сигнатуры, что у `PowerCoeff.*_general`); их докажет
--      param_kd.lean через KD-биекцию primesOverSpanEquivMonicFactorsMod:
--        * (q/p) = 1 (корень f_p mod q есть, q ≠ p):  два простых A ≠ B
--          нормы q (идеалы (q, omega_p − r));           split_ideal
--        * (q/p) = −1 (корней нет):                     один P нормы q²;
--                                                       inert_ideal
--        * q = p (f_p mod p = (X−r)²):                  один P нормы p;
--                                                       ramified_ideal
--      а связь «(q/p) = ±1 ⟺ корень есть» — param_qr (QR-мост, G2qrParam).
--      ИТОГОВЫЕ ЛОКАЛЬНЫЕ ЗНАЧЕНИЯ (после подачи данных):
--        расщепление   (χ_p(q) = +1): aK (q^k) = k+1         <- aK_pow_split
--        инерция       (χ_p(q) = −1): aK (q^k) = 1 (чёт), 0 (нечёт) <- aK_pow_inert
--        разветвление  (q = p, χ = 0): aK (p^k) = 1          <- aK_pow_ramified
--      (сверка с конвейерами: aK_split_pow / aK_inert_pow(_odd) /
--      aK_ramified_pow в coeff_identity7_final дают те же значения.)
-- =====================================================================

/-- (3a) РАСЩЕПЛЕНИЕ q в K_p: если даны A ≠ B — простые идеалы над (q) нормы q
(это докажет param_kd.split_ideal при (q/p) = 1), то a_{q^k}(K_p) = k + 1. -/
theorem aK_pow_split {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (k : ℕ) (A B : Ideal (𝓞 (KP p))) (hAnorm : Ideal.absNorm A = q)
    (hBnorm : Ideal.absNorm B = q) (hAB : A ≠ B) (hApr : A.IsPrime)
    (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 (KP p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) :
    aK (KP p) (q ^ k) = k + 1 := by
  exact PowerCoeff.aK_split_pow_general hq A B hAnorm hBnorm hAB hApr hBpr hcover k

/-- (3b) ИНЕРЦИЯ q в K_p: если P — единственный простой над (q) нормы q²
(param_kd.inert_ideal при (q/p) = −1), то a_{q^k}(K_p) = 1 для чётных k
(идеал P^{k/2}) и 0 для нечётных (идеалов нормы q^{нечёт} нет). -/
theorem aK_pow_inert {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 (KP p))) (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (KP p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK (KP p) (q ^ k) = if Even k then 1 else 0 := by
  classical
  by_cases hE : Even k
  · have hif : (if Even k then 1 else 0) = 1 := by simp [hE]
    rw [hif]
    rcases hE with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    exact PowerCoeff.aK_inert_pow_general hq P hPnorm hPcover j
  · have hif : (if Even k then 1 else 0) = 0 := by simp [hE]
    rw [hif]
    rcases Nat.even_or_odd k with hE' | hO
    · exact False.elim (hE hE')
    · rcases hO with ⟨j, hj⟩
      have hk : k = 2 * j + 1 := by omega
      rw [hk]
      exact PowerCoeff.aK_inert_pow_odd_general hq P hPnorm hPcover j

/-- (3c) РАЗВЕТВЛЕНИЕ q = p в K_p: если P — единственный простой над (p) нормы p
(param_kd.ramified_ideal: f_p mod p = (X−r)²), то a_{p^k}(K_p) = 1 (все k). -/
theorem aK_pow_ramified {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] (k : ℕ)
    (P : Ideal (𝓞 (KP p))) (hPnorm : Ideal.absNorm P = p)
    (hPcover : ∀ (Q : Ideal (𝓞 (KP p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) → Q = P) :
    aK (KP p) (p ^ k) = 1 := by
  exact PowerCoeff.aK_ramified_pow_general (q := p) (Fact.out : p.Prime) P hPnorm hPcover k

/-- (3b′) ζ-ФОРМА инерции для K_p: zetaCoeff (KP p) (q^k) = (1+(−1)^k)/2
(то, что конвейеры вставляют в χ-сумму при χ(q) = −1). -/
theorem zetaCoeff_pow_inert {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] {q : ℕ}
    (hq : q.Prime) (P : Ideal (𝓞 (KP p))) (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 (KP p))), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff (KP p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  exact PowerCoeff.zetaCoeff_inert_pow_general hq P hPnorm hPcover k

end ParamPower
