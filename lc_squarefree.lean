import Mathlib
import lc_def
import lc_bound
import lc_quantum

/-!
# lc_squarefree.lean — бесквадратность C4 = x^m+1 и кратностная структура h = gcd(N1, C4)

D4 (ath/docs/d4_probe.md, «квантование кратностей» вместо квантования чётности δ):
для комплементарного периода (d_0,…,d_{2m−1}), битов 1/p в базе 2, положим
(обозначения lc_quantum.lean)

  N1(x) = x^m + (1+x)·A (A = первые m бит),   C4(x) = x^m + 1,   h = gcd(N1, C4),

δ = deg h (δ = deg gcd(N1, C4); фактор x+1 не меняет gcd, т.к. x+1 ∤ N1 —
N1(1) = 1, формализовано в lc_quantum как `X_add_one_not_dvd_N1`).

Законы L2/L3 из d4_probe.md (0 нарушений на 9701 full-reptend p):

* m нечётно (случай p ≡ 3 mod 8: T = p−1, m = T/2 ≡ 1 mod 4) ⟹ x^m+1
  БЕСКВАДРАТЕН над F₂: формальная производная (x^m+1)′ = m·x^{m−1} = x^{m−1}
  (в F₂ нечётное m равно 1), а gcd(x^m+1, x^{m−1}) = 1, потому что
  (x^m+1) + x·x^{m−1} = 1 (характеристика 2). Бесквадратность ⟹ все кратности
  e_i = 1, h бесквадратен (0 нарушений на 524 исключениях p≡3);
* m = 2m′ (случай p ≡ 5 mod 8: v₂(m) = 1) ⟹ x^m+1 = (x^{m′}+1)² в F₂
  ((a+b)² = a²+b²), причём x^{m′}+1 бесквадратен (m′ нечётен), т.е. кратности
  в C4 равны 0 или 2 ⟹ e_i ∈ {1, 2}: h = u·v² с бесквадратным u (0 нарушений
  на 556; v ≠ 1 у 29.9%).

Что здесь формализовано:

1. определение `Squarefree` (нет квадратов непостоянных унитарных делителей)
   и критерий `squarefree_of_coprime_derivative` (gcd(h, h′) = 1 ⟹ бесквадратен;
   аргумент: f² ∣ h ⟹ h = f·(f·w) ⟹ f ∣ h′ по правилу Лейбница);
2. `squarefree_X_pow_add_one_of_odd`: x^m+1 бесквадратен при нечётном m;
3. `squarefree_of_dvd`: делитель бесквадратного бесквадратен;
4. p≡3-теорема `squarefree_gcd_N1_of_odd_m` (+ числовой мостик
   `odd_half_of_mod_eight_eq_three`: p % 8 = 3 ⟹ m = (p−1)/2 нечётен):
   h = gcd(N1, x^m+1) бесквадратен;
5. p≡5-теорема `gcd_squarefree_decomp_of_p5`: h = u·v² с бесквадратным u
   (общая лемма `exists_squarefree_square_decomp` — выделение квадратов
   индукцией по степени; h ∣ (x^{m′}+1)² — `gcd_dvd_square_of_p5`);
   числовые мостики: p % 8 = 5 ⟹ m′ = (p−1)/4 нечётен и m = 2m′.

Замечание о δ-следствиях: δ = deg h по определению, а «δ = deg u + 2·deg v»
для p≡5 немедленно следует из h = u·v² + deg-формулы произведения (не
формализовано: deg-формулы мультипликативны и не дают новой информации об
исключении δ = 1 — оно уже покрыто lc_quantum.quantization).
-/

open scoped Polynomial BigOperators
open Polynomial

noncomputable section

namespace LcSquarefree

/-- Коэффициентное кольцо F₂ (как в LC/LCBound). -/
abbrev F2 : Type := ZMod 2

-- =====================================================================
-- 1. Бесквадратность: определение
-- =====================================================================

/-- `h` бесквадратен: никакой унитарный непостоянный многочлен не делит `h`
своим квадратом (для ненулевого h это ровно «все кратности неприводимых
множителей равны 1»). -/
def Squarefree (h : Polynomial F2) : Prop :=
  ∀ ⦃f : Polynomial F2⦄, f.Monic → f ≠ 1 → ¬ f ^ 2 ∣ h

-- =====================================================================
-- 2. Унитарные многочлены нулевой степени
-- =====================================================================

/-- Унитарный многочлен степени 0 равен 1. -/
lemma monic_eq_one_of_natDegree_eq_zero {f : Polynomial F2} (hfm : f.Monic)
    (hdeg : f.natDegree = 0) : f = 1 := by
  have hc0 : f.coeff 0 = (1 : F2) := by
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact hfm
  have hsum := Polynomial.as_sum_range_C_mul_X_pow f
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  simp at hsum
  calc
    f = C (f.coeff 0) := hsum
    _ = (1 : Polynomial F2) := by rw [hc0, Polynomial.C_1]

/-- Унитарный f ≠ 1 имеет степень ≥ 1. -/
lemma one_le_natDegree_of_monic_ne_one {f : Polynomial F2} (hfm : f.Monic)
    (hf1 : f ≠ 1) : 1 ≤ f.natDegree := by
  by_contra hlt
  have hdeg : f.natDegree = 0 := by omega
  exact hf1 (monic_eq_one_of_natDegree_eq_zero hfm hdeg)

/-- Ненулевой многочлен нулевой степени бесквадратен (делитель квадратом
непостоянного многочлена имел бы степень ≥ 2). -/
lemma squarefree_of_natDegree_eq_zero {h : Polynomial F2} (h0 : h ≠ 0)
    (hdeg : h.natDegree = 0) : Squarefree h := by
  intro f hfm hf1 hfsq
  have hfne : f ≠ 0 := Polynomial.Monic.ne_zero hfm
  have hf2ne : f ^ 2 ≠ 0 := pow_ne_zero 2 hfne
  have hle : (f ^ 2).natDegree ≤ h.natDegree :=
    Polynomial.natDegree_le_of_dvd hfsq h0
  have hdegf2 : (f ^ 2).natDegree = 2 * f.natDegree := by
    rw [pow_two]
    rw [Polynomial.natDegree_mul hfne hfne]
    omega
  have hdegf : f.natDegree = 0 := by omega
  exact hf1 (monic_eq_one_of_natDegree_eq_zero hfm hdegf)

-- =====================================================================
-- 3. Критерий бесквадратности через формальную производную
-- =====================================================================

/-- f² ∣ h ⟹ f ∣ h′: из h = f·(f·w) и (a·b)′ = a′·b + a·b′. -/
lemma derivative_dvd_of_square_dvd {h f : Polynomial F2} (hsq : f ^ 2 ∣ h) :
    f ∣ Polynomial.derivative h := by
  rcases hsq with ⟨w, hw⟩
  rw [hw, pow_two]
  refine ⟨f * Polynomial.derivative w + Polynomial.derivative f * w +
      Polynomial.derivative f * w, ?_⟩
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
  ring

/-- Критерий: если gcd(h, h′) — единица, то h бесквадратен.
(В F₂[x] это эквивалент отсутствия кратных неприводимых множителей.) -/
lemma squarefree_of_coprime_derivative {h : Polynomial F2}
    (hcop : IsUnit (EuclideanDomain.gcd h (Polynomial.derivative h))) : Squarefree h := by
  intro f hfm hf1 hfsq
  have hfh : f ∣ h := dvd_trans ⟨f, by rw [pow_two]⟩ hfsq
  have hfd : f ∣ Polynomial.derivative h := derivative_dvd_of_square_dvd hfsq
  have hfg : f ∣ EuclideanDomain.gcd h (Polynomial.derivative h) :=
    EuclideanDomain.dvd_gcd hfh hfd
  have hfdeg : f.natDegree = 0 := by
    have hgu : EuclideanDomain.gcd h (Polynomial.derivative h) ∣ (1 : Polynomial F2) :=
      (isUnit_iff_dvd_one).1 hcop
    have hf1d : f ∣ (1 : Polynomial F2) := dvd_trans hfg hgu
    have hone : (1 : Polynomial F2) ≠ 0 := by
      intro hz
      have hc := congrArg (fun p : Polynomial F2 => p.coeff 0) hz
      simp at hc
    have hdeg_le : f.natDegree ≤ (1 : Polynomial F2).natDegree :=
      Polynomial.natDegree_le_of_dvd hf1d hone
    rw [Polynomial.natDegree_one] at hdeg_le
    omega
  exact hf1 (monic_eq_one_of_natDegree_eq_zero hfm hfdeg)

-- =====================================================================
-- 4. x^m + 1 бесквадратен при нечётном m
-- =====================================================================

/-- Производная x^m + 1 равна x^{m−1} при нечётном m (в F₂: (m : F₂) = 1,
производная константы равна 0). -/
lemma derivative_X_pow_add_one_of_odd {m : ℕ} (hm : Odd m) :
    Polynomial.derivative (X ^ m + (1 : Polynomial F2)) = X ^ (m - 1) := by
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one]
  rw [LCQuantum.natCast_odd_eq_one hm, Polynomial.C_1]
  simp

/-- Взаимная простота x^m + 1 и x^{m−1} при m ≥ 1: в F₂ выполнено
(x^m+1) + x·x^{m−1} = (x^m + x^m) + 1 = 1 (критерий Безу). -/
lemma isCoprime_X_pow_add_one_X_pow_sub_one {m : ℕ} (hm : 0 < m) :
    IsCoprime (X ^ m + (1 : Polynomial F2)) (X ^ (m - 1)) := by
  have hmm : (m - 1) + 1 = m := by omega
  have hpow : (X : Polynomial F2) * X ^ (m - 1) = X ^ m := by
    calc
      (X : Polynomial F2) * X ^ (m - 1) = X ^ ((m - 1) + 1) := by
        rw [← pow_succ' (a := (X : Polynomial F2)) (n := m - 1)]
      _ = X ^ m := by rw [hmm]
  refine ⟨(1 : Polynomial F2), X, ?_⟩
  calc
    (1 : Polynomial F2) * (X ^ m + 1) + X * X ^ (m - 1) = (X ^ m + 1) + X ^ m := by
      rw [one_mul, hpow]
    _ = 1 := by
      calc
        (X ^ m + 1) + X ^ m = (X ^ m + X ^ m) + 1 := by ring
        _ = 0 + 1 := by rw [LCQuantum.poly_add_self (X ^ m)]
        _ = (1 : Polynomial F2) := by rw [zero_add]

/-- gcd(x^m + 1, x^{m−1}) — единица при m ≥ 1. -/
lemma isUnit_gcd_X_pow_add_one_X_pow_sub_one {m : ℕ} (hm : 0 < m) :
    IsUnit (EuclideanDomain.gcd (X ^ m + (1 : Polynomial F2)) (X ^ (m - 1))) := by
  exact (EuclideanDomain.gcd_isUnit_iff).2 (isCoprime_X_pow_add_one_X_pow_sub_one hm)

/-- **x^m + 1 бесквадратен при нечётном m** (закон L3, p ≡ 3 mod 8):
производная равна x^{m−1} и взаимно проста с x^m+1. -/
theorem squarefree_X_pow_add_one_of_odd {m : ℕ} (hm : Odd m) :
    Squarefree (X ^ m + (1 : Polynomial F2)) := by
  apply squarefree_of_coprime_derivative
  have hder : Polynomial.derivative (X ^ m + (1 : Polynomial F2)) = X ^ (m - 1) :=
    derivative_X_pow_add_one_of_odd hm
  have hmpos : 0 < m := by
    rcases hm with ⟨k, hk⟩
    omega
  rw [hder]
  exact isUnit_gcd_X_pow_add_one_X_pow_sub_one hmpos

-- =====================================================================
-- 5. Делитель бесквадратного бесквадратен
-- =====================================================================

/-- Делитель бесквадратного многочлена бесквадратен. -/
lemma squarefree_of_dvd {a b : Polynomial F2} (hb : Squarefree b) (hab : a ∣ b) :
    Squarefree a := by
  intro f hfm hf1 hfsq
  exact hb hfm hf1 (dvd_trans hfsq hab)

/-- Следствие: gcd с бесквадратным правым аргументом бесквадратен. -/
lemma squarefree_gcd_of_squarefree_right {a b : Polynomial F2} (hb : Squarefree b) :
    Squarefree (EuclideanDomain.gcd a b) :=
  squarefree_of_dvd hb (EuclideanDomain.gcd_dvd_right a b)

-- =====================================================================
-- 6. p ≡ 3 (mod 8): h = gcd(N1, x^m+1) бесквадратен
-- =====================================================================

/-- **Случай p ≡ 3 (mod 8)** (m нечётно): C4 = x^m+1 бесквадратен ⟹
h = gcd(N1, x^m+1) бесквадратен: все кратности e_i неприводимых множителей h
равны 1 (d4_probe L3: 0 нарушений на 524 исключениях). -/
theorem squarefree_gcd_N1_of_odd_m {m : ℕ} (hm : Odd m) (d : ℕ → F2) :
    Squarefree (EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2))) := by
  exact squarefree_gcd_of_squarefree_right (squarefree_X_pow_add_one_of_odd hm)

/-- Числовой мостик: p ≡ 3 (mod 8) ⟹ m = (p−1)/2 нечётен
(T = p−1 ≡ 2 mod 8 ⟹ T/2 = (p−1)/2 ≡ 1 mod 4). -/
lemma odd_half_of_mod_eight_eq_three {p : ℕ} (hp : p % 8 = 3) : Odd ((p - 1) / 2) := by
  refine ⟨2 * (p / 8), ?_⟩
  have h1 := Nat.div_add_mod p 8
  rw [← h1, hp]
  omega

/-- D4 для p ≡ 3 (mod 8) в полной форме: m = (p−1)/2 (T = p−1) ⟹ h бесквадратен. -/
theorem squarefree_gcd_N1_of_mod_eight_eq_three {p m : ℕ} (d : ℕ → F2) (hp : p % 8 = 3)
    (hmT : m = (p - 1) / 2) :
    Squarefree (EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2))) := by
  have hodd : Odd m := by
    rw [hmT]
    exact odd_half_of_mod_eight_eq_three hp
  exact squarefree_gcd_N1_of_odd_m hodd d

-- =====================================================================
-- 7. p ≡ 5 (mod 8): x^m+1 = (x^{m′}+1)² и h = u·v²
-- =====================================================================

/-- x^{2m′} + 1 = (x^{m′} + 1)² в F₂[x] (характеристика 2; ср.
lc_quantum.periodPoly_sq). -/
lemma X_pow_two_mul_add_one_sq (m' : ℕ) :
    X ^ (2 * m') + (1 : Polynomial F2) = (X ^ m' + (1 : Polynomial F2)) ^ 2 := by
  rw [two_mul]
  exact (LCQuantum.periodPoly_sq m').symm

/-- h = gcd(N1, x^m+1) ∣ (x^{m′}+1)² при m = 2m′: делитель квадрата — откуда
кратности e_i ≤ 2 (квантование D4; сверхкратности N1 в gcd не видны). -/
theorem gcd_dvd_square_of_p5 {m m' : ℕ} (d : ℕ → F2) (hm : m = 2 * m') :
    EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)) ∣
      (X ^ m' + (1 : Polynomial F2)) ^ 2 := by
  rw [hm, X_pow_two_mul_add_one_sq]
  exact EuclideanDomain.gcd_dvd_right _ _

/-- Любой ненулевой h представим как h = u·v² с бесквадратным u: рекурсивное
выделение квадратов (пока есть f² ∣ h, выносим f в v; терминация по степени). -/
theorem exists_squarefree_square_decomp (h : Polynomial F2) (h0 : h ≠ 0) :
    ∃ u v : Polynomial F2, h = u * v ^ 2 ∧ Squarefree u := by
  classical
  have hmain : ∀ n : ℕ, ∀ a : Polynomial F2, a ≠ 0 → a.natDegree ≤ n →
      ∃ u v : Polynomial F2, a = u * v ^ 2 ∧ Squarefree u := by
    intro n
    induction n with
    | zero =>
        intro a h0 hle
        have hdeg : a.natDegree = 0 := by omega
        refine ⟨a, 1, ?_, ?_⟩
        · simp
        · exact squarefree_of_natDegree_eq_zero h0 hdeg
    | succ n ih =>
        intro a h0 hle
        by_cases hsf : Squarefree a
        · refine ⟨a, 1, ?_, hsf⟩
          simp
        · have hnsf : ∃ f : Polynomial F2, f.Monic ∧ f ≠ 1 ∧ f ^ 2 ∣ a := by
            by_contra hc
            apply hsf
            intro f hfm hf1 hdvd
            exact hc ⟨f, hfm, hf1, hdvd⟩
          rcases hnsf with ⟨f, hfm, hf1, hsq⟩
          rcases hsq with ⟨w, hw⟩
          have hfne : f ≠ 0 := Polynomial.Monic.ne_zero hfm
          have hf2ne : f ^ 2 ≠ 0 := pow_ne_zero 2 hfne
          have hwne : w ≠ 0 := by
            intro hwz
            apply h0
            rw [hw, hwz]
            simp
          have hdega : a.natDegree = (f ^ 2).natDegree + w.natDegree := by
            rw [hw]
            exact Polynomial.natDegree_mul hf2ne hwne
          have hdegf2 : (f ^ 2).natDegree = 2 * f.natDegree := by
            rw [pow_two]
            rw [Polynomial.natDegree_mul hfne hfne]
            omega
          have hfg1 : 1 ≤ f.natDegree := one_le_natDegree_of_monic_ne_one hfm hf1
          have hwle : w.natDegree ≤ n := by
            have hlt : w.natDegree < a.natDegree := by omega
            omega
          rcases ih w hwne hwle with ⟨u, v, huv, husf⟩
          refine ⟨u, v * f, ?_, husf⟩
          calc
            a = f ^ 2 * w := hw
            _ = f ^ 2 * (u * v ^ 2) := by rw [huv]
            _ = u * (v * f) ^ 2 := by ring
  exact hmain h.natDegree h h0 le_rfl

/-- **Случай p ≡ 5 (mod 8)** (m = 2m′ с нечётным m′): x^m+1 = (x^{m′}+1)²
(квадрат бесквадратного) ⟹ кратности h = gcd(N1, x^m+1) не превосходят 2:
h = u·v² с бесквадратным u (d4_probe L3: 0 нарушений на 556; v ≠ 1 у 29.9%). -/
theorem gcd_squarefree_decomp_of_p5 {m m' : ℕ} (d : ℕ → F2) (hm : m = 2 * m')
    (hodd : Odd m') :
    ∃ u v : Polynomial F2,
      EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)) = u * v ^ 2 ∧
      Squarefree u := by
  set g : Polynomial F2 :=
    EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2))
  have hdvd : g ∣ X ^ m + (1 : Polynomial F2) := by
    exact EuclideanDomain.gcd_dvd_right (LCQuantum.N1 m d) (X ^ m + 1)
  have hC4 : X ^ m + (1 : Polynomial F2) ≠ 0 := by
    have hmpos : 0 < m := by
      rw [hm]
      rcases hodd with ⟨k, hk⟩
      omega
    simpa [Polynomial.C_1] using (Polynomial.X_pow_add_C_ne_zero (n := m) hmpos (1 : F2))
  have hgne : g ≠ 0 := by
    intro hz
    rcases hdvd with ⟨q, hq⟩
    apply hC4
    rw [hq, hz]
    simp
  rcases exists_squarefree_square_decomp g hgne with ⟨u, v, huv, husf⟩
  refine ⟨u, v, ?_, husf⟩
  exact huv

/-- Числовой мостик: p ≡ 5 (mod 8) ⟹ m′ = (p−1)/4 нечётен
(T = p−1 ≡ 4 mod 8 ⟹ m = T/2 ≡ 2 mod 4, m′ = m/2 ≡ 1 mod 4). -/
lemma odd_quarter_of_mod_eight_eq_five {p : ℕ} (hp : p % 8 = 5) : Odd ((p - 1) / 4) := by
  refine ⟨p / 8, ?_⟩
  have h1 := Nat.div_add_mod p 8
  rw [← h1, hp]
  omega

/-- p ≡ 5 (mod 8): m = (p−1)/2 = 2·((p−1)/4). -/
lemma half_eq_two_mul_quarter_of_mod_eight_eq_five {p : ℕ} (hp : p % 8 = 5) :
    (p - 1) / 2 = 2 * ((p - 1) / 4) := by
  have h1 := Nat.div_add_mod p 8
  rw [← h1, hp]
  omega

/-- D4 для p ≡ 5 (mod 8) в полной форме: m = (p−1)/2 (T = p−1) ⟹
h = u·v² с бесквадратным u. -/
theorem gcd_squarefree_decomp_of_mod_eight_eq_five {p m : ℕ} (d : ℕ → F2)
    (hp : p % 8 = 5) (hmT : m = (p - 1) / 2) :
    ∃ u v : Polynomial F2,
      EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)) = u * v ^ 2 ∧
      Squarefree u := by
  have hodd : Odd ((p - 1) / 4) := odd_quarter_of_mod_eight_eq_five hp
  have hm' : m = 2 * ((p - 1) / 4) := by
    rw [hmT]
    exact half_eq_two_mul_quarter_of_mod_eight_eq_five hp
  exact gcd_squarefree_decomp_of_p5 (m := m) (m' := (p - 1) / 4) d hm' hodd

-- =====================================================================
-- 8. L5 (d4_probe): производная-структура gcd(N1′, h) в char 2
-- =====================================================================
--
-- Наблюдение d4 (L5, 0 нарушений): при p ≡ 5 (mod 8) формальная производная
-- НЕ понижает чётные кратности: в F₂[x] (f²)′ = 2·f·f′ = 0, поэтому
-- (f²·w)′ = f²·w′. Если h = u·v² (u бесквадратен, v² — «квадратная часть» h),
-- то v² | N1′ (так как v² | h | N1 и производная сохраняет квадратные
-- множители), т.е. v² | gcd(N1′, h); обратно, каждый простой f | u имеет
-- f′ ≠ 0 (f | x^{m′}+1, m′ нечётен, x^{m′}+1 бесквадратен), а f | N1 с
-- кратностью ровно 1 ⟹ f ∤ N1′. Следовательно gcd(N1′, h) = v² (НЕ v).
--
-- Формализовано: (1) derivative_sq_zero / derivative_sq_mul — char-2 правила
-- производной; (2) sq_dvd_deriv / sq_dvd_gcd_deriv — v² | gcd(N1′, h) из
-- декомпозиции h = u·v²; (3) not_dvd_derivative_of_prime — простой f с f ∤ w
-- и f′ ≠ 0 не делит (f·w)′; (4) derivative_ne_zero_of_dvd_X_pow_add_one_of_odd —
-- непостоянный делитель x^{m′}+1 (m′ нечётен) имеет ненулевую производную
-- (gcd-аргумент); (5) not_dvd_deriv_of_squarefree_part — сборка для p≡5:
-- f | u ⟹ f ∤ N1′; (6) gcd_deriv_dvd_sq_of_isCoprime — обратное включение
-- gcd(N1′, h) | v² при взаимной простоте gcd(N1′, h) и u (даёт (5a)+(5b)
-- вместе: обе делимости; точное равенство = v² потребовало бы монической
-- нормализации gcd, не формализовано).

/-- (f²)′ = 0 в характеристике 2: 2·f·f′ = 0 (правило Лейбница + p + p = 0). -/
lemma derivative_sq_zero (f : Polynomial F2) : Polynomial.derivative (f ^ 2) = 0 := by
  rw [pow_two, Polynomial.derivative_mul]
  rw [mul_comm f (Polynomial.derivative f)]
  exact LCQuantum.poly_add_self (Polynomial.derivative f * f)

/-- (v²·w)′ = v²·w′: производная в char 2 сохраняет квадратные множители
((v²)′ = 0). -/
lemma derivative_sq_mul (v w : Polynomial F2) :
    Polynomial.derivative (v ^ 2 * w) = v ^ 2 * Polynomial.derivative w := by
  rw [Polynomial.derivative_mul, derivative_sq_zero v]
  simp

/-- v² | g ⟹ v² | g′: если g = v²·w, то g′ = (v²·w)′ = v²·w′. -/
lemma sq_dvd_deriv {g v : Polynomial F2} (h : v ^ 2 ∣ g) :
    v ^ 2 ∣ Polynomial.derivative g := by
  rcases h with ⟨w, hw⟩
  rw [hw]
  refine ⟨Polynomial.derivative w, derivative_sq_mul v w⟩

/-- **L5 (p≡5), часть (а)**: если h = u·v² и h | a, то v² | gcd(a′, h):
v² | h | a ⟹ (char 2) v² | a′, а v² | h тривиально. -/
lemma sq_dvd_gcd_deriv {a h u v : Polynomial F2} (hdec : h = u * v ^ 2) (hh : h ∣ a) :
    v ^ 2 ∣ EuclideanDomain.gcd (Polynomial.derivative a) h := by
  have hvh : v ^ 2 ∣ h := by
    refine ⟨u, ?_⟩
    rw [hdec]
    ring
  have hva : v ^ 2 ∣ a := dvd_trans hvh hh
  exact EuclideanDomain.dvd_gcd (sq_dvd_deriv hva) hvh

/-- Простой непостоянный f (f′ ≠ 0, f ∤ w) не делит (f·w)′: из f | (f·w)′ =
f′·w + f·w′ следовало бы f | f′·w, по простоте f | f′, что противоречит
степеням (deg f′ < deg f). -/
lemma not_dvd_derivative_of_prime {f w : Polynomial F2} (hfp : Prime f)
    (hdeg : 0 < f.natDegree) (hfnd : ¬ f ∣ w) (hf' : Polynomial.derivative f ≠ 0) :
    ¬ f ∣ Polynomial.derivative (f * w) := by
  intro hd
  rw [Polynomial.derivative_mul] at hd
  have hfdw : f ∣ Polynomial.derivative f * w := by
    have hident : (Polynomial.derivative f * w + f * Polynomial.derivative w) -
        f * Polynomial.derivative w = Polynomial.derivative f * w := by ring
    have hsub := dvd_sub hd (dvd_mul_right f (Polynomial.derivative w))
    rwa [hident] at hsub
  have hfd : f ∣ Polynomial.derivative f := by
    rcases hfp.dvd_or_dvd hfdw with h | h
    · exact h
    · exact False.elim (hfnd h)
  have hle : f.natDegree ≤ (Polynomial.derivative f).natDegree :=
    Polynomial.natDegree_le_of_dvd hfd hf'
  have hlt : (Polynomial.derivative f).natDegree < f.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega : f.natDegree ≠ 0)
  omega

/-- Непостоянный делитель x^{m′}+1 при нечётном m′ имеет ненулевую производную:
если f′ = 0, то из f | x^{m′}+1 следует f | (x^{m′}+1)′ = x^{m′−1}, но
gcd(x^{m′}+1, x^{m′−1}) — единица (m′ ≥ 1), откуда f | 1 — противоречие со
степенью. -/
lemma derivative_ne_zero_of_dvd_X_pow_add_one_of_odd {f : Polynomial F2} {m' : ℕ}
    (hfd : f ∣ X ^ m' + (1 : Polynomial F2)) (hdeg : 0 < f.natDegree)
    (hm' : Odd m') : Polynomial.derivative f ≠ 0 := by
  intro hfder
  have hm'pos : 0 < m' := by
    rcases hm' with ⟨k, hk⟩
    omega
  rcases hfd with ⟨q, hq⟩
  have hfdg : f ∣ Polynomial.derivative (X ^ m' + (1 : Polynomial F2)) := by
    refine ⟨Polynomial.derivative q, ?_⟩
    rw [hq, Polynomial.derivative_mul, hfder, zero_mul, zero_add]
  have hfdg' : f ∣ X ^ (m' - 1) := by
    rw [derivative_X_pow_add_one_of_odd hm'] at hfdg
    exact hfdg
  have hfdgcd : f ∣
      EuclideanDomain.gcd (X ^ m' + (1 : Polynomial F2)) (X ^ (m' - 1)) :=
    EuclideanDomain.dvd_gcd ⟨q, hq⟩ hfdg'
  have hg1 : EuclideanDomain.gcd (X ^ m' + (1 : Polynomial F2)) (X ^ (m' - 1)) ∣
      (1 : Polynomial F2) :=
    (isUnit_iff_dvd_one).1 (isUnit_gcd_X_pow_add_one_X_pow_sub_one hm'pos)
  have hf1 : f ∣ (1 : Polynomial F2) := dvd_trans hfdgcd hg1
  have hone : (1 : Polynomial F2) ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : Polynomial F2 => p.coeff 0) hz
    simp at hc
  have hle : f.natDegree ≤ (1 : Polynomial F2).natDegree :=
    Polynomial.natDegree_le_of_dvd hf1 hone
  rw [Polynomial.natDegree_one] at hle
  omega

/-- **L5 (p≡5), часть (б) — сборка**: h = u·v² (u-часть), f | u — простой
непостоянный делитель, N1 = f·w с f ∤ w (кратность f в N1 равна 1), m = 2m′ с
нечётным m′. Тогда f ∤ N1′: f | u | h | (x^{m′}+1)² ⟹ (простота) f | x^{m′}+1
⟹ f′ ≠ 0, а f | N1′ = (f·w)′ противоречит f ∤ w. -/
theorem not_dvd_deriv_of_squarefree_part {m m' : ℕ} (d : ℕ → F2) (hm : m = 2 * m')
    (hm' : Odd m') {f u v w : Polynomial F2}
    (hdec : EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)) =
      u * v ^ 2)
    (hfu : f ∣ u) (hfp : Prime f) (hdeg : 0 < f.natDegree)
    (hN1 : LCQuantum.N1 m d = f * w) (hfw : ¬ f ∣ w) :
    ¬ f ∣ Polynomial.derivative (LCQuantum.N1 m d) := by
  have hfh : f ∣ EuclideanDomain.gcd (LCQuantum.N1 m d)
      (X ^ m + (1 : Polynomial F2)) := by
    rw [hdec]
    exact dvd_trans hfu (dvd_mul_right u (v ^ 2))
  have hf' : Polynomial.derivative f ≠ 0 := by
    have hfsq : f ∣ (X ^ m' + (1 : Polynomial F2)) ^ 2 :=
      dvd_trans hfh (gcd_dvd_square_of_p5 d hm)
    have hfg : f ∣ X ^ m' + (1 : Polynomial F2) := hfp.dvd_of_dvd_pow hfsq
    exact derivative_ne_zero_of_dvd_X_pow_add_one_of_odd hfg hdeg hm'
  have hnd : ¬ f ∣ Polynomial.derivative (f * w) :=
    not_dvd_derivative_of_prime hfp hdeg hfw hf'
  intro hd
  apply hnd
  rwa [hN1] at hd

/-- **L5, обратное включение**: gcd(a′, h) | v², если gcd(a′, h) взаимно прост
с u (все простые делители u не делят a′, см. not_dvd_deriv_of_squarefree_part):
из gcd | h = u·v² и IsCoprime (gcd) u по лемме Безу gcd | v². Вместе с
sq_dvd_gcd_deriv даёт обе делимости gcd(N1′, h) = v² (равенство с точностью до
обратимого множителя). -/
lemma gcd_deriv_dvd_sq_of_isCoprime {a h u v : Polynomial F2} (hdec : h = u * v ^ 2)
    (hcop : IsCoprime (EuclideanDomain.gcd (Polynomial.derivative a) h) u) :
    EuclideanDomain.gcd (Polynomial.derivative a) h ∣ v ^ 2 := by
  have hg : EuclideanDomain.gcd (Polynomial.derivative a) h ∣ u * v ^ 2 := by
    simpa [hdec] using (EuclideanDomain.gcd_dvd_right (Polynomial.derivative a) h)
  exact hcop.dvd_of_dvd_mul_left hg

/-- L5 для полного h-термина (p≡5), направление «v² делит gcd(N1′, h)»: из
декомпозиции h = u·v² (без каких-либо дополнительных условий, кроме h | N1). -/
theorem sq_part_dvd_gcd_deriv_of_decomp {m : ℕ} (d : ℕ → F2) {u v : Polynomial F2}
    (hdec : EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)) =
      u * v ^ 2) :
    v ^ 2 ∣ EuclideanDomain.gcd (Polynomial.derivative (LCQuantum.N1 m d))
      (EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2))) := by
  exact sq_dvd_gcd_deriv (a := LCQuantum.N1 m d)
    (h := EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)))
    (u := u) (v := v) hdec
    (EuclideanDomain.gcd_dvd_left (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)))

/-- L5 для полного h-термина (p≡5), направление «gcd(N1′, h) делит v²»:
при взаимной простоте gcd(N1′, h) и u (все простые делители u не делят N1′ —
см. not_dvd_deriv_of_squarefree_part). -/
theorem gcd_deriv_dvd_sq_of_decomp_p5 {m : ℕ} (d : ℕ → F2) {u v : Polynomial F2}
    (hdec : EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)) =
      u * v ^ 2)
    (hcop : IsCoprime
      (EuclideanDomain.gcd (Polynomial.derivative (LCQuantum.N1 m d))
        (EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)))) u) :
    EuclideanDomain.gcd (Polynomial.derivative (LCQuantum.N1 m d))
      (EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2))) ∣ v ^ 2 := by
  exact gcd_deriv_dvd_sq_of_isCoprime (a := LCQuantum.N1 m d)
    (h := EuclideanDomain.gcd (LCQuantum.N1 m d) (X ^ m + (1 : Polynomial F2)))
    (u := u) (v := v) hdec hcop

end LcSquarefree
