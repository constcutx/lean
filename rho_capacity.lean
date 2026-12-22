import Mathlib
import leftover_lean

-- ============================================================
-- rho_capacity.lean — «ЁМКОСТЬ ПЕРИОДА» ρ(P) = φ(P−1)/(P−1)
-- (статья «On full reptend prime and cyclic numbers», §14
--  «Period capacity and the density of reptend classes»;
--  определение rho и 0 < ρ ≤ 1 уже в leftover_lean, §2).
--
-- ЧТО ДОКАЗАНО (все доказательства завершены, без запрещённых конструкций):
--   1. rho_eq_prod: для p ≥ 2
--        ρ(p) = ∏_{q | p−1} (1 − 1/q)   (формула Эйлера для φ).
--   2. rho_two_pow_mul: если p простое, p ≠ 2 и p−1 = 2^k·m (m нечётно,
--        k ≥ 1), то ρ(p) = φ(m)/(2m)   («зависит только от нечётной части»).
--   3. rho_le_half: для простого p ≠ 2  ρ(p) ≤ 1/2.
--   4. rho_eq_half_iff: для простого p ≠ 2
--        ρ(p) = 1/2 ↔ ∃ k, p−1 = 2^k   (простые Ферма).
--   5. card_primitive_roots_units / card_primitive_roots /
--        rho_eq_card_primitive_roots: число первообразных корней mod p
--        (элементов x ≠ 0 в ZMod p порядка p−1) равно φ(p−1), т.е.
--        ρ(p) = (# первообразных корней)/(p−1).
-- ============================================================

namespace RhoCapacity

/-- ρ(p) = φ(p−1)/(p−1) — переиспользуем определение из leftover_lean. -/
abbrev rho (p : ℕ) : ℚ := Leftover.rho p

-- ============================================================
-- §1. Формула произведения (Эйлер): ρ(p) = ∏_{q | p−1} (1 − 1/q)
-- ============================================================

/-- Для p ≥ 2: ρ(p) = ∏_{q ∈ (p−1).primeFactors} (1 − 1/q).
Прямое следствие `Nat.totient_eq_mul_prod_factors` (Эйлер):
φ(n)/n = ∏_{q | n} (1 − 1/q). -/
theorem rho_eq_prod {p : ℕ} (hp : 2 ≤ p) :
    rho p = ∏ q ∈ (p - 1).primeFactors, (1 - 1 / (q : ℚ)) := by
  unfold rho Leftover.rho
  have hn : p - 1 ≠ 0 := by omega
  have hnq : ((p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [Nat.totient_eq_mul_prod_factors]
  simp only [one_div]
  exact mul_div_cancel_left₀ _ hnq

-- ============================================================
-- §2. Чётная часть p−1: ρ(p) = φ(m)/(2m) при p−1 = 2^k·m
-- ============================================================

/-- Если p простое, p ≠ 2 и p−1 = 2^k·m с нечётным m и k ≥ 1, то
ρ(p) = φ(m)/(2m) («ρ зависит только от нечётной части p−1»;
в частности, rho(2^k·q) = (q−1)/(2q) не зависит от k). -/
theorem rho_two_pow_mul {p k m : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    (hdec : p - 1 = 2 ^ k * m) (hm : Odd m) (hk : 1 ≤ k) :
    rho p = (Nat.totient m : ℚ) / (2 * (m : ℚ)) := by
  have hple : 2 ≤ p := hp.two_le
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hdec
    omega
  have hcop : Nat.Coprime (2 ^ k) m := by
    rw [Nat.coprime_pow_left_iff (by omega : 0 < k)]
    exact Odd.coprime_two_left hm
  have htot : Nat.totient (p - 1) = 2 ^ (k - 1) * Nat.totient m := by
    rw [hdec, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hk]
    simp
  unfold rho Leftover.rho
  rw [htot, hdec]
  push_cast
  have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow]
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  have h2pow : (2 : ℚ) ^ (k - 1) ≠ 0 := by positivity
  field_simp [hmq, h2pow]

-- ============================================================
-- §3. Оценка ρ(p) ≤ 1/2 и равенство (критерий Ферма)
-- ============================================================

/-- Для простого p ≠ 2: ρ(p) ≤ 1/2
(в разложении p−1 = 2^k·m, k ≥ 1, ρ = φ(m)/(2m) ≤ m/(2m) = 1/2). -/
theorem rho_le_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : rho p ≤ 1 / 2 := by
  have hple : 2 ≤ p := hp.two_le
  have hn : p - 1 ≠ 0 := by omega
  obtain ⟨k, m, hm, hdec⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hk : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    apply hm.not_two_dvd_nat
    have h2dvd : 2 ∣ p - 1 := (hp.even_sub_one hp2).two_dvd
    rwa [hdec, hk0, pow_zero, one_mul] at h2dvd
  rw [rho_two_pow_mul hp hp2 hdec hm hk]
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hdec
    omega
  have hmpos : (0 : ℚ) < (m : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero hm0
  have hle : (Nat.totient m : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.totient_le m
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (m : ℚ))]
  calc (Nat.totient m : ℚ) ≤ (m : ℚ) := hle
    _ = 1 / 2 * (2 * (m : ℚ)) := by ring

/-- Для простого p ≠ 2: ρ(p) = 1/2 ⟺ p−1 — степень двойки
(равенство в ρ ≤ 1/2 достигается ровно для простых Ферма p = 2^k + 1). -/
theorem rho_eq_half_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    rho p = 1 / 2 ↔ ∃ k : ℕ, p - 1 = 2 ^ k := by
  constructor
  · intro h
    have hple : 2 ≤ p := hp.two_le
    have hn : p - 1 ≠ 0 := by omega
    obtain ⟨k, m, hm, hdec⟩ := Nat.exists_eq_two_pow_mul_odd hn
    have hk : 1 ≤ k := by
      by_contra h'
      have hk0 : k = 0 := by omega
      apply hm.not_two_dvd_nat
      have h2dvd : 2 ∣ p - 1 := (hp.even_sub_one hp2).two_dvd
      rwa [hdec, hk0, pow_zero, one_mul] at h2dvd
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hdec
      omega
    have hrho := rho_two_pow_mul hp hp2 hdec hm hk
    rw [hrho] at h
    have hmq : (0 : ℚ) < (m : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero hm0
    have hphi : (Nat.totient m : ℚ) = (m : ℚ) := by
      field_simp [hmq.ne'] at h
      linarith
    have hnat : Nat.totient m = m := by exact_mod_cast hphi
    have hm1 : m = 1 := by
      by_contra hne
      have hm2 : 1 < m := by omega
      have hlt := Nat.totient_lt m hm2
      omega
    exact ⟨k, by rw [hdec, hm1, mul_one]⟩
  · rintro ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra h'
      have hk0 : k = 0 := by omega
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      rw [hk0, pow_zero] at hk
      omega
    have hm : Odd (1 : ℕ) := odd_one
    have hdec : p - 1 = 2 ^ k * 1 := by rw [hk, mul_one]
    rw [rho_two_pow_mul hp hp2 hdec hm hk1]
    simp

-- ============================================================
-- §4. Первообразные корни: # = φ(p−1), ρ(p) = #/(p−1)
-- ============================================================

/-- В циклической группе единиц (ZMod p)ˣ порядка p−1 число элементов
порядка p−1 равно φ(p−1) (`IsCyclic.card_orderOf_eq_totient`). -/
theorem card_primitive_roots_units {p : ℕ} [Fact p.Prime] :
    (Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = p - 1)).card
      = Nat.totient (p - 1) := by
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime Fact.out
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have h := IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (d := p - 1)
    (by rw [hcard])
  simpa using h

/-- Число первообразных корней по модулю простого p — элементов x ≠ 0
в ZMod p с порядком p−1 — равно φ(p−1). -/
theorem card_primitive_roots {p : ℕ} [Fact p.Prime] :
    (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ orderOf x = p - 1)).card
      = Nat.totient (p - 1) := by
  classical
  have hbij : (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ orderOf x = p - 1)).card
      = (Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = p - 1)).card := by
    symm
    refine Finset.card_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨u.ne_zero, ?_⟩
      rwa [orderOf_units]
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hx0, hxord⟩ := hx
      refine ⟨Units.mk0 x hx0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← orderOf_units]
        simpa using hxord
      · simp
  rw [hbij, card_primitive_roots_units]

/-- ρ(p) = (# первообразных корней mod p)/(p−1): доля оснований b ∈ {1,…,p−1},
в которых p — full reptend prime. -/
theorem rho_eq_card_primitive_roots {p : ℕ} [Fact p.Prime] :
    rho p = ((Finset.univ.filter (fun x : ZMod p =>
        x ≠ 0 ∧ orderOf x = p - 1)).card : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  rw [card_primitive_roots]
  unfold rho Leftover.rho
  rfl

end RhoCapacity
