import Mathlib

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — primitive prime divisors of `a ^ n - 1` (pilot)

Classical statement (**Bang 1886**, the case `b = 1` of Zsigmondy's theorem):
for `2 ≤ a` and `2 ≤ n` the number `a ^ n - 1` has a *primitive prime divisor* —
a prime `q` with `q ∣ a ^ n - 1` and `q ∤ a ^ m - 1` for all `1 ≤ m < n` —
**except** when

* `n = 2` and `a + 1` is a power of two;
* `(a, n) = (2, 6)` (indeed `2 ^ 6 - 1 = 63 = 3 ^ 2 * 7`, `3 ∣ 2 ^ 2 - 1`,
  `7 ∣ 2 ^ 3 - 1`).

Этот файл — пилот-кандидат в mathlib-PR: все цели закрыты ядром
(ноль незакрытых целей, ноль новых аксиом, без нативных решателей):

* `IsPrimitiveDivisor`, `IsPrimitivePrimeDivisor` — the definition, mathlib style;
* `isPrimitiveDivisor_iff_orderOf` — the bridge to `orderOf` in `ZMod q`:
  `q` is primitive for `(a, n)` iff `orderOf (a : ZMod q) = n`;
* corollary `n ∣ q - 1` (equivalently `q ≡ 1 (mod n)`) for primitive prime divisors;
* the case `n = 2` completely (both directions, with the power-of-two exception);
* the cases `n = 3` and `n = 4` completely, by elementary means, for all `a ≥ 2`;
* the exceptional case `(a, n) = (2, 6)`;
* concrete witnesses `IsPrimitivePrimeDivisor a n q` for `2 ≤ n ≤ 11`;
* `BangStatement` — the full statement as a `Prop` (the remaining target).

Project context, the plan of the full formalisation and the relation to the
upstream draft PR #28895: `ath/research/zsigmondy_pr_report.md`.
-/

namespace ZsigmondyBang

-- ============================================================
-- §1. ПРИМИТИВНЫЕ ДЕЛИТЕЛИ: ОПРЕДЕЛЕНИЕ И МОСТ К orderOf
-- ============================================================

/-- `q` is a **primitive divisor** of `a ^ n - 1`: it divides `a ^ n - 1` but
none of `a ^ m - 1` for `1 ≤ m < n`. (Subtraction in `ℕ` is genuine for `a ≥ 1`.) -/
def IsPrimitiveDivisor (a n q : ℕ) : Prop :=
  q ∣ a ^ n - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ q ∣ a ^ m - 1

/-- `q` is a **primitive prime divisor** of `a ^ n - 1`. -/
def IsPrimitivePrimeDivisor (a n q : ℕ) : Prop :=
  q.Prime ∧ IsPrimitiveDivisor a n q

lemma one_le_pow_of_one_le {a e : ℕ} (ha : 1 ≤ a) : 1 ≤ a ^ e :=
  Nat.one_le_pow e a (by omega)

/-- `q ∣ a ^ e - 1` implies `a ^ e = 1` in `ZMod q` (for `1 ≤ a`). -/
lemma pow_eq_one_of_dvd_sub_one {a e q : ℕ} (ha : 1 ≤ a) (h : q ∣ a ^ e - 1) :
    (a : ZMod q) ^ e = 1 := by
  have hge : 1 ≤ a ^ e := one_le_pow_of_one_le ha
  have hz : ((a ^ e - 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (a ^ e - 1) q).mpr h
  calc
    (a : ZMod q) ^ e = ((a ^ e : ℕ) : ZMod q) := by rw [← Nat.cast_pow]
    _ = ((a ^ e - 1 + 1 : ℕ) : ZMod q) := by rw [Nat.sub_add_cancel hge]
    _ = ((a ^ e - 1 : ℕ) : ZMod q) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    _ = 1 := by rw [hz, zero_add]

/-- `a ^ e = 1` in `ZMod q` implies `q ∣ a ^ e - 1` (for `1 ≤ a`). -/
lemma dvd_sub_one_of_pow_eq_one {a e q : ℕ} (ha : 1 ≤ a) (h : (a : ZMod q) ^ e = 1) :
    q ∣ a ^ e - 1 := by
  have hge : 1 ≤ a ^ e := one_le_pow_of_one_le ha
  have hc : ((a ^ e : ℕ) : ZMod q) = 1 := by
    rw [Nat.cast_pow]
    exact h
  have hsum : ((a ^ e - 1 : ℕ) : ZMod q) + 1 = 1 := by
    have h' : ((a ^ e - 1 + 1 : ℕ) : ZMod q) = 1 := by
      rw [Nat.sub_add_cancel hge]
      exact hc
    simpa using h'
  have h0 : ((a ^ e - 1 : ℕ) : ZMod q) = 0 := by
    have h' : ((a ^ e - 1 : ℕ) : ZMod q) + 1 = 0 + 1 := by rw [hsum, zero_add]
    exact add_right_cancel h'
  exact (ZMod.natCast_eq_zero_iff (a ^ e - 1) q).mp h0

/-- **Мост к порядку**: для `1 ≤ a`, `1 ≤ n` примитивность делителя `q`
числа `a ^ n - 1` равносильна тому, что `orderOf (a : ZMod q) = n`. -/
theorem isPrimitiveDivisor_iff_orderOf {a n q : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    IsPrimitiveDivisor a n q ↔ orderOf (a : ZMod q) = n := by
  constructor
  · intro h
    refine (orderOf_eq_iff (x := (a : ZMod q)) (by omega : 0 < n)).mpr
      ⟨pow_eq_one_of_dvd_sub_one ha h.1, ?_⟩
    intro m hmn hm0 hpow
    exact h.2 m (by omega) hmn (dvd_sub_one_of_pow_eq_one ha hpow)
  · intro h
    refine ⟨?_, ?_⟩
    · have hpow : (a : ZMod q) ^ n = 1 := by
        rw [← h]
        exact pow_orderOf_eq_one (a : ZMod q)
      exact dvd_sub_one_of_pow_eq_one ha hpow
    · intro m hm1 hmlt hdiv
      have hpow : (a : ZMod q) ^ m = 1 := pow_eq_one_of_dvd_sub_one ha hdiv
      have hd : orderOf (a : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one hpow
      rw [h] at hd
      have := Nat.le_of_dvd (by omega : 0 < m) hd
      omega

/-- Мост в терминах `IsPrimitivePrimeDivisor`. -/
theorem isPrimitivePrimeDivisor_iff {a n q : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    IsPrimitivePrimeDivisor a n q ↔ q.Prime ∧ orderOf (a : ZMod q) = n := by
  constructor
  · rintro ⟨hq, h⟩
    exact ⟨hq, (isPrimitiveDivisor_iff_orderOf ha hn).mp h⟩
  · rintro ⟨hq, h⟩
    exact ⟨hq, (isPrimitiveDivisor_iff_orderOf ha hn).mpr h⟩

/-- Из примитивного простого делителя: `orderOf (a : ZMod q) = n`. -/
theorem orderOf_eq_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (h : IsPrimitivePrimeDivisor a n q) : orderOf (a : ZMod q) = n :=
  (isPrimitiveDivisor_iff_orderOf ha hn).mp h.2

/-- Из `orderOf (a : ZMod q) = n` (при простом `q`): примитивный простой делитель. -/
theorem isPrimitivePrimeDivisor_of_orderOf {a n q : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hq : q.Prime) (h : orderOf (a : ZMod q) = n) : IsPrimitivePrimeDivisor a n q :=
  ⟨hq, (isPrimitiveDivisor_iff_orderOf ha hn).mpr h⟩

/-- Следствие Зигмонди-структуры: примитивный простой делитель `q` числа
`a ^ n - 1` имеет порядок `n` в `(ZMod q)ˣ`, а порядок делит `q - 1`
(Ферма/Лагранж); значит `n ∣ q - 1`. -/
theorem dvd_sub_one_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a) (hn : 0 < n)
    (h : IsPrimitivePrimeDivisor a n q) : n ∣ q - 1 := by
  haveI : Fact q.Prime := ⟨h.1⟩
  have hord : orderOf (a : ZMod q) = n :=
    orderOf_eq_of_isPrimitivePrimeDivisor (by omega) (by omega) h
  have hne : (a : ZMod q) ≠ 0 := by
    intro hzero
    have hn0 : n ≠ 0 := by omega
    have hpow : (a : ZMod q) ^ n = 0 := by rw [hzero, zero_pow hn0]
    rw [← hord] at hpow
    rw [pow_orderOf_eq_one] at hpow
    rw [show (1 : ZMod q) = ((1 : ℕ) : ZMod q) from
      (Nat.cast_one (R := ZMod q)).symm] at hpow
    exact h.1.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp hpow)
  have hF : (a : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hd : orderOf (a : ZMod q) ∣ q - 1 := orderOf_dvd_iff_pow_eq_one.mpr hF
  rwa [hord] at hd

/-- `n ≤ q - 1` для примитивного простого делителя. -/
theorem le_sub_one_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a) (hn : 0 < n)
    (h : IsPrimitivePrimeDivisor a n q) : n ≤ q - 1 := by
  have hd := dvd_sub_one_of_isPrimitivePrimeDivisor ha hn h
  have hpos : 0 < q - 1 := by
    have := h.1.two_le
    omega
  exact Nat.le_of_dvd hpos hd

/-- `n < q` для примитивного простого делителя. -/
theorem lt_of_isPrimitivePrimeDivisor {a n q : ℕ} (ha : 1 < a) (hn : 0 < n)
    (h : IsPrimitivePrimeDivisor a n q) : n < q := by
  have hle := le_sub_one_of_isPrimitivePrimeDivisor ha hn h
  have := h.1.two_le
  omega

-- ============================================================
-- §2. ЭЛЕМЕНТАРНЫЕ ЛЕММЫ (чётность, степени двойки)
-- ============================================================

/-- Если `n ≠ 0` не является степенью двойки, у `n` есть нечётный простой
делитель. (Контрапозиция `Nat.eq_prime_pow_of_unique_prime_dvd`.) -/
theorem exists_odd_prime_dvd_of_not_pow_two {n : ℕ} (hn : n ≠ 0)
    (h : ¬ ∃ k, n = 2 ^ k) : ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ 2 := by
  by_contra hc
  have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ n → d = 2 := by
    intro d hd hdn
    by_contra hne
    exact hc ⟨d, hd, hdn, hne⟩
  exact h ⟨n.primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd hn huniq⟩

lemma sq_sub_one_eq (a : ℕ) : a ^ 2 - 1 = (a + 1) * (a - 1) := by
  simpa using Nat.sq_sub_sq a 1

/-- `(a - 1) * (a ^ 2 + a + 1) = a ^ 3 - 1` (для `1 ≤ a`; вычитание в `ℕ`). -/
lemma three_sub_one {a : ℕ} (ha : 1 ≤ a) : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by
  have h : (a - 1) * (a ^ 2 + a + 1) + 1 = a ^ 3 := by
    cases a with
    | zero => omega
    | succ b => simp only [Nat.succ_sub_one]; ring
  omega

/-- `a ^ 2 + a + 1 = (a - 1) * (a + 2) + 3` (для `1 ≤ a`). -/
lemma quad_add_three {a : ℕ} (ha : 1 ≤ a) : a ^ 2 + a + 1 = (a - 1) * (a + 2) + 3 := by
  have h : (a - 1) * (a + 2) + 3 = a ^ 2 + a + 1 := by
    cases a with
    | zero => omega
    | succ b => simp only [Nat.succ_sub_one]; ring
  omega

/-- `a ^ 2 + a + 1 = a * (a + 1) + 1`. -/
lemma quad_eq_mul_add_one (a : ℕ) : a ^ 2 + a + 1 = a * (a + 1) + 1 := by
  ring

-- ============================================================
-- §3. СЛУЧАЙ n = 2 (исключение: a + 1 — степень двойки)
-- ============================================================

/-- (⇐) Нечётный простой `q ∣ a + 1` примитивен для `a ^ 2 - 1`:
`q | (a+1)(a-1) = a^2 - 1`, а `q ∤ a - 1`, иначе `q ∣ (a+1) - (a-1) = 2`. -/
theorem isPrimitivePrimeDivisor_two_of_odd_prime {a q : ℕ} (ha : 2 ≤ a) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqab : q ∣ a + 1) : IsPrimitivePrimeDivisor a 2 q := by
  refine ⟨hq, ?_, ?_⟩
  · have h : q ∣ (a + 1) * (a - 1) := dvd_mul_of_dvd_left hqab (a - 1)
    simpa [sq_sub_one_eq] using h
  · intro m hm1 hmlt
    have hm : m = 1 := by omega
    subst hm
    intro hdiv
    have h2 : q ∣ (a + 1) - (a - 1) := Nat.dvd_sub hqab (by simpa using hdiv)
    have heq : (a + 1) - (a - 1) = 2 := by omega
    rw [heq] at h2
    have hqeq2 : q = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
      · exact absurd h1 hq.ne_one
      · exact h2'
    exact hq2 hqeq2

/-- Случай `n = 2` теоремы Банга (обе стороны): примитивный простой делитель
числа `a ^ 2 - 1` существует тогда и только тогда, когда `a + 1` не является
степенью двойки. -/
theorem exists_primitivePrimeDivisor_two_iff {a : ℕ} (ha : 2 ≤ a) :
    (∃ q, IsPrimitivePrimeDivisor a 2 q) ↔ ¬ ∃ k, a + 1 = 2 ^ k := by
  constructor
  · rintro ⟨q, hq, hdiv, hprim⟩ ⟨k, hk⟩
    rw [sq_sub_one_eq] at hdiv
    rcases (hq.dvd_mul).mp hdiv with h | h
    · -- q ∣ a + 1 = 2 ^ k: q ∣ 2, т.е. q = 2; но тогда 2 ∣ a - 1 — противоречие
      have hq2dvd : q ∣ 2 := by
        rw [hk] at h
        exact hq.dvd_of_dvd_pow h
      have hqeq2 : q = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hq2dvd with h1 | h2'
        · exact absurd h1 hq.ne_one
        · exact h2'
      have h2a1 : 2 ∣ a + 1 := by
        rw [hqeq2] at h
        exact h
      have h2sub : 2 ∣ a - 1 := by
        have h' : 2 ∣ (a + 1) - 2 := Nat.dvd_sub h2a1 (dvd_refl 2)
        rwa [show a + 1 - 2 = a - 1 by omega] at h'
      rw [hqeq2] at hprim
      exact hprim 1 (by norm_num) (by norm_num) (by simpa using h2sub)
    · -- q ∣ a - 1: противоречит примитивности
      exact hprim 1 (by norm_num) (by norm_num) (by simpa using h)
  · intro h
    rcases exists_odd_prime_dvd_of_not_pow_two (n := a + 1) (by omega) h with
      ⟨q, hq, hqab, hq2⟩
    exact ⟨q, isPrimitivePrimeDivisor_two_of_odd_prime ha hq hq2 hqab⟩

-- ============================================================
-- §4. СЛУЧАЙ n = 3 (безусловно для всех a ≥ 2)
-- ============================================================

/-- Если простое `q ∣ a ^ 2 + a + 1` и `q ∣ a - 1`, то `q ∣ 3`
(из тождества `a ^ 2 + a + 1 = (a - 1) * (a + 2) + 3`). -/
lemma prime_dvd_three_of_dvd_quad {a q : ℕ} (ha : 1 ≤ a) (hN : q ∣ a ^ 2 + a + 1)
    (h1 : q ∣ a - 1) : q ∣ 3 := by
  have h : q ∣ (a - 1) * (a + 2) := dvd_mul_of_dvd_left h1 (a + 2)
  have hsub : q ∣ a ^ 2 + a + 1 - (a - 1) * (a + 2) := Nat.dvd_sub hN h
  have hid : a ^ 2 + a + 1 - (a - 1) * (a + 2) = 3 := by
    have hI := quad_add_three ha
    omega
  rwa [hid] at hsub

/-- Если простое `q ∣ a ^ 2 + a + 1` и `q ∣ a + 1`, то `q ∣ 1` — противоречие
(из тождества `a ^ 2 + a + 1 = a * (a + 1) + 1`). -/
lemma not_dvd_add_one_of_dvd_quad {a q : ℕ} (hq : q.Prime) (hN : q ∣ a ^ 2 + a + 1)
    (h1 : q ∣ a + 1) : False := by
  have h : q ∣ a * (a + 1) := dvd_mul_of_dvd_right h1 a
  have hsub : q ∣ a ^ 2 + a + 1 - a * (a + 1) := Nat.dvd_sub hN h
  have hid : a ^ 2 + a + 1 - a * (a + 1) = 1 := by
    have hI := quad_eq_mul_add_one a
    omega
  rw [hid] at hsub
  exact hq.not_dvd_one hsub

/-- `q ∣ a ^ 2 - 1` (простое `q`) ⟹ `q ∣ a - 1` или `q ∣ a + 1`. -/
lemma dvd_sub_one_or_add_one_of_dvd_sq_sub_one {a q : ℕ} (hq : q.Prime)
    (h : q ∣ a ^ 2 - 1) : q ∣ a - 1 ∨ q ∣ a + 1 := by
  rw [sq_sub_one_eq] at h
  rcases (hq.dvd_mul).mp h with h' | h'
  · exact Or.inr h'
  · exact Or.inl h'

lemma eq_three_of_dvd_three {q : ℕ} (hq : q.Prime) (h : q ∣ 3) : q = 3 := by
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | h3
  · exact absurd h1 hq.ne_one
  · exact h3

/-- **Случай `n = 3` теоремы Банга**: для любого `a ≥ 2` число `a ^ 3 - 1`
имеет примитивный простой делитель. Элементарное доказательство через
`a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1)` и разбор `3 ∣ a ^ 2 + a + 1`. -/
theorem exists_primitivePrimeDivisor_three {a : ℕ} (ha : 2 ≤ a) :
    ∃ q, IsPrimitivePrimeDivisor a 3 q := by
  have ha1 : 1 ≤ a := by omega
  have hcube : ∀ {q : ℕ}, q ∣ a ^ 2 + a + 1 → q ∣ a ^ 3 - 1 := by
    intro q hq
    rw [three_sub_one ha1]
    exact dvd_mul_of_dvd_right hq (a - 1)
  by_cases h3 : 3 ∣ a ^ 2 + a + 1
  · -- случай 3 | N: a = 3k + 1, N = 3 * M с 3 ∤ M; берём простое q | M
    have ha_mod : a % 3 = 1 := by
      have h0 : ((a ^ 2 + a + 1 : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 3).mpr h3
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h0
      have key : ∀ x : ZMod 3, x ^ 2 + x + 1 = 0 → x = 1 := by decide
      have ha1z : (a : ZMod 3) = 1 := key _ h0
      have hm : a ≡ 1 [MOD 3] :=
        (ZMod.natCast_eq_natCast_iff a 1 3).mp (by simpa using ha1z)
      have h2 : a % 3 = 1 % 3 := hm
      omega
    obtain ⟨k, hk⟩ : ∃ k, a = 3 * k + 1 := by
      refine ⟨a / 3, ?_⟩
      have h := Nat.mod_add_div a 3
      omega
    have hNk : a ^ 2 + a + 1 = 3 * (3 * k ^ 2 + 3 * k + 1) := by
      rw [hk]
      ring
    have h3M : ¬ 3 ∣ 3 * k ^ 2 + 3 * k + 1 := by
      have he : 3 * k ^ 2 + 3 * k + 1 = 3 * (k ^ 2 + k) + 1 := by ring
      rw [he, ← Nat.dvd_add_iff_right (k := 3) (m := 3 * (k ^ 2 + k)) (n := 1)
        (dvd_mul_right 3 _)]
      exact Nat.Prime.not_dvd_one (by norm_num)
    have hM2 : 2 ≤ 3 * k ^ 2 + 3 * k + 1 := by
      have ha2 : 4 ≤ a ^ 2 := by nlinarith
      omega
    obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd (n := 3 * k ^ 2 + 3 * k + 1)
      (by omega)
    have hq3 : q ≠ 3 := by
      intro h
      rw [h] at hqM
      exact h3M hqM
    have hqN : q ∣ a ^ 2 + a + 1 := by
      rw [hNk]
      exact dvd_mul_of_dvd_right hqM 3
    refine ⟨q, hq, hcube hqN, ?_⟩
    intro m hm1 hmlt
    interval_cases m
    · intro hdiv
      exact hq3 (eq_three_of_dvd_three hq
        (prime_dvd_three_of_dvd_quad ha1 hqN (by simpa using hdiv)))
    · intro hdiv
      rcases dvd_sub_one_or_add_one_of_dvd_sq_sub_one hq (by simpa using hdiv) with h | h
      · exact hq3 (eq_three_of_dvd_three hq (prime_dvd_three_of_dvd_quad ha1 hqN h))
      · exact not_dvd_add_one_of_dvd_quad hq hqN h
  · -- случай ¬3 | N: берём простое q | N
    obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (n := a ^ 2 + a + 1) (by
      have ha2 : 4 ≤ a ^ 2 := by nlinarith
      omega)
    have hq3 : q ≠ 3 := by
      intro h
      rw [h] at hqN
      exact h3 hqN
    refine ⟨q, hq, hcube hqN, ?_⟩
    intro m hm1 hmlt
    interval_cases m
    · intro hdiv
      have hqeq3 : q = 3 := eq_three_of_dvd_three hq
        (prime_dvd_three_of_dvd_quad ha1 hqN (by simpa using hdiv))
      rw [hqeq3] at hqN
      exact h3 hqN
    · intro hdiv
      rcases dvd_sub_one_or_add_one_of_dvd_sq_sub_one hq (by simpa using hdiv) with h | h
      · have hqeq3 : q = 3 := eq_three_of_dvd_three hq
          (prime_dvd_three_of_dvd_quad ha1 hqN h)
        rw [hqeq3] at hqN
        exact h3 hqN
      · exact not_dvd_add_one_of_dvd_quad hq hqN h

-- ============================================================
-- §5. СЛУЧАЙ n = 4 (безусловно для всех a ≥ 2)
-- ============================================================

/-- Если `q` — нечётное простое, делящее `a ^ 2 + 1` (при `a ≥ 2`), то `q`
примитивен для `a ^ 4 - 1`. -/
theorem isPrimitivePrimeDivisor_four_of_dvd_sq_add_one {a q : ℕ} (ha : 2 ≤ a) (hq : q.Prime)
    (hq2 : q ≠ 2) (h : q ∣ a ^ 2 + 1) : IsPrimitivePrimeDivisor a 4 q := by
  have hsq : ¬ q ∣ a ^ 2 - 1 := by
    intro h1
    have hsub : q ∣ a ^ 2 + 1 - (a ^ 2 - 1) := Nat.dvd_sub h h1
    have he : a ^ 2 + 1 - (a ^ 2 - 1) = 2 := by
      have ha2 : 1 ≤ a ^ 2 := one_le_pow_of_one_le (by omega)
      omega
    rw [he] at hsub
    rcases (Nat.dvd_prime Nat.prime_two).mp hsub with h2 | h2
    · exact hq.ne_one h2
    · exact hq2 h2
  have hsub1 : ¬ q ∣ a - 1 := by
    intro h1
    have h2 : q ∣ (a - 1) * (a + 1) := dvd_mul_of_dvd_left h1 (a + 1)
    exact hsq (by rwa [mul_comm, ← sq_sub_one_eq] at h2)
  refine ⟨hq, ?_, ?_⟩
  · have h4 : a ^ 4 - 1 = (a ^ 2 - 1) * (a ^ 2 + 1) := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, sq_sub_one_eq]
      ring
    rw [h4]
    exact dvd_mul_of_dvd_right h (a ^ 2 - 1)
  · intro m hm1 hmlt
    interval_cases m
    · simpa using hsub1
    · exact hsq
    · intro h3
      have hfac : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := three_sub_one (by omega)
      rw [hfac] at h3
      rcases (hq.dvd_mul).mp h3 with h' | h'
      · exact hsub1 h'
      · have hqa : q ∣ a := by
          have hsub : q ∣ a ^ 2 + a + 1 - (a ^ 2 + 1) := Nat.dvd_sub h' h
          have he : a ^ 2 + a + 1 - (a ^ 2 + 1) = a := by omega
          rwa [he] at hsub
        have hq1 : q ∣ 1 := by
          have h2 : q ∣ a ^ 2 := by
            rw [pow_two]
            exact dvd_mul_of_dvd_left hqa a
          have hsub : q ∣ a ^ 2 + 1 - a ^ 2 := Nat.dvd_sub h h2
          have he : a ^ 2 + 1 - a ^ 2 = 1 := by omega
          rwa [he] at hsub
        exact hq.not_dvd_one hq1

/-- **Случай `n = 4` теоремы Банга**: для любого `a ≥ 2` число `a ^ 4 - 1`
имеет примитивный простой делитель. (Нечётный простой делитель `a ^ 2 + 1`
существует при чётном `a` — `a ^ 2 + 1` нечётно; при нечётном `a` —
`a ^ 2 + 1 = 2 * M` с нечётным `M ≥ 5`.) -/
theorem exists_primitivePrimeDivisor_four {a : ℕ} (ha : 2 ≤ a) :
    ∃ q, IsPrimitivePrimeDivisor a 4 q := by
  by_cases h2a : 2 ∣ a
  · -- a чётно: a ^ 2 + 1 нечётно и > 1
    have hodd : ¬ 2 ∣ a ^ 2 + 1 := by
      intro h1
      have h2 : 2 ∣ a ^ 2 := by
        rw [pow_two]
        exact dvd_mul_of_dvd_left h2a a
      have hsub : 2 ∣ a ^ 2 + 1 - a ^ 2 := Nat.dvd_sub h1 h2
      have he : a ^ 2 + 1 - a ^ 2 = 1 := by omega
      rw [he] at hsub
      exact Nat.Prime.not_dvd_one (by norm_num : Nat.Prime 2) hsub
    obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (n := a ^ 2 + 1) (by
      have ha2 : 4 ≤ a ^ 2 := by nlinarith
      omega)
    have hq2 : q ≠ 2 := by
      intro hqeq
      rw [hqeq] at hqN
      exact hodd hqN
    exact ⟨q, isPrimitivePrimeDivisor_four_of_dvd_sq_add_one ha hq hq2 hqN⟩
  · -- a нечётно: a ^ 2 + 1 = 2 * M, M нечётно, M ≥ 2
    have hmod : a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) h2a
      · exact h
    obtain ⟨t, ht⟩ : ∃ t, a = 2 * t + 1 := by
      refine ⟨a / 2, ?_⟩
      have h := Nat.mod_add_div a 2
      omega
    have hM2 : 2 ≤ 2 * t ^ 2 + 2 * t + 1 := by
      have ht1 : 1 ≤ t := by omega
      have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t (by omega)
      omega
    have hM_odd : ¬ 2 ∣ 2 * t ^ 2 + 2 * t + 1 := by
      have he : 2 * t ^ 2 + 2 * t + 1 = 2 * (t ^ 2 + t) + 1 := by ring
      rw [he, ← Nat.dvd_add_iff_right (k := 2) (m := 2 * (t ^ 2 + t)) (n := 1)
        (dvd_mul_right 2 _)]
      exact Nat.Prime.not_dvd_one (by norm_num : Nat.Prime 2)
    obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd (n := 2 * t ^ 2 + 2 * t + 1)
      (by omega)
    have hq2 : q ≠ 2 := by
      intro hqeq
      rw [hqeq] at hqM
      exact hM_odd hqM
    have hdiv : q ∣ a ^ 2 + 1 := by
      have hN : a ^ 2 + 1 = 2 * (2 * t ^ 2 + 2 * t + 1) := by
        rw [ht]
        ring
      rw [hN]
      exact dvd_mul_of_dvd_right hqM 2
    exact ⟨q, isPrimitivePrimeDivisor_four_of_dvd_sq_add_one ha hq hq2 hdiv⟩

-- ============================================================
-- §6. ВИТРИНЫ-СВИДЕТЕЛИ (проверки ядром; norm_num/interval_cases)
-- ============================================================

/-- (5, 2): q = 3 (3 | 5² − 1 = 24; 3 ∤ 5 − 1). -/
theorem witness_five_two : IsPrimitivePrimeDivisor 5 2 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (11, 2): q = 3 (3 | 11² − 1 = 120; 3 ∤ 10). -/
theorem witness_eleven_two : IsPrimitivePrimeDivisor 11 2 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 3): q = 7 (число Мерсенна 2³ − 1 = 7). -/
theorem witness_two_three : IsPrimitivePrimeDivisor 2 3 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (3, 3): q = 13 (3³ − 1 = 26 = 2 · 13). -/
theorem witness_three_three : IsPrimitivePrimeDivisor 3 3 13 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (4, 3): q = 7 (4³ − 1 = 63 = 3² · 7; 7 ∤ 4 − 1, 4² − 1). -/
theorem witness_four_three : IsPrimitivePrimeDivisor 4 3 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (7, 3): q = 19 (7³ − 1 = 342 = 2 · 9 · 19; случай 3 | a² + a + 1). -/
theorem witness_seven_three : IsPrimitivePrimeDivisor 7 3 19 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (10, 3): q = 37 (10³ − 1 = 999 = 27 · 37; ord_37(10) = 3). -/
theorem witness_ten_three : IsPrimitivePrimeDivisor 10 3 37 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 4): q = 5 (2⁴ − 1 = 15; ord_5(2) = 4). -/
theorem witness_two_four : IsPrimitivePrimeDivisor 2 4 5 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (3, 4): q = 5 (3⁴ − 1 = 80; ord_5(3) = 4). -/
theorem witness_three_four : IsPrimitivePrimeDivisor 3 4 5 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 5): q = 31 (число Мерсенна 2⁵ − 1 = 31). -/
theorem witness_two_five : IsPrimitivePrimeDivisor 2 5 31 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 8): q = 17 (ord_17(2) = 8). -/
theorem witness_two_eight : IsPrimitivePrimeDivisor 2 8 17 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 9): q = 73 (2⁹ − 1 = 511 = 7 · 73; ord_73(2) = 9). -/
theorem witness_two_nine : IsPrimitivePrimeDivisor 2 9 73 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 10): q = 11 (2¹⁰ − 1 = 1023 = 3 · 11 · 31; ord_11(2) = 10). -/
theorem witness_two_ten : IsPrimitivePrimeDivisor 2 10 11 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 11): q = 23 (2¹¹ − 1 = 2047 = 23 · 89; ord_23(2) = 11). -/
theorem witness_two_eleven : IsPrimitivePrimeDivisor 2 11 23 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- Исключение (a, n) = (2, 6): у 2⁶ − 1 = 63 = 3² · 7 нет примитивного
простого делителя (3 | 2² − 1, 7 | 2³ − 1). -/
theorem no_primitive_two_six : ¬ ∃ q, IsPrimitivePrimeDivisor 2 6 q := by
  rintro ⟨q, hq, hdiv, hprim⟩
  have h1 : q ∣ 63 := by
    norm_num at hdiv
    exact hdiv
  have h63 : (63 : ℕ) = 3 ^ 2 * 7 := by norm_num
  rw [h63] at h1
  rcases (hq.dvd_mul).mp h1 with h | h
  · have hq3 : q = 3 := eq_three_of_dvd_three hq (hq.dvd_of_dvd_pow h)
    rw [hq3] at hprim
    exact hprim 2 (by norm_num) (by norm_num) (by norm_num)
  · have hq7 : q = 7 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h with h1' | h7
      · exact absurd h1' hq.ne_one
      · exact h7
    rw [hq7] at hprim
    exact hprim 3 (by norm_num) (by norm_num) (by norm_num)

/-- Витрина исключения `n = 2`: у 3² − 1 = 8 = 2³ нет примитивного
простого делителя (a + 1 = 4 — степень двойки). -/
theorem no_primitive_three_two : ¬ ∃ q, IsPrimitivePrimeDivisor 3 2 q := by
  intro h
  exact (exists_primitivePrimeDivisor_two_iff (a := 3) (by norm_num)).mp h
    ⟨2, by norm_num⟩

/-- Витрина исключения `n = 2`: у 7² − 1 = 48 нет примитивного простого
делителя (a + 1 = 8 — степень двойки). -/
theorem no_primitive_seven_two : ¬ ∃ q, IsPrimitivePrimeDivisor 7 2 q := by
  intro h
  exact (exists_primitivePrimeDivisor_two_iff (a := 7) (by norm_num)).mp h
    ⟨3, by norm_num⟩

-- ============================================================
-- §7. МОСТ В ДЕЙСТВИИ + ПОЛНАЯ ФОРМУЛИРОВКА (цель)
-- ============================================================

/-- Мост в действии: `ord_23(2) = 11` из витрины (2, 11, 23). -/
theorem orderOf_two_zmod_23 : orderOf (2 : ZMod 23) = 11 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_eleven

/-- Мост в действии: `ord_37(10) = 3`. -/
theorem orderOf_ten_zmod_37 : orderOf (10 : ZMod 37) = 3 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_ten_three

/-- Следствие `n ∣ q - 1` в действии: `11 ∣ 23 - 1`. -/
theorem eleven_dvd_23_sub_one : 11 ∣ 23 - 1 :=
  dvd_sub_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_eleven

/-- **Формулировка Банга** (случай `b = 1` теоремы Зигмонди, Bang 1886):
для `2 ≤ a`, `2 ≤ n` число `a ^ n - 1` имеет примитивный простой делитель,
кроме `n = 2` при `a + 1 = 2 ^ k` и `(a, n) = (2, 6)`. Это — цель полной
формализации; в этом пилоте закрыты случаи `n = 2` (обе стороны),
`n = 3`, `n = 4` и исключение `(2, 6)`. -/
def BangStatement : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 2 ≤ n →
    ¬ (n = 2 ∧ ∃ k, a + 1 = 2 ^ k) → ¬ (a = 2 ∧ n = 6) →
      ∃ q, IsPrimitivePrimeDivisor a n q

/-- Срез `n = 2` формулировки Банга. -/
theorem bang_two (a : ℕ) (ha : 2 ≤ a) (h : ¬ ∃ k, a + 1 = 2 ^ k) :
    ∃ q, IsPrimitivePrimeDivisor a 2 q :=
  (exists_primitivePrimeDivisor_two_iff ha).mpr h

/-- Срез `n = 3` формулировки Банга (безусловно). -/
theorem bang_three (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 3 q :=
  exists_primitivePrimeDivisor_three ha

/-- Срез `n = 4` формулировки Банга (безусловно). -/
theorem bang_four (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 4 q :=
  exists_primitivePrimeDivisor_four ha

end ZsigmondyBang
