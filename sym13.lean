/-
# sym13.lean — k = 2: два вида симметрии и цепочные леммы чередования (база 10)

Пункты LEANIFY_PLAN §26–29 (агент A7; численные основания — ath/research/sym13_research.md,
sym13.py: p < 300, 0 нарушений). Модуль над `orbit_symmetry.lean` (namespace OrbitSymmetry):
переиспользуются `os_dn_comp`, `os_ls_palindrome/antisym`, `os_pow_half_eq_neg_one`,
`os_zmod_p_sub_eq_neg`, `os_rn_zmod`, `os_zmod_inj_lt`, `os_rn_ne_zero`, `os_rn_lt`.

Контекст k = 2: P простое, ord_P(10) = (P−1)/2 = T, A = ⟨10⟩ = QR, B = NQR, |A| = |B| = T.

Содержание:

* §27 `even_order_iff_neg_one_mem` — в циклической подгруппе ⟨g⟩ ⊆ ZMod p порядка T:
      T чётно ⟺ −1 ∈ ⟨g⟩ (⟺ ∃k, g^k = −1).
    Обе стороны: (⟹) `g^(T/2) = −1` (переиспользован `os_pow_half_eq_neg_one`);
    (⟸) g^k = −1 ⟹ g^(2k) = 1, T ∣ 2k, T ∤ k ⟹ T чётно.

* §26 «два вида симметрии» k = 2:
    dn_comp_ten  : d_i((P−n)/P) = 9 − d_i(n/P)          (специализация os_dn_comp, b = 10)
    reflect_mem_orbit_iff_neg_one_mem : (P−n) ∈ n·⟨10⟩ ⟺ ∃k, 10^k = −1
    reflect_mem_orbit_iff_even / _mod_four_one : ⟺ T чётно ⟺ P ≡ 1 (mod 4)
    reflect_even : T чётно ⟹ отражение сохраняет орбиту и χ(P−n) = χ(n)  (os_ls_palindrome)
    reflect_odd  : T нечётно ⟹ (P−n) ∉ орбиты n и χ(P−n) = −χ(n)        (os_ls_antisym)

* §28 чередование цепочек:
    IsQR/IsNQR; χ(mn) = χ(m)χ(n); m ∈ QR сохраняет χ, m ∈ NQR меняет знак;
    chi_ten (k=2): χ(10) = 1; chi_mem_orbit: элементы орбиты имеют один χ;
    chi_pow_chain: χ((n·m^j) mod P) = χ(m)^j·χ(n); nqr_chain_alternates (знак (−1)^j),
    nqr_chain_step (соседние шаги цепочки меняют знак).

* §29 полуход:
    pow_half_eq_neg_one_of_nqr : m ∈ NQR ⟹ m^T = −1 (критерий Эйлера)
    chain_half_step : m^T = −1 ⟹ n_{j+T} = P − n_j (для n_j = (n·m^j) mod P)
    nqr_chain_half_step — то же при IsNQR; nqr_chain_digit_complement — периоды
    второй половины 2T-цикла суть 9-комплементы первой (мост Theorem 12xxx).

* §5 свидетели: P = 13 (T = 6, ×2: 1,2,4,8,3,6 | 12,11,9,5,10,7), P = 67 (T = 33),
    ord_13(10) = 6, ord_67(10) = 33, 2 ∈ NQR у обоих, Fin-витрины полухода.

0 sorry/axiom/admit/native_decide/unsafe. Всё параметрически по P; [Fact p.Prime].
-/

import orbit_symmetry
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

noncomputable section

open OrbitSymmetry

namespace Sym13

-- ============================================================
-- §0. ЭЛЕМЕНТАРНЫЕ ФАКТЫ О БАЗЕ 10 И ПРОСТОМ P
-- ============================================================

/-- gcd(10, p) = 1 для простого p ∉ {2, 5}. -/
theorem coprime_ten (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Nat.Coprime 10 p := by
  have hp : p.Prime := Fact.out
  rw [Nat.coprime_comm]
  refine (hp.coprime_iff_not_dvd).mpr ?_
  intro h
  have h10 : p ∣ 2 * 5 := by norm_num at h ⊢; exact h
  rcases hp.dvd_mul.mp h10 with h2 | h5
  · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp h2
    exact hp2 this
  · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5
    exact hp5 this

/-- 10 ≠ 0 в ZMod p (p ∉ {2, 5}). -/
theorem ten_ne_zero (p : ℕ) [Fact p.Prime] (hcop : Nat.Coprime 10 p) :
    ((10 : ℕ) : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp hz
  have hg : p ∣ Nat.gcd 10 p := Nat.dvd_gcd hd (dvd_refl p)
  have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hcop.gcd_eq_one] using hg)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- p / 2 = (p − 1) / 2 для нечётного простого p (p ≠ 2). -/
theorem div_two_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : p / 2 = (p - 1) / 2 := by
  have h : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp2
  omega

/-- Чётность половины: (p−1)/2 чётно ⟺ p ≡ 1 (mod 4) (p нечётно). -/
theorem even_half_iff_mod_four_one (p : ℕ) (hp : p % 2 = 1) :
    Even ((p - 1) / 2) ↔ p % 4 = 1 := by
  have hpe : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  constructor
  · rintro ⟨m, hm⟩
    rcases h4 with h | h
    · exact h
    · exfalso
      have hhalf : (p - 1) / 2 = 2 * (p / 4) + 1 := by omega
      omega
  · intro h
    exact ⟨p / 4, by omega⟩

/-- Нечётность половины: (p−1)/2 нечётно ⟺ p ≡ 3 (mod 4) (p нечётно). -/
theorem odd_half_iff_mod_four_three (p : ℕ) (hp : p % 2 = 1) :
    Odd ((p - 1) / 2) ↔ p % 4 = 3 := by
  rw [← Nat.not_even_iff_odd, even_half_iff_mod_four_one p hp]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hpe : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
    omega
  omega

-- ============================================================
-- §1. §27: В ЦИКЛИЧЕСКОЙ ПОДГРУППЕ ⟨g⟩: T ЧЁТНО ⟺ −1 ∈ ⟨g⟩
-- ============================================================

/-- Если g^k = −1 (p ≠ 2), то порядок g чётен: g^(2k) = 1 ⟹ T ∣ 2k;
если бы T было нечётно, T ∣ k (взаимная простота с 2) и g^k = 1 = −1 — противоречие. -/
theorem even_orderOf_of_pow_eq_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {g : ZMod p} {k : ℕ} (hk : g ^ k = -1) : Even (orderOf g) := by
  have h2k : g ^ (k + k) = 1 := by rw [pow_add, hk, neg_mul_neg, one_mul]
  have hdvd : orderOf g ∣ k + k := orderOf_dvd_iff_pow_eq_one.mpr h2k
  by_contra hnot
  have hnotdvd : ¬ 2 ∣ orderOf g := fun h => hnot (even_iff_two_dvd.mpr h)
  have hcop : Nat.Coprime (orderOf g) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnotdvd).symm
  have hdk : orderOf g ∣ k := hcop.dvd_of_dvd_mul_left (by rw [two_mul]; exact hdvd)
  have h1 : g ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hdk
  rw [h1] at hk
  haveI : Fact (2 < p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  exact ZMod.neg_one_ne_one hk.symm

/-- orderOf g ≠ 0 для g ≠ 0 (малая теорема Ферма: g^(p−1) = 1). -/
theorem orderOf_ne_zero_of_ne_zero (p : ℕ) [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0) :
    orderOf g ≠ 0 := by
  have hpow : g ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg
  have hd : orderOf g ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact (Nat.pos_of_dvd_of_pos hd (by omega)).ne'

/-- Полуход: при чётном порядке T = orderOf g выполнено g^(T/2) = −1
((g^(T/2))² = 1, ≠ 1, а в поле корни x² = 1 суть ±1). -/
theorem pow_half_eq_neg_one_of_even_orderOf (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {g : ZMod p} (hg : g ≠ 0) (hev : Even (orderOf g)) :
    g ^ (orderOf g / 2) = -1 := by
  have hT : orderOf g ≠ 0 := orderOf_ne_zero_of_ne_zero p hg
  have h2 : orderOf g = 2 * (orderOf g / 2) :=
    (Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)).symm
  have hpos : 0 < orderOf g / 2 := by
    obtain ⟨m, hm⟩ := hev
    have h2m : orderOf g = 2 * m := by omega
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact absurd (by omega : orderOf g = 0) hT
      · exact h
    rw [h2m, Nat.mul_div_cancel_left m (by norm_num)]
    exact hm0
  exact os_pow_half_eq_neg_one p (b := g) rfl h2 hpos

/-- ***§27 (главная формулировка).*** Для g ≠ 0 в ZMod p (p ≠ 2):
порядок T = orderOf g чётен ⟺ −1 лежит в циклической подгруппе ⟨g⟩,
т.е. ∃ k, g^k = −1. Прямая сторона — `pow_half_eq_neg_one_of_even_orderOf`
(T/2), обратная — `even_orderOf_of_pow_eq_neg_one`. -/
theorem even_order_iff_neg_one_mem (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {g : ZMod p} (hg : g ≠ 0) :
    Even (orderOf g) ↔ ∃ k : ℕ, g ^ k = -1 :=
  ⟨fun hev => ⟨orderOf g / 2, pow_half_eq_neg_one_of_even_orderOf p hp2 hg hev⟩,
   fun ⟨_, hk⟩ => even_orderOf_of_pow_eq_neg_one p hp2 hk⟩

/-- Следствие §27: при нечётном порядке −1 ∉ ⟨g⟩. -/
theorem not_neg_one_mem_of_odd_order (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {g : ZMod p} (hg : g ≠ 0) (hodd : Odd (orderOf g)) :
    ¬∃ k : ℕ, g ^ k = -1 := by
  rw [← even_order_iff_neg_one_mem p hp2 hg]
  exact Nat.not_even_iff_odd.mpr hodd

-- ============================================================
-- §2. §26: КОМПЛЕМЕНТ ЦИФР И ДВА ВИДА ОТРАЖЕНИЯ ОРБИТ (k = 2, база 10)
-- ============================================================

/-- Мостик: os_dn p b 1 i = os_d p b i (числитель 1). -/
theorem dn_one_eq_d (p b i : ℕ) : os_dn p b 1 i = os_d p b i := by
  simp [os_dn, os_d, os_rn, os_r]

/-- ***Theorem 12xxx для базы 10:*** d_i((P−n)/P) = 9 − d_i(n/P) —
поразрядный 9-комплемент периода дроби n/P. -/
theorem dn_comp_ten (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hn1 : 1 ≤ n) (hnp : n < p) (i : ℕ) :
    os_dn p 10 (p - n) i = 9 - os_dn p 10 n i := by
  have h := os_dn_comp (p := p) (b := 10) (n := n) (coprime_ten p hp2 hp5)
    (by norm_num) hn1 hnp i
  simpa using h

/-- Следствие: период (P−1)/P — 9-комплемент периода 1/P (n = 1). -/
theorem d_comp_ten (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (i : ℕ) :
    os_dn p 10 (p - 1) i = 9 - os_dn p 10 1 i := by
  have hp3 : 1 < p := by have := (Fact.out : p.Prime).two_le; omega
  exact dn_comp_ten p 1 hp2 hp5 (le_refl 1) hp3 i

/-- Теорема H для базы 10: (10 : ZMod p)^h = −1 ⟹ d_{i+h} = 9 − d_i. -/
theorem d_shift_ten (p h i : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hb : (10 : ZMod p) ^ h = -1) :
    os_d p 10 (i + h) = 9 - os_d p 10 i := by
  have h := os_digit_shift_h (p := p) (b := 10) (h := h) (i := i)
    (coprime_ten p hp2 hp5) (by norm_num) hb
  simpa using h

/-- Теорема H в терминах T = ord_P(10) = 2h: d_{i+h} = 9 − d_i. -/
theorem nine_sym_ten (p T h : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hord : orderOf (10 : ZMod p) = T) (hT : T = 2 * h) (hpos : 0 < h) {i : ℕ}
    (hi : i + h < T) :
    os_d p 10 (i + h) = 9 - os_d p 10 i := by
  have h := os_nine_sym p 10 T h (coprime_ten p hp2 hp5) (by norm_num) hord hT hpos hi
  simpa using h

/-- Орбита числителя n (при умножении на 10): n·⟨10⟩ ⊆ ZMod p. -/
def orbit (p : ℕ) (n : ZMod p) : Set (ZMod p) :=
  {x | ∃ k : ℕ, (10 : ZMod p) ^ k * n = x}

/-- Отражение n ↦ P−n: (P−n) лежит в орбите n ⟺ −1 ∈ ⟨10⟩ (∃k, 10^k = −1):
(P−n) ≡ −n, а n — обратимый элемент кольца ZMod p (0 < n < p). -/
theorem reflect_mem_orbit_iff_neg_one_mem (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn1 : 1 ≤ n) (hnp : n < p) :
    (((p - n : ℕ) : ZMod p)) ∈ orbit p ((n : ℕ) : ZMod p) ↔
      ∃ k : ℕ, (10 : ZMod p) ^ k = -1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hpn : (((p - n : ℕ) : ZMod p)) = -((n : ℕ) : ZMod p) :=
      os_zmod_p_sub_eq_neg p n (le_of_lt hnp)
    rw [hpn] at hk
    have hnz : ((n : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp hz
      have hle : p ≤ n := Nat.le_of_dvd (by omega) hd
      omega
    have hzero : (((10 : ZMod p) ^ k + 1) * ((n : ℕ) : ZMod p)) = 0 := by
      rw [add_mul, one_mul, hk, neg_add_cancel]
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact ⟨k, eq_neg_of_add_eq_zero_left h1⟩
    · exact absurd h2 hnz
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, neg_one_mul, os_zmod_p_sub_eq_neg p n (le_of_lt hnp)]⟩

/-- Отражение сохраняет орбиту ⟺ T = ord_P(10) чётно (связь §26 и §27). -/
theorem reflect_mem_orbit_iff_even (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {n : ℕ} (hn1 : 1 ≤ n) (hnp : n < p) :
    (((p - n : ℕ) : ZMod p)) ∈ orbit p ((n : ℕ) : ZMod p) ↔
      Even (orderOf (10 : ZMod p)) := by
  rw [reflect_mem_orbit_iff_neg_one_mem p hn1 hnp]
  exact (even_order_iff_neg_one_mem p hp2 (ten_ne_zero p (coprime_ten p hp2 hp5))).symm

/-- То же в терминах P: (P−n) в орбите n ⟺ P ≡ 1 (mod 4) (при k = 2, T = (P−1)/2). -/
theorem reflect_mem_orbit_iff_mod_four_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp5 : p ≠ 5) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) {n : ℕ}
    (hn1 : 1 ≤ n) (hnp : n < p) :
    (((p - n : ℕ) : ZMod p)) ∈ orbit p ((n : ℕ) : ZMod p) ↔ p % 4 = 1 := by
  rw [reflect_mem_orbit_iff_even p hp2 hp5 hn1 hnp, hord]
  exact even_half_iff_mod_four_one p
    ((Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp2)

/-- ***§26, тип I (T чётно, P ≡ 1 mod 4):*** отражение сохраняет орбиту,
а символы Лежандра совпадают (палиндром): (P−n/P) = (n/P). -/
theorem reflect_even (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) {n : ℕ} (hn1 : 1 ≤ n) (hnp : n < p)
    (hev : Even (orderOf (10 : ZMod p))) :
    (((p - n : ℕ) : ZMod p)) ∈ orbit p ((n : ℕ) : ZMod p) ∧
      legendreSym p (((p - n : ℕ) : ℤ)) = legendreSym p (n : ℤ) := by
  have hpodd : p % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp2
  have hp4 : p % 4 = 1 := by
    rw [← even_half_iff_mod_four_one p hpodd, ← hord]
    exact hev
  exact ⟨(reflect_mem_orbit_iff_even p hp2 hp5 hn1 hnp).mpr hev,
    os_ls_palindrome p n hp4 (le_of_lt hnp)⟩

/-- ***§26, тип II (T нечётно, P ≡ 3 mod 4):*** отражение обменивает орбиты:
(P−n) не лежит в орбите n и символ Лежандра меняет знак (антисимметрия). -/
theorem reflect_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) {n : ℕ} (hn1 : 1 ≤ n) (hnp : n < p)
    (hodd : Odd (orderOf (10 : ZMod p))) :
    ¬ ((((p - n : ℕ) : ZMod p)) ∈ orbit p ((n : ℕ) : ZMod p)) ∧
      legendreSym p (((p - n : ℕ) : ℤ)) = -legendreSym p (n : ℤ) := by
  have hpodd : p % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp2
  have hp3 : p % 4 = 3 := by
    rw [← odd_half_iff_mod_four_three p hpodd, ← hord]
    exact hodd
  exact ⟨fun hmem => (Nat.not_even_iff_odd.mpr hodd)
      ((reflect_mem_orbit_iff_even p hp2 hp5 hn1 hnp).mp hmem),
    os_ls_antisym p n hp3 (le_of_lt hnp)⟩

-- ============================================================
-- §3. §28: ЧЕРЕДОВАНИЕ ЦЕПОЧЕК (m ∈ QR сохраняет χ, m ∈ NQR меняет знак)
-- ============================================================

/-- m — квадратичный вычет (QR) по модулю p: χ(m) = 1. -/
abbrev IsQR (p : ℕ) [Fact p.Prime] (m : ℕ) : Prop := legendreSym p (m : ℤ) = 1

/-- m — невычет (NQR): χ(m) = −1. -/
abbrev IsNQR (p : ℕ) [Fact p.Prime] (m : ℕ) : Prop := legendreSym p (m : ℤ) = -1

/-- Мультипликативность символа Лежандра на натуральных аргументах. -/
theorem chi_mul_nat (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    legendreSym p (((m * n : ℕ)) : ℤ) = legendreSym p (m : ℤ) * legendreSym p (n : ℤ) := by
  rw [Nat.cast_mul, legendreSym.mul]

/-- m ∈ QR сохраняет класс: χ(m·n) = χ(n). -/
theorem qr_preserves_chi (p : ℕ) [Fact p.Prime] {m n : ℕ} (hm : IsQR p m) :
    legendreSym p (((m * n : ℕ)) : ℤ) = legendreSym p (n : ℤ) := by
  have hm' : legendreSym p (m : ℤ) = 1 := hm
  rw [chi_mul_nat, hm', one_mul]

/-- m ∈ NQR обменивает класс: χ(m·n) = −χ(n). -/
theorem nqr_swaps_chi (p : ℕ) [Fact p.Prime] {m n : ℕ} (hm : IsNQR p m) :
    legendreSym p (((m * n : ℕ)) : ℤ) = -legendreSym p (n : ℤ) := by
  have hm' : legendreSym p (m : ℤ) = -1 := hm
  rw [chi_mul_nat, hm']
  ring

/-- χ(10) = 1 в условиях k = 2 (ord_P(10) = (P−1)/2): 10 — квадрат,
ибо 10^((P−1)/2) = 1 (критерий Эйлера). Форма `quadraticChar`. -/
theorem chi_ten (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    quadraticChar (ZMod p) (10 : ZMod p) = 1 := by
  have h10 : ((10 : ℕ) : ZMod p) ≠ 0 := ten_ne_zero p (coprime_ten p hp2 hp5)
  have hpow1 : (10 : ZMod p) ^ (p / 2) = 1 := by
    rw [div_two_eq p hp2, ← hord]
    exact pow_orderOf_eq_one (10 : ZMod p)
  exact (quadraticChar_one_iff_isSquare h10).mpr
    ((ZMod.euler_criterion (p := p) h10).mpr hpow1)

/-- χ(10) = 1 в форме legendreSym. -/
theorem chi_ten_legendre (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    legendreSym p (10 : ℤ) = 1 := by
  show quadraticChar (ZMod p) ((10 : ℤ) : ZMod p) = 1
  rw [show ((10 : ℤ) : ZMod p) = (10 : ZMod p) by norm_num]
  exact chi_ten p hp2 hp5 hord

/-- Степени 10 не меняют χ: χ(10^k) = 1 при k = 2 (следствие χ(10) = 1). -/
theorem chi_pow_ten (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) (k : ℕ) :
    quadraticChar (ZMod p) ((10 : ZMod p) ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, map_mul, chi_ten p hp2 hp5 hord, ih, one_mul]

/-- Вся орбита n лежит в χ-слое числа n: элементы орбиты сохраняют χ
(следствие χ(10) = 1). Т.о. смена χ по цепочке означает смену орбиты. -/
theorem chi_mem_orbit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) {n x : ZMod p}
    (hx : x ∈ orbit p n) :
    quadraticChar (ZMod p) x = quadraticChar (ZMod p) n := by
  rcases hx with ⟨k, hk⟩
  rw [← hk, map_mul, chi_pow_ten p hp2 hp5 hord k, one_mul]

/-- Символ Лежандра вдоль цепочки n_j = (n·m^j) mod P:
χ(n_j) = χ(m)^j·χ(n). -/
theorem chi_pow_chain (p : ℕ) [Fact p.Prime] (m n j : ℕ) :
    legendreSym p (((n * m ^ j) % p : ℕ) : ℤ) =
      legendreSym p (m : ℤ) ^ j * legendreSym p (n : ℤ) := by
  have hcast : ((((n * m ^ j) % p : ℕ) : ℤ) : ZMod p) =
      ((((n * m ^ j : ℕ)) : ℤ) : ZMod p) := by
    push_cast
    rfl
  rw [os_ls_eq_of_zmod_eq (p := p) hcast]
  rw [Nat.cast_mul, Nat.cast_pow, legendreSym.mul]
  have hpow : ∀ j : ℕ, legendreSym p ((m : ℤ) ^ j) = legendreSym p (m : ℤ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]
  rw [hpow j]
  ring

/-- Цепочка ×m при m ∈ QR: χ не меняется вдоль всей цепочки. -/
theorem qr_chain_preserves (p : ℕ) [Fact p.Prime] {m n : ℕ} (hm : IsQR p m) (j : ℕ) :
    legendreSym p (((n * m ^ j) % p : ℕ) : ℤ) = legendreSym p (n : ℤ) := by
  rw [chi_pow_chain]
  have hm' : legendreSym p (m : ℤ) = 1 := hm
  rw [hm', one_pow, one_mul]

/-- ***§28, чередование:*** m ∈ NQR ⟹ χ(n_j) = (−1)^j·χ(n) — строгое
чередование классов вдоль цепочки n_j = (n·m^j) mod P. -/
theorem nqr_chain_alternates (p : ℕ) [Fact p.Prime] {m n : ℕ} (hm : IsNQR p m) (j : ℕ) :
    legendreSym p (((n * m ^ j) % p : ℕ) : ℤ) = (-1 : ℤ) ^ j * legendreSym p (n : ℤ) := by
  rw [chi_pow_chain]
  have hm' : legendreSym p (m : ℤ) = -1 := hm
  rw [hm']

/-- Соседние элементы цепочки ×m (m ∈ NQR) лежат в разных классах:
χ(n_{j+1}) = −χ(n_j). -/
theorem nqr_chain_step (p : ℕ) [Fact p.Prime] {m n : ℕ} (hm : IsNQR p m) (j : ℕ) :
    legendreSym p (((n * m ^ (j + 1)) % p : ℕ) : ℤ) =
      -legendreSym p (((n * m ^ j) % p : ℕ) : ℤ) := by
  rw [nqr_chain_alternates p hm (j + 1), nqr_chain_alternates p hm j, pow_succ]
  ring

-- ============================================================
-- §4. §29: ПОЛУХОД ЦЕПОЧКИ — m ∈ NQR ⟹ n_{j+T} = P − n_j
-- ============================================================

/-- Критерий Эйлера для NQR: m ∈ NQR ⟹ m^((P−1)/2) = −1 в ZMod p.
(m^((p−1)/2) ≡ χ(m) = −1 по `legendreSym.eq_pow`; p нечётно.) -/
theorem pow_half_eq_neg_one_of_nqr (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    (hm : IsNQR p m) : (m : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have hm' : legendreSym p (m : ℤ) = -1 := hm
  have h := legendreSym.eq_pow (p := p) (m : ℤ)
  rw [hm'] at h
  rw [div_two_eq p hp2] at h
  simpa using h.symm

/-- m ∈ NQR ⟹ (m : ZMod p) ≠ 0 (χ(m) ≠ 0). -/
theorem nqr_cast_ne_zero (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : IsNQR p m) :
    (m : ZMod p) ≠ 0 := by
  intro hz
  have h0 : legendreSym p (m : ℤ) = 0 :=
    (legendreSym.eq_zero_iff p (m : ℤ)).mpr (by simpa using hz)
  have h1 : legendreSym p (m : ℤ) = -1 := hm
  rw [h0] at h1
  norm_num at h1

/-- (m : ZMod p) ≠ 0 ⟹ gcd(m, p) = 1. -/
theorem coprime_of_cast_ne_zero (p : ℕ) [Fact p.Prime] {m : ℕ}
    (hm : (m : ZMod p) ≠ 0) : Nat.Coprime m p := by
  rw [Nat.coprime_comm]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr
    (fun hd => hm ((ZMod.natCast_eq_zero_iff m p).mpr hd))

/-- Полуход цепочки (общая форма): если m^T = −1 (в ZMod p), то на позициях,
различённых на T, остатки цепочки n_j = (n·m^j) mod P комплементарны:
n_{j+T} = P − n_j. -/
theorem chain_half_step (p : ℕ) [Fact p.Prime] {m n T : ℕ}
    (hm : (m : ZMod p) ≠ 0) (hT : (m : ZMod p) ^ T = -1)
    (hn1 : 1 ≤ n) (hnp : n < p) (j : ℕ) :
    os_rn p m n (j + T) = p - os_rn p m n j := by
  have hp0 : 0 < p := by have := (Fact.out : p.Prime).two_le; omega
  have hcopm : Nat.Coprime m p := coprime_of_cast_ne_zero p hm
  have hcopn : Nat.Coprime n p := os_coprime_of_lt_prime hn1 hnp
  have hr0 : 0 < os_rn p m n j :=
    Nat.pos_of_ne_zero (os_rn_ne_zero p m n hcopm hcopn j)
  have hrp : os_rn p m n j < p := os_rn_lt p m n j hp0
  have hlhs : ((os_rn p m n (j + T) : ℕ) : ZMod p) =
      -(((os_rn p m n j : ℕ)) : ZMod p) := by
    calc
      ((os_rn p m n (j + T) : ℕ) : ZMod p)
          = (n : ZMod p) * (m : ZMod p) ^ (j + T) := os_rn_zmod p m n (j + T)
      _ = (n : ZMod p) * ((m : ZMod p) ^ j * (m : ZMod p) ^ T) := by rw [pow_add]
      _ = ((os_rn p m n j : ℕ) : ZMod p) * (m : ZMod p) ^ T := by
            rw [os_rn_zmod p m n j]
            ring
      _ = ((os_rn p m n j : ℕ) : ZMod p) * (-1) := by rw [hT]
      _ = -(((os_rn p m n j : ℕ)) : ZMod p) := by ring
  have hrhs : ((p - os_rn p m n j : ℕ) : ZMod p) =
      -(((os_rn p m n j : ℕ)) : ZMod p) :=
    os_zmod_p_sub_eq_neg p (os_rn p m n j) (Nat.le_of_lt hrp)
  exact os_zmod_inj_lt (p := p) (os_rn_lt p m n (j + T) hp0) (by omega)
    (by rw [hlhs, hrhs])

/-- ***§29 (основной):*** m ∈ NQR ⟹ на полуходе T = (P−1)/2 цепочка ×m
отрицается: n_{j+T} = P − n_j. -/
theorem nqr_chain_half_step (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m n : ℕ}
    (hm : IsNQR p m) (hn1 : 1 ≤ n) (hnp : n < p) (j : ℕ) :
    os_rn p m n (j + (p - 1) / 2) = p - os_rn p m n j :=
  chain_half_step p (nqr_cast_ne_zero p hm) (pow_half_eq_neg_one_of_nqr p hp2 hm) hn1 hnp j

/-- Следствие §29 (мост к Theorem 12xxx): цифры периода члена n_{j+T}
цепочки ×m (m ∈ NQR) — поразрядный 9-комплемент цифр периода n_j. -/
theorem nqr_chain_digit_complement (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {m n : ℕ} (hm : IsNQR p m) (hn1 : 1 ≤ n) (hnp : n < p) (j i : ℕ) :
    os_dn p 10 (os_rn p m n (j + (p - 1) / 2)) i =
      9 - os_dn p 10 (os_rn p m n j) i := by
  have hstep : os_rn p m n (j + (p - 1) / 2) = p - os_rn p m n j :=
    nqr_chain_half_step p hp2 hm hn1 hnp j
  have hp0 : 0 < p := by have := (Fact.out : p.Prime).two_le; omega
  have hcopm : Nat.Coprime m p := coprime_of_cast_ne_zero p (nqr_cast_ne_zero p hm)
  have hcopn : Nat.Coprime n p := os_coprime_of_lt_prime hn1 hnp
  have h1 : 1 ≤ os_rn p m n j :=
    Nat.pos_of_ne_zero (os_rn_ne_zero p m n hcopm hcopn j)
  have h2 : os_rn p m n j < p := os_rn_lt p m n j hp0
  rw [hstep]
  exact dn_comp_ten p (os_rn p m n j) hp2 hp5 h1 h2 i

-- ============================================================
-- §5. СВИДЕТЕЛИ: P = 13 (T = 6, тип I) И P = 67 (T = 33, тип II)
-- ============================================================

section Witnesses

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- Порядок по проверке делителей: x^N = 1 и x^d ≠ 1 при d | N, d < N.
[копия HalfPowerNegOne.orderOf_eq_of_pow, rc=0] -/
theorem orderOf_eq_of_pow {M : Type*} [Monoid M] {x : M} {N : ℕ} (hN : N ≠ 0)
    (hpow : x ^ N = 1) (hne : ∀ d : ℕ, d ∣ N → d < N → x ^ d ≠ 1) :
    orderOf x = N := by
  have hdvd : orderOf x ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  apply le_antisymm
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · by_contra hlt
    have hlt' : orderOf x < N :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd)
        (fun heq => hlt (le_of_eq heq.symm))
    exact (hne (orderOf x) hdvd hlt') (pow_orderOf_eq_one x)

-- --- P = 13: ord_13(10) = 6 = (13−1)/2 (k = 2, T чётно) ---

theorem witness_13_ten_order : orderOf (10 : ZMod 13) = 6 := by
  refine orderOf_eq_of_pow (x := (10 : ZMod 13)) (N := 6) (by norm_num) (by decide) ?_
  intro d hd hlt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by
    interval_cases d <;> (first | (norm_num at hd; done) | decide)
  rcases hcases with rfl | rfl | rfl <;> decide

theorem witness_13_ten_even : Even (orderOf (10 : ZMod 13)) := by
  rw [witness_13_ten_order]; decide

/-- 12/13 = 1 − 1/13 остаётся в орбите 1 (тип I, отражение сохраняет орбиту). -/
theorem witness_13_reflect_preserves :
    (((13 - 1 : ℕ) : ZMod 13)) ∈ orbit 13 ((1 : ℕ) : ZMod 13) :=
  (reflect_even 13 (by norm_num) (by norm_num) witness_13_ten_order
    (by norm_num) (by norm_num) witness_13_ten_even).1

/-- χ(12/13) = χ(1/13) (палиндром). -/
theorem witness_13_ls_palindrome :
    legendreSym 13 (12 : ℤ) = legendreSym 13 (1 : ℤ) :=
  os_ls_palindrome 13 1 (by norm_num) (by norm_num)

/-- 10-комплемент: d_i(12/13) = 9 − d_i(1/13) (пример Theorem 12xxx). -/
theorem witness_13_digit_complement (i : ℕ) :
    os_dn 13 10 12 i = 9 - os_dn 13 10 1 i :=
  dn_comp_ten 13 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) i

/-- Численная сверка комплемента периода 076923 → 923076 (i = 0..3). -/
example : os_dn 13 10 12 0 = 9 - os_dn 13 10 1 0 ∧
    os_dn 13 10 12 1 = 9 - os_dn 13 10 1 1 ∧
    os_dn 13 10 12 2 = 9 - os_dn 13 10 1 2 ∧
    os_dn 13 10 12 3 = 9 - os_dn 13 10 1 3 := by decide

/-- 2 ∈ NQR mod 13 (2^6 ≡ −1). -/
theorem witness_13_two_isNQR : IsNQR 13 2 := by decide

/-- Свидетель полухода: 2^6 ≡ −1 (mod 13). -/
theorem witness_13_two_pow_half : (2 : ZMod 13) ^ 6 = -1 := by decide

/-- Витрина §29 для P = 13 (T = 6): цепочка ×2, вторая половина — отрицание
первой: n_{j+6} = 13 − n_j. Численная сверка списка
1,2,4,8,3,6 | 12,11,9,5,10,7. -/
theorem witness_13_chain_half : ∀ j : Fin 6,
    (2 : ℕ) ^ (j.val + 6) % 13 = 13 - (2 : ℕ) ^ j.val % 13 := by decide

/-- То же — из общей теоремы §29 (полуход как следствие). -/
theorem witness_13_chain_half_theorem (j : Fin 6) :
    os_rn 13 2 1 (j.val + 6) = 13 - os_rn 13 2 1 j.val :=
  nqr_chain_half_step 13 (by norm_num) witness_13_two_isNQR
    (by norm_num) (by norm_num) j.val

/-- Чередование классов для P = 13, m = 2: χ(2^j mod 13) = (−1)^j. -/
theorem witness_13_chain_alternates (j : ℕ) :
    legendreSym 13 (((1 * 2 ^ j) % 13 : ℕ) : ℤ) = (-1 : ℤ) ^ j := by
  have h := nqr_chain_alternates (p := 13) (m := 2) (n := 1) witness_13_two_isNQR j
  simpa using h

-- --- P = 67: ord_67(10) = 33 = (67−1)/2 (k = 2, T нечётно) ---

theorem witness_67_ten_order : orderOf (10 : ZMod 67) = 33 := by
  refine orderOf_eq_of_pow (x := (10 : ZMod 67)) (N := 33) (by norm_num) (by decide) ?_
  intro d hd hlt
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
  have hcases : d = 1 ∨ d = 3 ∨ d = 11 := by
    interval_cases d <;> (first | (norm_num at hd; done) | decide)
  rcases hcases with rfl | rfl | rfl <;> decide

theorem witness_67_ten_odd : Odd (orderOf (10 : ZMod 67)) := by
  rw [witness_67_ten_order]; decide

/-- 66/67 = 1 − 1/67 НЕ лежит в орбите 1 (тип II, отражение обменивает орбиты). -/
theorem witness_67_reflect_swaps :
    ¬ ((((67 - 1 : ℕ)) : ZMod 67) ∈ orbit 67 ((1 : ℕ) : ZMod 67)) :=
  (reflect_odd 67 (by norm_num) (by norm_num) witness_67_ten_order
    (by norm_num) (by norm_num) witness_67_ten_odd).1

/-- χ(66/67) = −χ(1/67) (антисимметрия). -/
theorem witness_67_ls_antisym :
    legendreSym 67 (66 : ℤ) = -legendreSym 67 (1 : ℤ) :=
  os_ls_antisym 67 1 (by norm_num) (by norm_num)

/-- 2 ∈ NQR mod 67 (2^33 ≡ −1). -/
theorem witness_67_two_isNQR : IsNQR 67 2 := by decide

/-- Свидетель полухода: 2^33 ≡ −1 (mod 67). -/
theorem witness_67_two_pow_half : (2 : ZMod 67) ^ 33 = -1 := by decide

/-- Витрина §29 для P = 67 (T = 33): n_{j+33} = 67 − n_j для цепочки ×2. -/
theorem witness_67_chain_half : ∀ j : Fin 33,
    (2 : ℕ) ^ (j.val + 33) % 67 = 67 - (2 : ℕ) ^ j.val % 67 := by decide

end Witnesses

end Sym13

end
