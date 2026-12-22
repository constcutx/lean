import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import orbit_symmetry
import x_alt_numerator
import x_alt_master
import x_alt_kn_n

/-!
# x_invariants.lean — X-ИНВАРИАНТЫ ЦИФР (LEANIFY-2, план LEANIFY §32, агент A7)

Источник: `ath/research/k_orbits_research.md` §4.1 «Телескоп X» (численные
проверки: X(p−n) = −X / 9−X — 5650/5650; X(n·10^s) = (−1)^s·X(n) при чётном T —
33 724/33 724; X(10n) = 2d₀−X при нечётном T — 1408/1408).

X(n/P) := Σ_{i<T} (−1)^i·d_i(n/P) — знакопеременная сумма первых T цифр периода
дроби n/P в базе b (T — длина периода, T = ord_p(b); d_i = ⌊b·((n·b^i) mod p)/p⌋).
Пакет доказывает три семейства инвариантов ПОВЕРХ машинерии DFT-3:

* **отражение** `xi_reflect_even / xi_reflect_odd`:
      X(p−n) = −X(n)            (T чётно),
      X(p−n) = (b−1) − X(n)     (T нечётно; для b = 10 это «9 − X»),
  — прямое следствие поразрядного комплемента `OrbitSymmetry.osy_compl_digit`
    (теорема H/12xxx, уже rc=0) и знакопеременной суммы знаков (Σ(−1)^i = 0/1);
* **сдвиг на s знаков** `xi_shift_even` (T чётно):
      X((n·b^s mod p)/P) = (−1)^s·X(n),
  — сдвиг цифр (`xi_digit_shift`: период дроби (n·b^s mod p)/p — циклический
    сдвиг периода n/p на s) + переиндексация `XAltNumerator.xn_sum_cyclic`
    (готовая generic-лемма DFT-3, ср. вывод xn_main);
* **сдвиг на один знак при нечётном T** `xi_shift_one_odd`:
      X((n·b mod p)/P) = 2·d₀(n) − X(n),
  — тот же сдвиг цифр + разбор суммы по последнему члену (знак (−1)^{T−1} = +1).

СВЕРКА С МАСТЕР-ТЕОРЕМОЙ (`xam_master`): для полного периода (k = 1,
p ≡ 3 mod 4) отражение X(p−n) = −X(n) выводится независимо из мастер-теоремы
`XAltMaster.xam_master` (через антисимметрию символа Лежандра
`OrbitSymmetry.os_ls_antisym`) — `xam_reflect`; численный/формульный мост
`xi_X_eq_xkn_n_X` связывает определения пакета с DFT-3 (`XAltKnN.xkn_n_X`).

СПЕЦИАЛИЗАЦИИ к общему k-му рептенду (ord_p(b) = (p−1)/k): `xkn_reflect_even`,
`xkn_reflect_odd`, `xkn_shift_even`, `xkn_shift_one_odd`.

0 sorry/axiom/native_decide. Только полные имена. Реестры не трогаются.
Остальные цели (телескоп нечётного T, твист-характер §4.5) — в §9 (TODO).
-/

noncomputable section

open scoped BigOperators

namespace XInvariants

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- X_T(n/P) := Σ_{i<T} (−1)^i·d_i(n/P) — знакопеременная сумма первых T цифр
периода n/P (цифры d_i = OrbitSymmetry.osy_d p b n i = ⌊b·((n·b^i) mod p)/p⌋;
при T = ord_p(b) это сумма по всему периоду дроби n/p). -/
def xi_X (T p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b n i : ℤ)

/-- Σ_{i<T} (−1)^i — знакопеременная сумма знаков (0 при чётном T, 1 при
нечётном; мера «нечётности» T в X-инвариантах). -/
def xi_altSum (T : ℕ) : ℤ :=
  ∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i

/-- Сдвиг числителя на s знаков: n ↦ (n·b^s) mod p (период дроби сдвигается
циклически на s позиций). -/
def xi_shift (p b n s : ℕ) : ℕ := (n * b ^ s) % p

-- ============================================================
-- §2. ЗНАКОПЕРЕМЕННАЯ СУММА ЗНАКОВ: 0 / 1 по чётности T
-- ============================================================

/-- Σ_{i<2m}(−1)^i = 0. -/
theorem xi_altSum_two_mul (m : ℕ) : xi_altSum (2 * m) = 0 := by
  unfold xi_altSum
  exact OrbitSymmetry.osy_alt_sum_zero m

/-- Σ_{i<T}(−1)^i = 0 при чётном T. -/
theorem xi_altSum_even (T : ℕ) (hT : Even T) : xi_altSum T = 0 := by
  obtain ⟨m, hm⟩ := hT
  have h2 : T = 2 * m := by omega
  unfold xi_altSum
  rw [h2]
  exact OrbitSymmetry.osy_alt_sum_zero m

/-- Σ_{i<T}(−1)^i = 1 при нечётном T. -/
theorem xi_altSum_odd (T : ℕ) (hT : Odd T) : xi_altSum T = 1 := by
  obtain ⟨m, hm⟩ := hT
  unfold xi_altSum
  rw [hm, Finset.sum_range_succ]
  rw [OrbitSymmetry.osy_alt_sum_zero m, OrbitSymmetry.osy_sgn_two_mul m]
  norm_num

/-- (−1)^{i+1} = −(−1)^i. -/
theorem xi_sgn_succ (i : ℕ) :
    OrbitSymmetry.osy_sgn (i + 1) = -OrbitSymmetry.osy_sgn i := by
  unfold OrbitSymmetry.osy_sgn
  rw [pow_succ]
  ring

-- ============================================================
-- §3. КОМПЛЕМЕНТ ЦИФР И ОТРАЖЕНИЕ X(p−n)
-- ============================================================

/-- Комплемент цифр в ℤ: d_i((p−n)/p) = (b−1) − d_i(n/p)
(каст `OrbitSymmetry.osy_compl_digit`; 0 < n < p, gcd(b,p) = 1). -/
lemma xi_digit_comp_int (p b n i : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (hn0 : 0 < n) (hnp : n < p) :
    ((OrbitSymmetry.osy_d p b (p - n) i : ℕ) : ℤ)
      = ((b - 1 : ℕ) : ℤ) - ((OrbitSymmetry.osy_d p b n i : ℕ) : ℤ) := by
  have hp : 0 < p := lt_trans (by decide : 0 < 1) (Nat.Prime.one_lt (Fact.out : p.Prime))
  have hd : OrbitSymmetry.osy_d p b (p - n) i = b - 1 - OrbitSymmetry.osy_d p b n i :=
    OrbitSymmetry.osy_compl_digit p b n i hcop hb hn0 hnp
  have hle : OrbitSymmetry.osy_d p b n i ≤ b - 1 :=
    OrbitSymmetry.osy_digit_le p b n i hb hp
  rw [hd, Nat.cast_sub hle]

/-- **ОТРАЖЕНИЕ X (T чётно)**: X(p−n) = −X(n).
Разбор: d_i(p−n) = (b−1) − d_i(n) [комплемент цифр] ⟹
X(p−n) = (b−1)·Σ(−1)^i − X(n) = 0 − X(n) [xi_altSum_even]. -/
theorem xi_reflect_even (T p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (hn0 : 0 < n) (hnp : n < p) (hT : Even T) :
    xi_X T p b (p - n) = - xi_X T p b n := by
  have hmain :
      (∑ i ∈ Finset.range T,
          OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b (p - n) i : ℤ))
        = - (∑ i ∈ Finset.range T,
          OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b n i : ℤ)) := by
    have hsum :
        (∑ i ∈ Finset.range T,
            OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b (p - n) i : ℤ))
          = ∑ i ∈ Finset.range T,
              (OrbitSymmetry.osy_sgn i * ((b - 1 : ℕ) : ℤ)
                - OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b n i : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [xi_digit_comp_int p b n i hcop hb hn0 hnp]
      ring
    rw [hsum, Finset.sum_sub_distrib]
    have hfactor :
        (∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i * ((b - 1 : ℕ) : ℤ))
          = (∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i) * ((b - 1 : ℕ) : ℤ) :=
      (Finset.sum_mul (Finset.range T) (fun i : ℕ => OrbitSymmetry.osy_sgn i) _).symm
    rw [hfactor]
    have h0 : (∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i) = 0 := by
      simpa [xi_altSum] using xi_altSum_even T hT
    rw [h0]
    ring
  simpa [xi_X] using hmain

/-- **ОТРАЖЕНИЕ X (T нечётно)**: X(p−n) = (b−1) − X(n) (для b = 10 — «9 − X»).
Разбор: X(p−n) = (b−1)·Σ(−1)^i − X(n) = (b−1)·1 − X(n) [xi_altSum_odd]. -/
theorem xi_reflect_odd (T p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (hn0 : 0 < n) (hnp : n < p) (hT : Odd T) :
    xi_X T p b (p - n) = ((b - 1 : ℕ) : ℤ) - xi_X T p b n := by
  have hmain :
      (∑ i ∈ Finset.range T,
          OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b (p - n) i : ℤ))
        = ((b - 1 : ℕ) : ℤ)
          - (∑ i ∈ Finset.range T,
              OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b n i : ℤ)) := by
    have hsum :
        (∑ i ∈ Finset.range T,
            OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b (p - n) i : ℤ))
          = ∑ i ∈ Finset.range T,
              (OrbitSymmetry.osy_sgn i * ((b - 1 : ℕ) : ℤ)
                - OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b n i : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [xi_digit_comp_int p b n i hcop hb hn0 hnp]
      ring
    rw [hsum, Finset.sum_sub_distrib]
    have hfactor :
        (∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i * ((b - 1 : ℕ) : ℤ))
          = (∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i) * ((b - 1 : ℕ) : ℤ) :=
      (Finset.sum_mul (Finset.range T) (fun i : ℕ => OrbitSymmetry.osy_sgn i) _).symm
    rw [hfactor]
    have h1 : (∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i) = 1 := by
      simpa [xi_altSum] using xi_altSum_odd T hT
    rw [h1]
    ring
  simpa [xi_X] using hmain

-- ============================================================
-- §4. СДВИГ ЧИСЛИТЕЛЯ: X(n·b^s mod p)
-- ============================================================

/-- Модулярная арифметика сдвига: ((n·b^s) mod p)·b^i ≡ n·b^{i+s} (mod p). -/
lemma xi_mod_mul_pow (p b n s i : ℕ) :
    (((n * b ^ s) % p) * b ^ i) % p = (n * b ^ (i + s)) % p := by
  calc
    (((n * b ^ s) % p) * b ^ i) % p
        = (((n * b ^ s) % p) * (b ^ i % p)) % p := by
          rw [Nat.mul_mod, Nat.mod_mod]
    _ = ((n * b ^ s) * b ^ i) % p := by rw [← Nat.mul_mod]
    _ = (n * (b ^ s * b ^ i)) % p := by rw [mul_assoc]
    _ = (n * b ^ (s + i)) % p := by rw [← pow_add]
    _ = (n * b ^ (i + s)) % p := by rw [Nat.add_comm s i]

/-- Редукция показателя по периоду: b^e = b^{e mod T} (из ord_p(b) = T). -/
lemma xi_pow_eq_pow_mod (T p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = T) (e : ℕ) :
    (b : ZMod p) ^ e = (b : ZMod p) ^ (e % T) := by
  have hpow1 : (b : ZMod p) ^ T = 1 := by
    simpa [hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  calc
    (b : ZMod p) ^ e = (b : ZMod p) ^ (T * (e / T) + e % T) :=
      congrArg (fun x : ℕ => (b : ZMod p) ^ x) (Nat.div_add_mod e T).symm
    _ = (b : ZMod p) ^ (T * (e / T)) * (b : ZMod p) ^ (e % T) := by rw [pow_add]
    _ = ((b : ZMod p) ^ T) ^ (e / T) * (b : ZMod p) ^ (e % T) := by rw [pow_mul]
    _ = 1 * (b : ZMod p) ^ (e % T) := by rw [hpow1]; simp
    _ = (b : ZMod p) ^ (e % T) := by rw [one_mul]

/-- Редукция показателя для числителя: (n·b^e) mod p = (n·b^{e mod T}) mod p. -/
lemma xi_mul_pow_modT (T p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = T) (e : ℕ) :
    (n * b ^ e) % p = (n * b ^ (e % T)) % p := by
  have h := xi_pow_eq_pow_mod T p b hord e
  have hz : ((n * b ^ e : ℕ) : ZMod p) = ((n * b ^ (e % T) : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h]
  exact (ZMod.natCast_eq_natCast_iff (n * b ^ e) (n * b ^ (e % T)) p).mp hz

/-- **СДВИГ ЦИФР**: цифра d_i периода дроби (n·b^s mod p)/p равна цифре
d_{(i+s) mod T} периода n/p (i-й остаток сдвинутой дроби — (i+s)-й остаток
исходной, с редукцией индекса по периоду T = ord_p(b)). -/
theorem xi_digit_shift (T p b n s i : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = T) :
    OrbitSymmetry.osy_d p b ((n * b ^ s) % p) i
      = OrbitSymmetry.osy_d p b n ((i + s) % T) := by
  have h1 : (((n * b ^ s) % p) * b ^ i) % p = (n * b ^ (i + s)) % p :=
    xi_mod_mul_pow p b n s i
  have h2 : (n * b ^ (i + s)) % p = (n * b ^ ((i + s) % T)) % p :=
    xi_mul_pow_modT T p b n hord (i + s)
  unfold OrbitSymmetry.osy_d OrbitSymmetry.osy_r
  rw [h1, h2]

/-- **СДВИГ X (T чётно)**: X((n·10^s mod p)/P) = (−1)^s·X(n) (для базы b = 10;
общая формулировка — для любой базы b). Сдвиг цифр + переиндексация
XAltNumerator.xn_sum_cyclic ((−1)^T = 1). -/
theorem xi_shift_even (T p b n s : ℕ) [Fact p.Prime] (hTpos : 0 < T) (hT : Even T)
    (hord : orderOf (b : ZMod p) = T) :
    xi_X T p b (xi_shift p b n s) = OrbitSymmetry.osy_sgn s * xi_X T p b n := by
  have hpowT : (-1 : ℤ) ^ T = 1 := hT.neg_one_pow
  have hcyc := XAltNumerator.xn_sum_cyclic T s
    (fun j : ℕ => (OrbitSymmetry.osy_d p b n j : ℤ)) hTpos hpowT
  calc
    xi_X T p b (xi_shift p b n s)
        = ∑ i ∈ Finset.range T,
            OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b n ((i + s) % T) : ℤ) := by
          unfold xi_X xi_shift
          apply Finset.sum_congr rfl
          intro i _
          rw [xi_digit_shift T p b n s i hord]
    _ = ∑ i ∈ Finset.range T,
            XAltNumerator.xn_sgn i * (OrbitSymmetry.osy_d p b n ((i + s) % T) : ℤ) := by
          apply Finset.sum_congr rfl
          intro i _
          rfl
    _ = XAltNumerator.xn_sgn s *
          (∑ j ∈ Finset.range T,
            XAltNumerator.xn_sgn j * (OrbitSymmetry.osy_d p b n j : ℤ)) := hcyc
    _ = OrbitSymmetry.osy_sgn s * xi_X T p b n := by
          have h2 :
              (∑ j ∈ Finset.range T,
                  XAltNumerator.xn_sgn j * (OrbitSymmetry.osy_d p b n j : ℤ))
                = xi_X T p b n := by
            simp only [xi_X]
            apply Finset.sum_congr rfl
            intro j _
            rfl
          rw [show XAltNumerator.xn_sgn s = OrbitSymmetry.osy_sgn s from rfl, h2]

/-- **Полуход Миди**: X((n·b^{T/2} mod p)/P) = (−1)^{T/2}·X(n) при чётном T
(частный случай xi_shift_even при s = T/2; ср. OrbitSymmetry.os_nine_sym —
на уровне цифр 9-комплемент есть сдвиг на T/2). -/
theorem xi_shift_half (T p b n : ℕ) [Fact p.Prime] (hTpos : 0 < T) (hT : Even T)
    (hord : orderOf (b : ZMod p) = T) :
    xi_X T p b (xi_shift p b n (T / 2))
      = OrbitSymmetry.osy_sgn (T / 2) * xi_X T p b n :=
  xi_shift_even T p b n (T / 2) hTpos hT hord

/-- **РАЗБОР СДВИГА НА ОДИН ЗНАК (T нечётно)**: Σ_{i<T}(−1)^i·F((i+1) mod T) =
2·F(0) − Σ_{i<T}(−1)^i·F(i). Последний член даёт +F(0) (знак (−1)^{T−1} = +1),
остальные — −(Σ − F(0)); итог 2F(0) − Σ. -/
theorem xi_sum_shift_one_split (T : ℕ) (hT : Odd T) (F : ℕ → ℤ) :
    (∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i * F ((i + 1) % T))
      = 2 * F 0 - ∑ i ∈ Finset.range T, OrbitSymmetry.osy_sgn i * F i := by
  obtain ⟨m, hm⟩ := hT
  rw [hm, Finset.sum_range_succ]
  have hlast : OrbitSymmetry.osy_sgn (2 * m) * F ((2 * m + 1) % (2 * m + 1)) = F 0 := by
    rw [Nat.mod_self, OrbitSymmetry.osy_sgn_two_mul m, one_mul]
  rw [hlast]
  have hmod : ∀ i ∈ Finset.range (2 * m), (i + 1) % (2 * m + 1) = i + 1 := by
    intro i hi
    exact Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hi; omega)
  rw [show (∑ i ∈ Finset.range (2 * m),
        OrbitSymmetry.osy_sgn i * F ((i + 1) % (2 * m + 1)))
      = ∑ i ∈ Finset.range (2 * m), OrbitSymmetry.osy_sgn i * F (i + 1) from
        Finset.sum_congr rfl (fun i hi => by rw [hmod i hi])]
  have hstep :
      (∑ i ∈ Finset.range (2 * m), OrbitSymmetry.osy_sgn i * F (i + 1))
        = - (∑ j ∈ Finset.range (2 * m),
            OrbitSymmetry.osy_sgn (j + 1) * F (j + 1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [xi_sgn_succ i]
    ring
  rw [hstep]
  have hsplit :
      (∑ j ∈ Finset.range (2 * m + 1), OrbitSymmetry.osy_sgn j * F j)
        = (∑ j ∈ Finset.range (2 * m), OrbitSymmetry.osy_sgn (j + 1) * F (j + 1))
          + OrbitSymmetry.osy_sgn 0 * F 0 :=
    Finset.sum_range_succ' (fun j : ℕ => OrbitSymmetry.osy_sgn j * F j) (2 * m)
  rw [hsplit]
  have h0 : OrbitSymmetry.osy_sgn 0 = 1 := by
    unfold OrbitSymmetry.osy_sgn
    norm_num
  rw [h0, one_mul]
  ring

/-- **СДВИГ X НА ОДИН ЗНАК ПРИ НЕЧЁТНОМ T**: X((n·10 mod p)/P) = 2·d₀(n) − X(n)
(для базы b = 10: X(10n) = 2d₀ − X; 1408/1408). Сдвиг цифр (s = 1) +
разбор xi_sum_shift_one_split. -/
theorem xi_shift_one_odd (T p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = T) (hT : Odd T) :
    xi_X T p b (xi_shift p b n 1)
      = 2 * ((OrbitSymmetry.osy_d p b n 0 : ℕ) : ℤ) - xi_X T p b n := by
  have hmain :
      (∑ i ∈ Finset.range T,
          OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b ((n * b ^ 1) % p) i : ℤ))
        = 2 * ((OrbitSymmetry.osy_d p b n 0 : ℕ) : ℤ)
          - (∑ j ∈ Finset.range T,
              OrbitSymmetry.osy_sgn j * (OrbitSymmetry.osy_d p b n j : ℤ)) := by
    have hstep :
        (∑ i ∈ Finset.range T,
            OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b ((n * b ^ 1) % p) i : ℤ))
          = ∑ i ∈ Finset.range T,
              OrbitSymmetry.osy_sgn i * (OrbitSymmetry.osy_d p b n ((i + 1) % T) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [xi_digit_shift T p b n 1 i hord]
    rw [hstep]
    exact xi_sum_shift_one_split T hT (fun j : ℕ => (OrbitSymmetry.osy_d p b n j : ℤ))
  simpa [xi_X, xi_shift] using hmain

-- ============================================================
-- §5. МОСТЫ К DFT-3 (определения пакета = определения DFT-3)
-- ============================================================

/-- Совпадение знака: osy_sgn = xn_sgn (обе стороны = (−1)^i). -/
lemma xi_osy_sgn_eq_xn_sgn (i : ℕ) :
    OrbitSymmetry.osy_sgn i = XAltNumerator.xn_sgn i := rfl

/-- Совпадение цифры: osy_d = xn_d (обе стороны = (b·((n·b^i) mod p))/p). -/
lemma xi_osy_d_eq_xn_d (p b n i : ℕ) :
    OrbitSymmetry.osy_d p b n i = XAltNumerator.xn_d p b n i := rfl

/-- Совпадение цифры: osy_d = xah_n_d (DFT-3). -/
lemma xi_osy_d_eq_xkn_d (p b n i : ℕ) :
    OrbitSymmetry.osy_d p b n i = XAltHalfN.xah_n_d p b n i := rfl

/-- МОСТ: X_T пакета при T = p−1 равна osy_X (полный период, M1-пакет). -/
lemma xi_X_pred_eq_osy_X (p b n : ℕ) :
    xi_X (p - 1) p b n = OrbitSymmetry.osy_X p b n := rfl

/-- МОСТ: X_T пакета при T = p−1 равна XAltNumerator.xn_X (DFT-3, k = 1). -/
lemma xi_X_pred_eq_xn_X (p b n : ℕ) :
    xi_X (p - 1) p b n = XAltNumerator.xn_X p b n := by
  unfold xi_X XAltNumerator.xn_X
  apply Finset.sum_congr rfl
  intro i _
  rw [xi_osy_sgn_eq_xn_sgn i, xi_osy_d_eq_xn_d p b n i]

/-- МОСТ: X_T пакета при T = (p−1)/k равна XAltKnN.xkn_n_X (DFT-3, общий
k-й рептенд: X(n/P) = Σ_{i<(p−1)/k}(−1)^i·d_i). -/
lemma xi_X_eq_xkn_n_X (k p b n : ℕ) :
    xi_X (XAltKn.xkn_T p k) p b n = XAltKnN.xkn_n_X k p b n := by
  unfold xi_X XAltKnN.xkn_n_X
  apply Finset.sum_congr rfl
  intro i _
  rw [show OrbitSymmetry.osy_sgn i = ConvS3Real.s3_sgn i from rfl,
      xi_osy_d_eq_xkn_d p b n i]

-- ============================================================
-- §6. СВЕРКА С МАСТЕР-ТЕОРЕМОЙ (k = 1, p ≡ 3 mod 4)
-- ============================================================

/-- **ОТРАЖЕНИЕ ИЗ МАСТЕР-ТЕОРЕМЫ** (независимый вывод): для полного периода
T = p−1 (b — первообразный корень mod p, p ≡ 3 mod 4) мастер-теорема
`XAltMaster.xam_master` даёт X(p−n) = −(p−n/p)·(b+1)·h₋ = −(−(n/p))·(b+1)·h₋ =
= −X(n) (антисимметрия символа Лежандра `os_ls_antisym`). Согласовано с
xi_reflect_even (комплемент цифр) — то же равенство без гипотез о p mod 4. -/
theorem xam_reflect (p b n : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1)
    (hn1 : 1 ≤ n) (hnp : n < p) :
    XAltNumerator.xn_X p b (p - n) = - XAltNumerator.xn_X p b n := by
  have hleg : legendreSym p (((p - n : ℕ) : ℤ)) = - legendreSym p (n : ℤ) :=
    OrbitSymmetry.os_ls_antisym p n hp4 (le_of_lt hnp)
  have h1 := XAltMaster.xam_master p b (p - n) hp7 hp4 hcop hord
    (by omega : 1 ≤ p - n) (by omega : p - n < p)
  have h2 := XAltMaster.xam_master p b n hp7 hp4 hcop hord hn1 hnp
  calc
    XAltNumerator.xn_X p b (p - n)
        = -(legendreSym p (((p - n : ℕ) : ℤ))) * ((b : ℤ) + 1)
            * XAltHminus.hminus p := h1
    _ = -(-legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := by rw [hleg]
    _ = - XAltNumerator.xn_X p b n := by
          rw [h2]
          ring

/-- **X(n/P) = χ(n)·X(1/P)** (переиспользование `XAltNumerator.xn_main`):
для полного периода k = 1 знакопеременная сумма цифр периода n/p равна символу
Лежандра (n/p), умноженному на X(1/p) — базовая DFT-3-форма «X = χ·X(1)». -/
theorem xn_main_restated (p b n : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hord : orderOf (b : ZMod p) = p - 1) (hn1 : 1 ≤ n) (hnp : n < p) :
    XAltNumerator.xn_X p b n = legendreSym p (n : ℤ) * XAltNumerator.xn_X p b 1 :=
  XAltNumerator.xn_main p b n hp4 hord hn1 hnp

/-- Отражение в полном периоде через пакет (k = 1, без мастер-теоремы):
X(p−n) = −X(n) — частный случай xi_reflect_even при T = p−1 (T чётно). -/
theorem xi_reflect_k1 (p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (hn0 : 0 < n) (hnp : n < p) (hpodd : p % 2 = 1) :
    xi_X (p - 1) p b (p - n) = - xi_X (p - 1) p b n := by
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hpodd
  exact xi_reflect_even (p - 1) p b n hcop hb hn0 hnp ⟨k, by omega⟩

/-- Сдвиг X в полном периоде (k = 1): X((n·b^s mod p)/P) = (−1)^s·X(n)
(T = p−1 чётно при нечётном p). -/
theorem xi_shift_even_k1 (p b n s : ℕ) [Fact p.Prime] (hpodd : p % 2 = 1)
    (hord : orderOf (b : ZMod p) = p - 1) :
    xi_X (p - 1) p b (xi_shift p b n s)
      = OrbitSymmetry.osy_sgn s * xi_X (p - 1) p b n := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hpodd
  have hpos : 0 < p - 1 := by omega
  exact xi_shift_even (p - 1) p b n s hpos ⟨k, by omega⟩ hord

-- ============================================================
-- §7. СПЕЦИАЛИЗАЦИИ К ОБЩЕМУ k-му РЕПТЕНДУ (DFT-3: T = (p−1)/k)
-- ============================================================

/-- Отражение X для k-го рептенда (T = (p−1)/k чётно): X(p−n) = −X(n). -/
theorem xkn_reflect_even (k p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (hn1 : 1 ≤ n) (hnp : n < p) (hT : Even (XAltKn.xkn_T p k)) :
    XAltKnN.xkn_n_X k p b (p - n) = - XAltKnN.xkn_n_X k p b n := by
  have hn0 : 0 < n := by omega
  have h := xi_reflect_even (XAltKn.xkn_T p k) p b n hcop hb hn0 hnp hT
  simpa [xi_X_eq_xkn_n_X] using h

/-- Отражение X для k-го рептенда (T = (p−1)/k нечётно):
X(p−n) = (b−1) − X(n) (для b = 10 — «9 − X»). -/
theorem xkn_reflect_odd (k p b n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb : 0 < b) (hn1 : 1 ≤ n) (hnp : n < p) (hT : Odd (XAltKn.xkn_T p k)) :
    XAltKnN.xkn_n_X k p b (p - n)
      = ((b - 1 : ℕ) : ℤ) - XAltKnN.xkn_n_X k p b n := by
  have hn0 : 0 < n := by omega
  have h := xi_reflect_odd (XAltKn.xkn_T p k) p b n hcop hb hn0 hnp hT
  simpa [xi_X_eq_xkn_n_X] using h

/-- Сдвиг X для k-го рептенда (T = (p−1)/k чётно):
X((n·b^s mod p)/P) = (−1)^s·X(n) (для b = 10 — «X(n·10^s) = (−1)^s·X(n)»). -/
theorem xkn_shift_even (k p b n s : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (hT : Even (XAltKn.xkn_T p k)) :
    XAltKnN.xkn_n_X k p b ((n * b ^ s) % p)
      = OrbitSymmetry.osy_sgn s * XAltKnN.xkn_n_X k p b n := by
  have hpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  have h := xi_shift_even (XAltKn.xkn_T p k) p b n s hpos hT hord
  simpa [xi_X_eq_xkn_n_X, xi_shift] using h

/-- Сдвиг X на один знак для k-го рептенда (T = (p−1)/k нечётно):
X((n·b mod p)/P) = 2·d₀(n) − X(n) (для b = 10 — «X(10n) = 2d₀ − X»). -/
theorem xkn_shift_one_odd (k p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = XAltKn.xkn_T p k)
    (hT : Odd (XAltKn.xkn_T p k)) :
    XAltKnN.xkn_n_X k p b ((n * b) % p)
      = 2 * ((XAltHalfN.xah_n_d p b n 0 : ℕ) : ℤ) - XAltKnN.xkn_n_X k p b n := by
  have h := xi_shift_one_odd (XAltKn.xkn_T p k) p b n hord hT
  simpa [xi_X_eq_xkn_n_X, xi_shift, xi_osy_d_eq_xkn_d] using h

-- ============================================================
-- §8. ЧИСЛОВЫЕ ВИТРИНЫ (decide; без native_decide)
-- ============================================================

/-- Витрина: X(1/13) (b = 10, T = 6) = 0−7+6−9+2−3 = −11. -/
example : xi_X 6 13 10 1 = -11 := by decide

/-- Витрина: X(12/13) = 11 = −X(1/13) (отражение, T = 6 чётно). -/
example : xi_X 6 13 10 (13 - 1) = - xi_X 6 13 10 1 :=
  xi_reflect_even 6 13 10 1 (by decide) (by norm_num) (by norm_num) (by norm_num)
    ⟨3, by norm_num⟩

/-- Витрина (нечётное T = 5, p = 11, b = 3): X(8/11) = 4 = 2·d₀(10/11) − X(10/11)
(d₀ = 2, X(10/11) = 0) — согласовано со сдвигом на один знак 58 ≡ 10·3 (mod 11). -/
example : xi_X 5 11 3 8
    = 2 * ((OrbitSymmetry.osy_d 11 3 10 0 : ℕ) : ℤ) - xi_X 5 11 3 10 := by decide

/-- Витрина (нечётное T = 5): X(1/11) = 2 = (b−1) − X(10/11) (отражение
X(p−n) = (b−1) − X(n): (3−1) − 0 = 2). -/
example : xi_X 5 11 3 (11 - 10)
    = ((3 - 1 : ℕ) : ℤ) - xi_X 5 11 3 10 :=
  xi_reflect_odd 5 11 3 10 (by decide) (by norm_num) (by norm_num) (by norm_num)
    ⟨2, by norm_num⟩

/-- Витрина: X(1/7) (b = 10, полный период T = p−1 = 6) = 1−4+2−8+5−7 = −11. -/
example : xi_X 6 7 10 1 = -11 := by decide

/-- Витрина (мост §5, k = 1): X(1/7) пакета = XAltNumerator.xn_X 7 10 1. -/
example : xi_X 6 7 10 1 = XAltNumerator.xn_X 7 10 1 := by
  have hx : 7 - 1 = 6 := by norm_num
  simpa [hx] using xi_X_pred_eq_xn_X 7 10 1

/-- Витрина (мост §5, k = 2): X(1/13) пакета = XAltKnN.xkn_n_X 2 13 10 1
(T = (13−1)/2 = 6 — полупериод 1/13). -/
example : xi_X 6 13 10 1 = XAltKnN.xkn_n_X 2 13 10 1 := by
  have hx : XAltKn.xkn_T 13 2 = 6 := by norm_num [XAltKn.xkn_T]
  simpa [hx] using xi_X_eq_xkn_n_X 2 13 10 1

-- ============================================================
-- §9. TODO-ЦЕЛИ (без sorry: формулировки-ориентиры для следующих волн)
-- ============================================================
/-!
Пакет закрывает три X-инварианта §32 отчёта k_orbits_research.md §4.1.
Осталось (чёткие цели, БЕЗ sorry — сейчас не доказаны):

1. **Телескоп X для нечётного T**: `(p:ℤ)·X(n/P) = ((b+1):ℤ)·S_H(n) − 2n`
   (5650/5650; §4.1 отчёта). В `XAltKnN.xkn_n_convolve_int` доказан только
   чётный случай (гипотеза Even T нужна для знаковой обёртки i ↦ (i+1)%T);
   для нечётного T при разборе остаётся концевой член r'_T = n%p:
       Σ_{i<T}(−1)^i·r'_{i+1} = −S_H(n) + (−1)^{T−1}·(n%p) = −S_H(n) + n,
   откуда p·X = (b+1)·S_H(n) − 2n. Формализация — порт xkn_n_shift_neg с
   xi_sum_shift_one_split (заменой циклической переиндексации на разбор
   последнего члена). Штатная цель следующей волны DFT-3.

2. **Твист-характер (§4.5)**: для чётного T и характера ψ порядка 2k с ψ(b) = −1
       Σ_{j<k} ψ(g^j)·X(g^j/P) = ((b+1):ℂ)·B₁,ψ̃,   ψ̃(10) = −1, ψ̃(g) = ψ(g)
   (51/51 при чётном T; при нечётном T X не инвариантна по сдвигу и формула
   не определена). Требуется характер ψ̃ порядка 2k·ord — конструкции твиста
   в DFT-3 пока нет (есть только ψ порядка 2k в XAltKn). Мост к A4/A10.

3. **Комплемент на уровне орбит (71 проверка)**: при нечётном T 9-комплемент
   переводит НАБОР цифр орбиты O_j в набор O_{j+k/2} (наши теоремы дают лишь
   скалярные следствия — отражение числителя и сдвиг). Формализация — над
   `OrbitSymmetry.os_nine_sym` + теория орбит (A7-волна 2).

4. **X = χ·X(1) для общего k** (аналог xn_main): при чётном T величина X
   инвариантна по сдвигу (xi_shift_even), поэтому X(n/P) зависит только от
   орбиты n; явная связь с характером порядка k (χ-кодировка орбит, Теорема E)
   — цель после п.2. Для k = 1 уже готово (`xn_main_restated`).

5. **Приложение к A4/A10**: перенос п.1–п.2 в пакеты LFSR/Гирстмайра
   (B₁,ψ̃ как дискретная L-сумма) — после закрытия п.1 и п.2.
-/

end XInvariants
