import Mathlib
import zsigmondy_bang11

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 12: ядро Ш5 (сборка Биркгофа–Вандивера)

Двенадцатая компонента серии (`zsigmondy_bang_pilot.lean` … `zsigmondy_bang11.lean`).
Компоненты 7–8 закрыли полиномиальный слой **Ш1** (`cyclotomic₂`, БВ-разложение,
телескопы), 9 — мост **Ш2** (`q ∣ Φ_n ⟺ orderOf = n`), 10 — показатели **Ш3**
(`v_q(Φ_n)` для нечётных `q`), 11 — оценки **Ш4** (`(a−b)^{φ(n)} < Φ_n < (a+b)^{φ(n)}`).

Эта компонента открывает **Ш5 — сборку противоречия Биркгофа–Вандивера**
(порт §final draft-PR #28895 на наш API серии, специализация `b = 1`):

* §0 — сервис: `p ∣ Φ_n(x,y) ⟹ x^n ≡ y^n`; `p ∤ a` при `p ∣ Φ_n(a,1)`; сведение
  значения по модулю `2` (`Φ_m(a²,b²) ≡ Φ_m(a,b)`);
* §1 — хвост Ш3 `q = 2`: критерий `2 ∣ Φ_n(a,b) ⟹ n = 2^v` (индукция по `n`;
  база — нечётные `n` через произведение по делителям и геомическую сумму) и
  `padicValInt_two_cyclotomic₂_two_pow` (`v₂(Φ_{2^m}(x,y)) = 1`, `m ≥ 2`);
* §2 — ⭐ `exists_prime_eval_eq_of_no_primitive`: если у `a^n − 1` нет примитивного
  простого делителя, то `Φ_n(a,1)` — простое число и его наибольший простой
  делитель `n` (ядро И. Шура/Биркгофа–Вандивера; случай `p = 2` — через §1);
* §3 — ⭐ `eq_two_of_no_primitive`: если `Φ_n(a,1) = p` простое и `a − 1 ≥ 2`,
  то `2^{p−1} ≤ (a−1)^{p−1} ≤ (a−1)^{φ(n)} < p` и `p ≤ 2^{p−1}` — противоречие;
  значит `a = 2`.

Честный статус: §4–§5 (случай `(a,n) = (2,6)`, «aux»-оценки и сборка
`BangStatement`) — следующая волна. Отчёт: `ath/research/zsigmondy_pr12_report.md`.
-/

namespace ZsigmondyBang12

open Polynomial MvPolynomial ZsigmondyBang7 ZsigmondyBang8 ZsigmondyBang9 ZsigmondyBang10 ZsigmondyBang11

-- ============================================================
-- §0. СЕРВИСНЫЕ ЛЕММЫ (каст, делимость, сведение по модулю 2)
-- ============================================================

/-- `x² = x` в `ZMod 2` (два элемента, перебор ядром). -/
theorem sq_zmod_two (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x <;> rfl

/-- Нечётное целое равно `1` по модулю `2`. -/
theorem cast_int_eq_one_zmod_two {x : ℤ} (hx : Odd x) : (x : ZMod 2) = 1 := by
  obtain ⟨k, hk⟩ := hx
  rw [hk]
  have h2 : (2 : ZMod 2) = 0 := by
    have h : ((2 : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
    exact h
  push_cast
  rw [h2, zero_mul, zero_add]

/-- Нечётное натуральное равно `1` по модулю `2`. -/
theorem cast_nat_eq_one_zmod_two {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  have hx : Odd (n : ℤ) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by omega⟩
  simpa using cast_int_eq_one_zmod_two hx

/-- Если `p ∣ Φ_n(x,y)` (и `n > 0`), то `x^n ≡ y^n` по модулю `p`
(так как `Φ_n(x,y) ∣ x^n − y^n`, Ш1). -/
theorem pow_eq_pow_of_dvd_eval_cyclotomic₂ {p n : ℕ} {x y : ℤ} (hn : 0 < n)
    (h : (p : ℤ) ∣ MvPolynomial.eval ![x, y] (cyclotomic₂ n ℤ)) :
    (x : ZMod p) ^ n = (y : ZMod p) ^ n := by
  have hdvd : (p : ℤ) ∣ x ^ n - y ^ n := h.trans (eval_cyclotomic₂_dvd n hn ℤ x y)
  have h0 : (((x ^ n - y ^ n : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ n - y ^ n) p).mpr hdvd
  push_cast at h0
  exact sub_eq_zero.mp h0

/-- Форма `b = 1`: `p ∣ Φ_n(a,1) ⟹ a^n = 1` в `ZMod p`. -/
theorem pow_eq_one_of_dvd_eval_cyclotomic₂_one {p n a : ℕ} (hn : 0 < n)
    (h : (p : ℤ) ∣ MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ)) :
    (a : ZMod p) ^ n = 1 := by
  have h' := pow_eq_pow_of_dvd_eval_cyclotomic₂ (p := p) (n := n) (x := (a : ℤ)) (y := 1) hn h
  simpa using h'

/-- Если `p ∣ Φ_n(a,1)`, то `p ∤ a` (иначе `p ∣ 1`, так как `Φ_n(a,1) ∣ a^n − 1`). -/
theorem not_dvd_of_dvd_eval_cyclotomic₂_one {p n a : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h : (p : ℤ) ∣ MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ)) :
    ¬ (p : ℤ) ∣ (a : ℤ) := by
  intro hpa
  have hdvd : (p : ℤ) ∣ (a : ℤ) ^ n - 1 :=
    h.trans (by simpa using eval_cyclotomic₂_dvd n hn ℤ (a : ℤ) 1)
  have hpa' : (p : ℤ) ∣ (a : ℤ) ^ n := dvd_pow hpa (by omega : n ≠ 0)
  have h1 : (p : ℤ) ∣ 1 := by
    have hsub := dvd_sub hpa' hdvd
    simpa using hsub
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

/-- Сведение значения по модулю `2`: `Φ_m(a²,b²) ≡ Φ_m(a,b) (mod 2)`
(образы `a²` и `a` в `ZMod 2` совпадают). -/
theorem cast_eval_sq_eq_zmod_two (m : ℕ) (a b : ℤ) :
    ((MvPolynomial.eval ![a ^ 2, b ^ 2] (cyclotomic₂ m ℤ) : ℤ) : ZMod 2)
      = ((MvPolynomial.eval ![a, b] (cyclotomic₂ m ℤ) : ℤ) : ZMod 2) := by
  have hv2 : (![((a ^ 2 : ℤ) : ZMod 2), ((b ^ 2 : ℤ) : ZMod 2)] : Fin 2 → ZMod 2)
      = ![((a : ℤ) : ZMod 2), ((b : ℤ) : ZMod 2)] := by
    funext i
    fin_cases i
    · show ((a ^ 2 : ℤ) : ZMod 2) = ((a : ℤ) : ZMod 2)
      push_cast
      exact sq_zmod_two _
    · show ((b ^ 2 : ℤ) : ZMod 2) = ((b : ℤ) : ZMod 2)
      push_cast
      exact sq_zmod_two _
  rw [intCast_cyclotomic₂_eval, intCast_cyclotomic₂_eval, hv2]

/-- `2 ∣ Φ_m(a²,b²) ↔ 2 ∣ Φ_m(a,b)` (следствие `cast_eval_sq_eq_zmod_two`). -/
theorem two_dvd_eval_sq_iff (m : ℕ) (a b : ℤ) :
    (2 : ℤ) ∣ MvPolynomial.eval ![a ^ 2, b ^ 2] (cyclotomic₂ m ℤ)
      ↔ (2 : ℤ) ∣ MvPolynomial.eval ![a, b] (cyclotomic₂ m ℤ) := by
  constructor
  · intro h
    have h0 : ((MvPolynomial.eval ![a ^ 2, b ^ 2] (cyclotomic₂ m ℤ) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
    rw [cast_eval_sq_eq_zmod_two] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
  · intro h
    have h0 : ((MvPolynomial.eval ![a, b] (cyclotomic₂ m ℤ) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
    rw [← cast_eval_sq_eq_zmod_two] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0

-- ============================================================
-- §1. ХВОСТ Ш3 (q = 2): КРИТЕРИЙ 2^v И v₂(Φ_{2^m})
-- ============================================================

/-- Значение при `n = 2^{j+1}`: `Φ_{2^{j+1}}(x,y) = x^{2^j} + y^{2^j}`. -/
theorem eval_two_pow_succ_eq (x y : ℤ) (j : ℕ) :
    MvPolynomial.eval ![x, y] (cyclotomic₂ (2 ^ (j + 1)) ℤ) = x ^ 2 ^ j + y ^ 2 ^ j := by
  rw [cyclotomic₂_two_pow_add_one]
  simp

/-- ⭐ **Хвост Ш3 (`q = 2`), критерий**: если `2 ∣ Φ_n(a,b)` при нечётных `a, b`
и `|a| ≠ |b|`, то `n` — степень двойки, `n = 2^v`.

Индукция по `n`. Чётный случай: при `2 ∣ m` имеем `Φ_{2m} = expand₂ Φ_m`, при
`2 ∤ m` — `Φ_{2m}·Φ_m = expand₂ Φ_m`; в обоих случаях значение сводится к
`Φ_m(a²,b²) ≡ Φ_m(a,b) (mod 2)` и работает индукция. Нечётный случай `n > 1`:
`∏_{d∣n, d>1} Φ_d(a,b) = x^n − y^n)/(x−y)` — нечётная геометрическая сумма
(`n` нечётных слагаемых), значит все множители нечётны. -/
theorem eq_pow_two_of_two_dvd_eval_cyclotomic₂ {a b : ℤ} {n : ℕ} (ha : Odd a) (hb : Odd b)
    (hab : |a| ≠ |b|) (h : (2 : ℤ) ∣ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ)) :
    ∃ v : ℕ, n = 2 ^ v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [cyclotomic₂_zero] at h
      simp at h
    rcases Nat.even_or_odd n with hev | hodd
    · obtain ⟨m, hm⟩ := hev
      have hn2 : n = m * 2 := by omega
      have hm_lt : m < n := by omega
      rcases Nat.even_or_odd m with hmev | hmodd
      · obtain ⟨k, hk⟩ := hmev
        have hm2 : 2 ∣ m := ⟨k, by omega⟩
        have hv2 : (![a, b] : Fin 2 → ℤ) ^ 2 = ![a ^ 2, b ^ 2] := by
          funext i
          fin_cases i <;> simp
        have hdecomp : MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ)
            = MvPolynomial.eval ![a ^ 2, b ^ 2] (cyclotomic₂ m ℤ) := by
          rw [hn2, cyclotomic₂_mul_prime_of_dvd (R := ℤ) (n := m) (p := 2) Nat.prime_two hm2,
            MvPolynomial.eval_expand, hv2]
        rw [hdecomp] at h
        obtain ⟨v, hv⟩ := ih m hm_lt ((two_dvd_eval_sq_iff m a b).mp h)
        exact ⟨v + 1, by rw [hn2, hv, pow_succ]⟩
      · have hm2 : ¬ 2 ∣ m := by
          intro hd
          obtain ⟨k, hk⟩ := hd
          obtain ⟨t, ht⟩ := hmodd
          omega
        have hv2 : (![a, b] : Fin 2 → ℤ) ^ 2 = ![a ^ 2, b ^ 2] := by
          funext i
          fin_cases i <;> simp
        have hdecomp : MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ)
              * MvPolynomial.eval ![a, b] (cyclotomic₂ m ℤ)
            = MvPolynomial.eval ![a ^ 2, b ^ 2] (cyclotomic₂ m ℤ) := by
          rw [hn2, ← MvPolynomial.eval_mul,
            cyclotomic₂_mul_prime_mul_cyclotomic₂_of_not_dvd (R := ℤ) (n := m) (p := 2)
              Nat.prime_two hm2, MvPolynomial.eval_expand, hv2]
        have h2m : (2 : ℤ) ∣ MvPolynomial.eval ![a, b] (cyclotomic₂ m ℤ) := by
          have h0 : ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ZMod 2) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
          have hcongr : ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ZMod 2)
                * ((MvPolynomial.eval ![a, b] (cyclotomic₂ m ℤ) : ℤ) : ZMod 2)
              = ((MvPolynomial.eval ![a, b] (cyclotomic₂ m ℤ) : ℤ) : ZMod 2) := by
            have hc := congrArg (fun z : ℤ => ((z : ZMod 2))) hdecomp
            push_cast at hc
            rw [cast_eval_sq_eq_zmod_two m a b] at hc
            exact hc
          rw [h0, zero_mul] at hcongr
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcongr.symm
        obtain ⟨v, hv⟩ := ih m hm_lt h2m
        have hm1 : m = 1 := by
          rcases v with _ | v
          · simpa using hv
          · exfalso
            obtain ⟨t, ht⟩ := hmodd
            rw [hv] at ht
            have h1 : 2 ^ (v + 1) % 2 = 0 := by
              rw [pow_succ']
              omega
            have h2 : 2 ^ (v + 1) % 2 = 1 := by
              rw [ht]
              omega
            omega
        exact ⟨1, by rw [hn2, hm1]; norm_num⟩
    · -- n нечётно
      rcases eq_or_ne n 1 with hn1 | hn1
      · exact ⟨0, by rw [hn1, pow_zero]⟩
      · exfalso
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        set f : ℕ → ℤ := fun d => MvPolynomial.eval ![a, b] (cyclotomic₂ d ℤ) with hf
        have hprod : ∏ d ∈ n.divisors, f d = a ^ n - b ^ n := eval_prod_cyclotomic₂ n hnpos ℤ a b
        have h1mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
        have hnm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
        have hnm_erase : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨hn1, hnm⟩
        have hf1 : f 1 = a - b := by
          simp [f, cyclotomic₂_one]
        have hab_ne : a - b ≠ 0 := by
          intro h0
          exact hab (by rw [sub_eq_zero.mp h0])
        have hsplit : (∏ d ∈ n.divisors.erase 1, f d)
            = ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
          have hmul : f 1 * (∏ d ∈ n.divisors.erase 1, f d) = a ^ n - b ^ n := by
            rw [Finset.mul_prod_erase n.divisors f h1mem]
            exact hprod
          have hgeom : (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) * (a - b)
              = a ^ n - b ^ n := geom_sum₂_mul a b n
          have h2 : (a - b) * (∏ d ∈ n.divisors.erase 1, f d)
              = (a - b) * (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) := by
            rw [← hf1]
            calc f 1 * (∏ d ∈ n.divisors.erase 1, f d)
                = a ^ n - b ^ n := hmul
              _ = (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) * (a - b) := hgeom.symm
              _ = f 1 * (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) := by
                    rw [hf1, mul_comm]
          exact mul_left_cancel₀ hab_ne h2
        have h2prod : (2 : ℤ) ∣ ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
          rw [← hsplit]
          exact h.trans (Finset.dvd_prod_of_mem f hnm_erase)
        have hcast1 : (((∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) : ℤ) : ZMod 2)
            = ((n : ℕ) : ZMod 2) := by
          push_cast
          calc ∑ i ∈ Finset.range n, ((a : ZMod 2) ^ i * (b : ZMod 2) ^ (n - 1 - i))
              = ∑ i ∈ Finset.range n, (1 : ZMod 2) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [cast_int_eq_one_zmod_two ha, cast_int_eq_one_zmod_two hb, one_pow, one_pow,
                  one_mul]
            _ = ((n : ℕ) : ZMod 2) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have h0 : (((∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) : ℤ) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2prod
        rw [hcast1, cast_nat_eq_one_zmod_two hodd] at h0
        exact one_ne_zero h0

/-- ⭐ **Хвост Ш3 (`q = 2`), значение**: при нечётных `x, y` и `m ≥ 2`
`v₂(Φ_{2^m}(x,y)) = 1` (`Φ_{2^m}(x,y) = x^{2^{m-1}} + y^{2^{m-1}} ≡ 2 (mod 4)`). -/
theorem padicValInt_two_cyclotomic₂_two_pow {x y : ℤ} (hx : Odd x) (hy : Odd y) {m : ℕ}
    (hm : 1 < m) :
    padicValInt 2 (MvPolynomial.eval ![x, y] (cyclotomic₂ (2 ^ m) ℤ)) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [eval_two_pow_succ_eq]
  have hj : 1 ≤ j := by omega
  have hx4 : x ^ 2 ^ j ≡ 1 [ZMOD 4] := by
    have hw : x ^ 2 ≡ 1 [ZMOD 4] := by
      show x ^ 2 % 4 = 1 % 4
      rw [Int.sq_emod_four_eq_one_of_odd hx]
      norm_num
    have hmul : x ^ 2 ^ j = (x ^ 2) ^ (2 ^ (j - 1)) := by
      have hexp : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj]
        rw [pow_add, pow_one, mul_comm]
      rw [hexp, pow_mul]
    rw [hmul]
    simpa using Int.ModEq.pow (2 ^ (j - 1)) hw
  have hy4 : y ^ 2 ^ j ≡ 1 [ZMOD 4] := by
    have hw : y ^ 2 ≡ 1 [ZMOD 4] := by
      show y ^ 2 % 4 = 1 % 4
      rw [Int.sq_emod_four_eq_one_of_odd hy]
      norm_num
    have hmul : y ^ 2 ^ j = (y ^ 2) ^ (2 ^ (j - 1)) := by
      have hexp : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj]
        rw [pow_add, pow_one, mul_comm]
      rw [hexp, pow_mul]
    rw [hmul]
    simpa using Int.ModEq.pow (2 ^ (j - 1)) hw
  have hz4 : (x ^ 2 ^ j + y ^ 2 ^ j) % 4 = 2 := by
    have h := Int.ModEq.add hx4 hy4
    have h' : (x ^ 2 ^ j + y ^ 2 ^ j) % 4 = (1 + 1) % 4 := h
    rw [h']
    norm_num
  have hz2 : (2 : ℤ) ∣ x ^ 2 ^ j + y ^ 2 ^ j := by
    have hev : Even (x ^ 2 ^ j + y ^ 2 ^ j) := (hx.pow).add_odd (hy.pow)
    simpa [even_iff_two_dvd] using hev
  have hz4n : ¬ (2 : ℤ) ^ (1 + 1) ∣ x ^ 2 ^ j + y ^ 2 ^ j := by
    have h4 : (2 : ℤ) ^ (1 + 1) = 4 := by norm_num
    rw [h4]
    intro hd
    rw [Int.dvd_iff_emod_eq_zero] at hd
    rw [hz4] at hd
    norm_num at hd
  have hxne : x ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hx
    omega
  have hyne : y ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hy
    omega
  have hzpos : 0 < x ^ 2 ^ j + y ^ 2 ^ j := by
    have hx2 : 0 < x ^ 2 ^ j := by
      have hmul : x ^ 2 ^ j = (x ^ 2 ^ (j - 1)) ^ 2 := by
        have hexp : 2 ^ j = 2 ^ (j - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel hj]
          rw [pow_add, pow_one]
        rw [hexp, pow_mul]
      rw [hmul]
      exact sq_pos_of_ne_zero (pow_ne_zero _ hxne)
    have hy2 : 0 < y ^ 2 ^ j := by
      have hmul : y ^ 2 ^ j = (y ^ 2 ^ (j - 1)) ^ 2 := by
        have hexp : 2 ^ j = 2 ^ (j - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel hj]
          rw [pow_add, pow_one]
        rw [hexp, pow_mul]
      rw [hmul]
      exact sq_pos_of_ne_zero (pow_ne_zero _ hyne)
    linarith
  have hz_ne : x ^ 2 ^ j + y ^ 2 ^ j ≠ 0 := by omega
  have hv : emultiplicity (2 : ℤ) (x ^ 2 ^ j + y ^ 2 ^ j) = 1 := by
    refine emultiplicity_eq_coe.mpr ⟨?_, ?_⟩
    · simpa using hz2
    · simpa using hz4n
  apply Nat.cast_injective (R := ENat)
  rw [← ZsigmondyBang10.emultiplicity_eq_padicValInt (p := 2) (by norm_num) hz_ne]
  exact hv

-- ============================================================
-- §2. ⭐ ЯДРО: НЕТ ПРИМИТИВНОГО ДЕЛИТЕЛЯ ⟹ Φ_n(a,1) — ПРОСТОЕ
-- ============================================================

/-- ⭐ **Ядро Биркгофа–Вандивера (специализация `b = 1`)**: если у `a^n − 1`
нет примитивного простого делителя (в форме `hdvd`: у каждой простой `p` с
`a^n ≡ 1 (mod p)` есть меньшая степень `k`, `0 < k < n`, с `a^k ≡ 1`), то
`Φ_n(a,1)` — простое число, и оно равно наибольшему простому делителю `n`
(`IsGreatest n.primeFactors p`).

Аргумент: каждый простой делитель `p` значения `Φ_n(a,1)` не делит `a`
(§0); критерий Ш3 даёт `n = p^{v_p(n)}·ord_p(a)` с `ord < n`, откуда `p ∣ n`
и «наибольшесть» (`ord ∣ p−1`); случай `p = 2` — критерий §1 (`n = 2^v`).
Значит `Φ_n(a,1)` — степень простого `p` (`IsPrimePow`); показатель равен `1`
(формула `v_p(Φ_n) = 1`: Ш3 при `β ≥ 1`, `v₂`-лемма §1 при `p = 2`). -/
theorem exists_prime_eval_eq_of_no_primitive {a n : ℕ} (ha : 2 ≤ a) (hn : 2 < n)
    (hdvd : ∀ p : ℕ, p.Prime → (a : ZMod p) ^ n = 1 →
      ∃ k, k ≠ 0 ∧ k < n ∧ (a : ZMod p) ^ k = 1) :
    ∃ p : ℕ, p.Prime ∧ IsGreatest n.primeFactors p ∧
      MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) = (p : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  have ha1 : 1 < a := by omega
  have habs : |(a : ℤ)| ≠ |(1 : ℤ)| := by
    have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (a : ℤ)), abs_one]
    omega
  have hΦgt1 : 1 < MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) :=
    one_lt_eval_cyclotomic₂_int (n := n) (a := (a : ℤ)) (b := 1) (by omega)
      (by exact_mod_cast ha1) (by norm_num)
  have hΦpos : 0 < MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) :=
    lt_trans zero_lt_one hΦgt1
  set Φ : ℤ := MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) with hΦdef
  set Φn : ℕ := Φ.natAbs with hΦn_def
  have hΦncast : (Φn : ℤ) = Φ := by
    rw [hΦn_def]
    exact Int.natAbs_of_nonneg hΦpos.le
  have hΦn1 : Φn ≠ 1 := by
    intro h1
    rw [h1] at hΦncast
    omega
  have hodd1 : Odd (1 : ℤ) := ⟨0, by norm_num⟩
  have H : ∀ p : ℕ, p.Prime → p ∣ Φn →
      ¬ (p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ Φ ∧ IsGreatest n.primeFactors p := by
    intro p hp hpΦn
    haveI : Fact p.Prime := ⟨hp⟩
    have hpΦ : (p : ℤ) ∣ Φ := by
      rw [← hΦncast]
      exact_mod_cast hpΦn
    have hpΦeval : (p : ℤ) ∣ MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) := hΦdef ▸ hpΦ
    have hpa : ¬ (p : ℤ) ∣ (a : ℤ) := not_dvd_of_dvd_eval_cyclotomic₂_one hnpos hp hpΦeval
    refine ⟨hpa, hpΦ, ?_⟩
    have hmod : (a : ZMod p) ^ n = 1 := pow_eq_one_of_dvd_eval_cyclotomic₂_one hnpos hpΦeval
    obtain ⟨k, hk0, hkn, hak⟩ := hdvd p hp hmod
    have hle : orderOf (a : ZMod p) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (orderOf_dvd_of_pow_eq_one hak)
    have hdlt : orderOf (a : ZMod p) < n := lt_of_le_of_lt hle hkn
    rcases eq_or_ne p 2 with rfl | hp2
    · have hpa2 : ¬ (2 : ℤ) ∣ (a : ℤ) := hpa
      have ha_odd : Odd (a : ℤ) := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        exact hpa2
      have h2Φ := hpΦeval
      obtain ⟨v, hv⟩ := eq_pow_two_of_two_dvd_eval_cyclotomic₂ ha_odd hodd1 habs h2Φ
      have hv0 : v ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hv
        omega
      constructor
      · rw [Finset.mem_coe]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by rw [hv]; exact dvd_pow_self 2 hv0, hn0⟩
      · intro q hq
        rw [Finset.mem_coe] at hq
        rw [Nat.mem_primeFactors] at hq
        obtain ⟨hqp, hqn, -⟩ := hq
        have hq2 : q ∣ 2 := by
          rw [hv] at hqn
          exact hqp.dvd_of_dvd_pow hqn
        have hq_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2
        omega
    · have hpo : Odd p := Nat.Prime.odd_of_ne_two hp hp2
      have Hn := ZsigmondyBang10.eq_pow_padicValNat_mul_orderOf_of_dvd_eval_cyclotomic₂
        (q := p) (n := n) (x := (a : ℤ)) (y := 1) hpo hpa habs hpΦeval
      have Hn' : n = p ^ padicValNat p n * orderOf (a : ZMod p) := by
        simpa using Hn
      constructor
      · rw [Finset.mem_coe]
        rw [Nat.mem_primeFactors]
        refine ⟨hp, ?_, hn0⟩
        by_contra hpnd
        rw [padicValNat.eq_zero_of_not_dvd hpnd, pow_zero, one_mul] at Hn'
        omega
      · intro q hq
        rw [Finset.mem_coe] at hq
        rw [Nat.mem_primeFactors] at hq
        obtain ⟨hqp, hqn, -⟩ := hq
        rcases eq_or_ne q p with rfl | hqp_ne
        · exact le_rfl
        · have hqd : q ∣ orderOf (a : ZMod p) := by
            have hqpow : ¬ q ∣ p ^ padicValNat p n := fun hd =>
              hqp_ne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hd))
            rw [Hn'] at hqn
            exact (hqp.dvd_mul.mp hqn).resolve_left hqpow
          have haz : (a : ZMod p) ≠ 0 := by
            intro h0
            exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) p).mp (by simpa using h0))
          have hd_dvd : orderOf (a : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one haz
          have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hqd.trans hd_dvd)
          omega
  obtain ⟨p, β, hp, hβ0, hΦpow⟩ : IsPrimePow Φn := by
    rw [isPrimePow_iff_unique_prime_dvd]
    obtain ⟨p, hp, hpΦn⟩ := Nat.exists_prime_and_dvd hΦn1
    refine ⟨p, ⟨hp, hpΦn⟩, ?_⟩
    rintro q ⟨hq, hqΦn⟩
    have h1 : IsGreatest n.primeFactors p := (H p hp hpΦn).2.2
    have h2 : IsGreatest n.primeFactors q := (H q hq hqΦn).2.2
    exact le_antisymm (h1.2 h2.1) (h2.2 h1.1)
  have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
  haveI : Fact p.Prime := ⟨hpN⟩
  have hpdvd : p ∣ p ^ β := dvd_pow_self p hβ0.ne'
  rw [hΦpow] at hpdvd
  have Hpa : ¬ (p : ℤ) ∣ (a : ℤ) := (H p hpN hpdvd).1
  have HpΦ : (p : ℤ) ∣ Φ := (H p hpN hpdvd).2.1
  have Hpn : IsGreatest n.primeFactors p := (H p hpN hpdvd).2.2
  have HpΦeval : (p : ℤ) ∣ MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) := hΦdef ▸ HpΦ
  suffices β = 1 by
    refine ⟨p, hpN, Hpn, ?_⟩
    rw [← hΦncast, ← hΦpow, this, pow_one]
  have hpn_dvd : p ∣ n := by
    have hmem : p ∈ n.primeFactors := by simpa using Hpn.1
    exact (Nat.mem_primeFactors.mp hmem).2.1
  have hv_ne : padicValNat p n ≠ 0 := (dvd_iff_padicValNat_ne_zero hn0).mp hpn_dvd
  have hval_nat : padicValInt p (Φn : ℤ) = β := by
    rw [← hΦpow, padicValInt.of_nat, padicValNat.prime_pow]
  rcases eq_or_ne p 2 with rfl | hp2
  · have hpa2 : ¬ (2 : ℤ) ∣ (a : ℤ) := Hpa
    have ha_odd : Odd (a : ℤ) := by
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]
      exact hpa2
    obtain ⟨v, hv⟩ := eq_pow_two_of_two_dvd_eval_cyclotomic₂ ha_odd hodd1 habs (hΦdef ▸ HpΦ)
    have hv1 : 1 < v := by
      rcases v with _ | _ | v
      · rw [pow_zero] at hv
        omega
      · rw [pow_one] at hv
        omega
      · omega
    have hval1 : padicValInt 2 Φ = 1 := by
      rw [hΦdef, hv]
      exact padicValInt_two_cyclotomic₂_two_pow (x := (a : ℤ)) (y := 1) ha_odd hodd1 hv1
    have hval2 : padicValInt 2 Φ = β := by
      rw [← hΦncast]
      exact hval_nat
    omega
  · have hpo : Odd p := Nat.Prime.odd_of_ne_two hpN hp2
    have Hn := ZsigmondyBang10.eq_pow_padicValNat_mul_orderOf_of_dvd_eval_cyclotomic₂
      (q := p) (n := n) (x := (a : ℤ)) (y := 1) hpo Hpa habs HpΦeval
    have hy1 : ¬ (p : ℤ) ∣ (1 : ℤ) := fun hh => hpN.not_dvd_one (Int.natCast_dvd_natCast.mp hh)
    have hval1 : padicValInt p Φ = 1 := by
      rw [hΦdef, Hn]
      exact ZsigmondyBang10.padicValInt_cyclotomic₂_pow_mul_orderOf (q := p)
        (β := padicValNat p n) hpo Hpa hy1 habs hv_ne
    have hval2 : padicValInt p Φ = β := by
      rw [← hΦncast]
      exact hval_nat
    omega

-- ============================================================
-- §3. ⭐ ПРОТИВОРЕЧИЕ БИРКГОФА–ВАНДИВЕРА: a = 2
-- ============================================================

/-- ⭐ **Противоречие БВ**: если у `a^n − 1` нет примитивного простого делителя
(`2 < n`), то `a − 1 < 2`, т. е. `a = 2`.

Доказательство: `Φ_n(a,1) = p` (§2) и `a − 1 ≥ 2` дают
`2^{p−1} ≤ (a−1)^{p−1} ≤ (a−1)^{φ(n)} < Φ_n(a,1) = p`, а всегда `p ≤ 2^{p−1}` —
противоречие. -/
theorem eq_two_of_no_primitive {a n : ℕ} (ha : 2 ≤ a) (hn : 2 < n)
    (hdvd : ∀ p : ℕ, p.Prime → (a : ZMod p) ^ n = 1 →
      ∃ k, k ≠ 0 ∧ k < n ∧ (a : ZMod p) ^ k = 1) :
    a = 2 := by
  suffices a - 1 < 2 by omega
  by_contra! hle
  obtain ⟨p, hp, hpn, hΦp⟩ := exists_prime_eval_eq_of_no_primitive ha hn hdvd
  have H1 : 2 ^ (p - 1) < p := by
    have hpdn : p ∣ n := (Nat.mem_primeFactors.mp hpn.1).2.1
    have h1 : (2 : ℤ) ^ (p - 1) ≤ ((a : ℤ) - 1) ^ (p - 1) := by
      apply pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2)
      omega
    have h2 : ((a : ℤ) - 1) ^ (p - 1) ≤ ((a : ℤ) - 1) ^ n.totient := by
      apply pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ (a : ℤ) - 1)
      rw [← Nat.totient_prime hp]
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < n))
        (Nat.totient_dvd_of_dvd hpdn)
    have h3 : ((a : ℤ) - 1) ^ n.totient
        < MvPolynomial.eval ![(a : ℤ), 1] (cyclotomic₂ n ℤ) :=
      sub_pow_totient_lt_eval_cyclotomic₂_int (n := n) (a := (a : ℤ)) (b := 1) (by omega)
        (by omega) (by norm_num)
    have h3' : ((a : ℤ) - 1) ^ n.totient < (p : ℤ) := by
      rw [← hΦp]
      exact h3
    have : (2 : ℤ) ^ (p - 1) < (p : ℤ) := lt_of_le_of_lt (le_trans h1 h2) h3'
    exact_mod_cast this
  have H2 : p ≤ 2 ^ (p - 1) := by
    calc p = p - 1 + 1 := by rw [Nat.sub_add_cancel hp.one_lt.le]
      _ ≤ 2 ^ (p - 1) := by
          rw [Nat.succ_le_iff]
          exact Nat.lt_pow_self (by norm_num : 1 < 2)
  exact absurd H2 (not_le.mpr H1)

-- ============================================================
-- §4. ЧЕСТНЫЙ СТАТУС (комментарий)
-- ============================================================
--
-- Закрыто этой компонентой (ядро Ш5, первая половина — сборка БВ):
--   * §0: `sq_zmod_two`, `cast_int_eq_one_zmod_two`/`cast_nat_eq_one_zmod_two`
--     (нечётные = 1 mod 2), `pow_eq_pow_of_dvd_eval_cyclotomic₂`,
--     `pow_eq_one_of_dvd_eval_cyclotomic₂_one`, `not_dvd_of_dvd_eval_cyclotomic₂_one`,
--     `cast_eval_sq_eq_zmod_two`, `two_dvd_eval_sq_iff` (сведение по mod 2);
--   * §1 (хвост Ш3, q = 2): ⭐ `eq_pow_two_of_two_dvd_eval_cyclotomic₂`
--     (`2 ∣ Φ_n(a,b)`, `a,b` нечётны, `|a| ≠ |b|` ⟹ `n = 2^v`; индукция:
--     чётный случай — телескопы `cyclotomic₂_mul_prime…` + сведение mod 2,
--     нечётный — произведение по делителям и нечётная геометрическая сумма)
--     и ⭐ `padicValInt_two_cyclotomic₂_two_pow` (`v₂(Φ_{2^m}(x,y)) = 1`,
--     `m ≥ 2`; `Φ_{2^m} = x^{2^{m-1}} + y^{2^{m-1}} ≡ 2 mod 4`);
--   * §2: ⭐⭐ `exists_prime_eval_eq_of_no_primitive` — ядро Биркгофа–Вандивера:
--     если у `a^n − 1` нет примитивного простого делителя (форма `hdvd`), то
--     `Φ_n(a,1) = p` простое и `IsGreatest n.primeFactors p` (случай `p = 2` —
--     критерий §1; нечётный `p` — критерий Ш3 `n = p^{v_p(n)}·ord` ⟹ `p ∣ n`
--     и `ord ∣ p−1`; затем `IsPrimePow` и `v_p(Φ_n) = 1`);
--   * §3: ⭐ `eq_two_of_no_primitive` — противоречие БВ: `a − 1 ≥ 2` даёт
--     `2^{p−1} ≤ (a−1)^{p−1} ≤ (a−1)^{φ(n)} < p` при `p ≤ 2^{p−1}`,
--     значит `a = 2`.
--
-- Не закрыто (вторая половина Ш5 — следующая волна):
--   * лемма `aux` (`zsigmondy_aux`): из `Φ_{p·k}(2,1) = p`, `2 < p·k`, `k < p`,
--     `p ∤ k` следует `p = 3 ∧ k = 2` (оценки Hle₁–Hlt₅ из Ш4 + `expand`);
--   * `eq_six_of_no_primitive`: при `a = 2` разбор `n = p^β·ord` (β = 1 — aux;
--     β ≥ 2 — оценки через `cyclotomic₂_mul_prime_pow_of_dvd`) даёт `n = 6`;
--   * сборка `BangStatement` пилота (n = 2 — пилот; n > 2 — §2–§3 + aux)
--     и витрины; хвост Ш3 `q = 2` закрыт здесь лишь частично (критерий 2 ∣ Φ
--     и значение v₂; перенос §4–§5 комп. 10 на q = 2 не требуется для сборки).
--
-- Инженерные заметки: (а) `IsPrimePow` даёт `Prime p` (не `Nat.Prime p`) —
-- конверсия `Nat.prime_iff`; (б) `IsGreatest (↑n.primeFactors) p` — коэрция
-- Finset → Set, переписывание через `Finset.mem_coe`; (в) `norm_num` не берёт
-- `(2 : ZMod 2) = 0` — через `ZMod.natCast_eq_zero_iff` + `dvd_rfl`;
-- (г) `geom_sum₂_mul` имеет порядок `a^i * b^{n-1-i}` — суммы приведены к нему;
-- (д) `congr 1` на `eval f P = eval g P` вырождается в равенство функций —
-- равенство векторов оформлено явной гипотезой `hv2` и `rw`.

end ZsigmondyBang12
