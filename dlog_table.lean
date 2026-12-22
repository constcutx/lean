import Mathlib

import rotate_shift

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# dlog_table.lean — дискретный логарифм через первообразный корень; χ-тождество

План LEANIFY §78 (агент A6, `dlog_table.lean`). Для простого `p` и первообразного
корня `b : ZMod p` (в терминах mathlib: `IsPrimitiveRoot b (p − 1)`) строится
дискретный логарифм `dlog b hb m` — минимальный `k` с `b^k = m` (на ненулевых
`m : ZMod p`), и доказывается:

* `dlog_exists` — существование: у каждого `m ≠ 0` есть представление `m = b^k`,
  `k < p − 1`; вывод: `b` — образующая группы единиц (циклическая подгруппа
  `zpowers` порядка `p − 1` совпадает с корнями `(p−1)`-й степени из 1 —
  `IsPrimitiveRoot.zpowers_eq`), а любая единица лежит в них по малой теореме
  Ферма (`ZMod.units_pow_card_sub_one_eq_one`);
* `dlog_spec`: `b^{dlog b hb m} = m`; `dlog_eq_iff` — характеристика
  «единственный `k ∈ [0, p−1)` с `b^k = m`»; `dlog_pow`: `dlog (b^k) = k mod (p−1)`;
  `dlog_mul` — аддитивность по модулю `p − 1` (dlog — изоморфизм `(Z/p)^× → Z/(p−1)`);
* `pow_div_two_eq_neg_one`: `b^{(p−1)/2} = −1` (p нечётно; элемент порядка 2
  в поле — минус единица); `dlog_neg_one`: `dlog b hb (−1) = (p−1)/2`
  (в обозначениях плана: `dlog(p−1) = T/2` при `T = p−1`);
* χ-тождество `quadraticChar_eq_neg_one_pow_dlog`:
  `χ(m) = (−1)^{dlog m}` для квадратичного характера (`χ = quadraticChar (ZMod p)`,
  он же `legendreSym p`), т.к. `m^{(p−1)/2} = (b^{(p−1)/2})^{dlog m} = (−1)^{dlog m}`
  и по эйлерову критерию `χ(m) = m^{(p−1)/2}`; в форме Лежандра —
  `legendreSym_eq_neg_one_pow_dlog`; следствие `even_dlog_of_isSquare`:
  у квадратичного вычета dlog чётен;
* мост к `rotate_shift.lean` (`bridge_cyclic_seven`): для `C = 142857` (циклическое
  число 1/7, база `10 ≡ 3 (mod 7)`) умножение на `k` — это циклический сдвиг цифр
  на `dlog(k)` позиций: `C·k = L_{dlog(k)}(C)`, где `L_s = (rot 6)^[s]` —
  итерация поворота из `rotate_shift.lean` (`cycle_iter_table`);
* витрины: `p = 7` (база `3 = 10`, таблица `dlog (m) = [0,2,1,4,5,3]`, m = 1..6)
  и `p = 13` (база `2`, таблица для m = 1..12); таблица знаков χ для p = 7.

БЕЗ sorry / axiom / native_decide / unsafe. Зависимость: rotate_shift.lean (импорт).
-/

namespace DlogTable

variable {p : ℕ} [Fact p.Prime]

-- ============================================================
-- §1. СУЩЕСТВОВАНИЕ ДИСКРЕТНОГО ЛОГАРИФМА
-- ============================================================

/-- Первообразный корень `b : ZMod p` в двух эквивалентных формах:
`IsPrimitiveRoot b (p−1)` (mathlib, корни из единицы) ⟺ `orderOf b = p − 1`
(«порядок = p−1»). -/
theorem isPrimitiveRoot_iff_orderOf (b : ZMod p) :
    IsPrimitiveRoot b (p - 1) ↔ orderOf b = p - 1 :=
  IsPrimitiveRoot.iff_orderOf

/-- СУЩЕСТВОВАНИЕ DLOG: для любого `m ≠ 0` найдётся `k < p − 1` с `b^k = m`.
Доказательство — через группу единиц `(ZMod p)ˣ`:
`u = mk0 b` — элемент порядка `p − 1`, его циклическая подгруппа
`Subgroup.zpowers u` совпадает с `rootsOfUnity (p−1)` (лемма
`IsPrimitiveRoot.zpowers_eq`), а любой `v = mk0 m` лежит в `rootsOfUnity (p−1)`
по малой теореме Ферма `ZMod.units_pow_card_sub_one_eq_one`; остаётся записать
`v = u^i` (i : ℤ) и заменить `i` на `i % (p−1)` (`zpow_eq_zpow_emod'`). -/
theorem dlog_exists {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) {m : ZMod p}
    (hm : m ≠ 0) : ∃ k : ℕ, k < p - 1 ∧ b ^ k = m := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : p - 1 ≠ 0 := by omega
  haveI : NeZero (p - 1) := ⟨hp1⟩
  have hb0 : b ≠ 0 := hb.ne_zero hp1
  let u : (ZMod p)ˣ := Units.mk0 b hb0
  let v : (ZMod p)ˣ := Units.mk0 m hm
  have hbu : (u : ZMod p) = b := Units.val_mk0 hb0
  have hu : IsPrimitiveRoot u (p - 1) := by
    rw [← IsPrimitiveRoot.coe_units_iff, hbu]
    exact hb
  have hv : v ∈ rootsOfUnity (p - 1) (ZMod p) := by
    rw [mem_rootsOfUnity]
    exact ZMod.units_pow_card_sub_one_eq_one p v
  have hmem : v ∈ Subgroup.zpowers u := by
    rw [IsPrimitiveRoot.zpowers_eq hu]
    exact hv
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hpos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hnz : ((p - 1 : ℕ) : ℤ) ≠ 0 := ne_of_gt hpos
  have hnn : 0 ≤ i % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg i hnz
  refine ⟨(i % ((p - 1 : ℕ) : ℤ)).toNat, ?_, ?_⟩
  · have h1 : ((i % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) < ((p - 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]
      exact Int.emod_lt_of_pos i hpos
    omega
  · have huw : u ^ ((i % ((p - 1 : ℕ) : ℤ)).toNat) = v := by
      have h1 : u ^ (i % ((p - 1 : ℕ) : ℤ)) = v :=
        (zpow_eq_zpow_emod' (x := u) (n := p - 1) i hu.pow_eq_one).symm.trans hi
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      exact h1
    have hval : (u : ZMod p) ^ ((i % ((p - 1 : ℕ) : ℤ)).toNat) = (v : ZMod p) := by
      simpa using congrArg (fun w : (ZMod p)ˣ => ((w : ZMod p))) huw
    have hbv : (v : ZMod p) = m := Units.val_mk0 hm
    simpa [hbu, hbv] using hval

-- ============================================================
-- §2. ОПРЕДЕЛЕНИЕ dlog И БАЗОВЫЕ ТОЖДЕСТВА
-- ============================================================

/-- ДИСКРЕТНЫЙ ЛОГАРИФМ по первообразному корню `b`: минимальный `k` со
свойством `b^k = m`. Для `m = 0` значение доопределено нулём (вне основного
случая; все теоремы ниже предполагают `m ≠ 0`). -/
noncomputable def dlog (b : ZMod p) (hb : IsPrimitiveRoot b (p - 1)) (m : ZMod p) : ℕ :=
  if hm : m = 0 then 0 else Nat.find (dlog_exists hb hm)

/-- СПЕЦИФИКАЦИЯ: `b^{dlog m} = m` для `m ≠ 0` (минимальность — в `dlog_eq_iff`). -/
theorem dlog_spec {b m : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) (hm : m ≠ 0) :
    b ^ dlog b hb m = m := by
  rw [dlog, dite_eq_right hm]
  exact (Nat.find_spec (dlog_exists hb hm)).2

/-- ГРАНИЦА: `dlog m < p − 1` (представитель берётся в `[0, p−1)`). -/
theorem dlog_lt {b m : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) (hm : m ≠ 0) :
    dlog b hb m < p - 1 := by
  rw [dlog, dite_eq_right hm]
  exact (Nat.find_spec (dlog_exists hb hm)).1

/-- ХАРАКТЕРИЗАЦИЯ: `dlog b hb m` — ЕДИНСТВЕННЫЙ `k ∈ [0, p−1)` с `b^k = m`.
(Вперёд — спецификация и граница; назад — минимальность `Nat.find`
и инъективность `b^·` на `[0, p−1)` в силу порядка `b − 1`.) -/
theorem dlog_eq_iff {b m : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) (hm : m ≠ 0) (k : ℕ) :
    dlog b hb m = k ↔ k < p - 1 ∧ b ^ k = m := by
  constructor
  · rintro rfl
    exact ⟨dlog_lt hb hm, dlog_spec hb hm⟩
  · rintro ⟨hk, hkpow⟩
    rw [dlog, dite_eq_right hm]
    rw [Nat.find_eq_iff (p := fun j => j < p - 1 ∧ b ^ j = m) (dlog_exists hb hm)]
    refine ⟨⟨hk, hkpow⟩, fun j hj hcon => ?_⟩
    obtain ⟨hj1, hj2⟩ := hcon
    exact absurd (hb.pow_inj hj1 hk (hj2.trans hkpow.symm)) (Nat.ne_of_lt hj)

/-- ОСНОВНОЕ ТОЖДЕСТВО: `dlog (b^k) = k mod (p − 1)` — dlog обратен возведению
в степень по модулю порядка `p − 1`. -/
theorem dlog_pow {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) (k : ℕ) :
    dlog b hb (b ^ k) = k % (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 0 < p - 1 := by omega
  have hb0 : b ≠ 0 := hb.ne_zero (by omega : p - 1 ≠ 0)
  refine (dlog_eq_iff hb (pow_ne_zero k hb0) _).mpr ⟨Nat.mod_lt k hp1, ?_⟩
  exact (pow_eq_pow_mod k hb.pow_eq_one).symm

/-- `dlog 1 = 0`. -/
theorem dlog_one {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) :
    dlog b hb 1 = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine (dlog_eq_iff hb one_ne_zero 0).mpr ⟨by omega, by simp⟩

/-- `dlog m = 0 ⟺ m = 1` (на ненулевых `m`). -/
theorem dlog_eq_zero_iff {b m : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) (hm : m ≠ 0) :
    dlog b hb m = 0 ↔ m = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [dlog_eq_iff hb hm 0]
  constructor
  · rintro ⟨-, hpow⟩
    simpa using hpow.symm
  · rintro rfl
    exact ⟨by omega, by simp⟩

/-- АДДИТИВНОСТЬ (mod p−1): `dlog (m·n) = dlog m + dlog n  (mod p−1)` —
`dlog` есть изоморфизм групп `(ZMod p)ˣ → Z/(p−1)`. -/
theorem dlog_mul {b m n : ZMod p} (hb : IsPrimitiveRoot b (p - 1))
    (hm : m ≠ 0) (hn : n ≠ 0) :
    dlog b hb (m * n) = (dlog b hb m + dlog b hb n) % (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 0 < p - 1 := by omega
  refine (dlog_eq_iff hb (mul_ne_zero hm hn) _).mpr ⟨Nat.mod_lt _ hp1, ?_⟩
  rw [← pow_eq_pow_mod (dlog b hb m + dlog b hb n) hb.pow_eq_one, pow_add,
    dlog_spec hb hm, dlog_spec hb hn]

/-- ИНЪЕКТИВНОСТЬ на ненулевых: равные dlog ⟹ равные аргументы. -/
theorem eq_of_dlog_eq {b m n : ZMod p} (hb : IsPrimitiveRoot b (p - 1))
    (hm : m ≠ 0) (hn : n ≠ 0) (h : dlog b hb m = dlog b hb n) : m = n := by
  rw [← dlog_spec hb hm, ← dlog_spec hb hn, h]

-- ============================================================
-- §3. ЭЛЕМЕНТ ПОРЯДКА 2: b^{(p−1)/2} = −1 и dlog(−1) = (p−1)/2
-- ============================================================

/-- Половина порядка: `b^{(p−1)/2} = −1` (p нечётно). `b^{(p−1)/2}` —
корень степени 2 из 1 и не 1 (иначе `(p−1) ∣ (p−1)/2`), значит `−1`. -/
theorem pow_div_two_eq_neg_one {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1))
    (hpodd : p % 2 = 1) : b ^ ((p - 1) / 2) = -1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdpos : 0 < (p - 1) / 2 := by omega
  have hdlt : (p - 1) / 2 < p - 1 := by omega
  have h2 : IsPrimitiveRoot (b ^ ((p - 1) / 2)) 2 := by
    refine (IsPrimitiveRoot.iff (by norm_num)).mpr ⟨?_, ?_⟩
    · rw [← pow_mul, show ((p - 1) / 2) * 2 = p - 1 by omega]
      exact hb.pow_eq_one
    · intro l hl0 hl2
      interval_cases l
      rw [pow_one]
      intro hbd
      have hdvd : p - 1 ∣ (p - 1) / 2 := hb.dvd_of_pow_eq_one _ hbd
      have := Nat.le_of_dvd hdpos hdvd
      omega
  exact IsPrimitiveRoot.eq_neg_one_of_two_right h2

/-- `dlog(−1) = (p−1)/2` — прообраз единственного элемента порядка 2.
В обозначениях плана §78 (`T = p−1`): `dlog(p−1) = T/2`. -/
theorem dlog_neg_one {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1)) (hpodd : p % 2 = 1) :
    dlog b hb (-1) = (p - 1) / 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine (dlog_eq_iff hb (neg_ne_zero.mpr one_ne_zero) _).mpr ⟨by omega, ?_⟩
  exact pow_div_two_eq_neg_one hb hpodd

-- ============================================================
-- §4. χ-ТОЖДЕСТВО: χ(m) = (−1)^{dlog m}
-- ============================================================
-- Квадратичный характер F = ZMod p (он же знак Лежандра, `legendreSym p a =
-- quadraticChar (ZMod p) (a : ZMod p)`) на ненулевом m равен m^{(p−1)/2}
-- (эйлеров критерий, `quadraticChar_eq_pow_of_char_ne_two` + `ZMod.card`).
-- С другой стороны m = b^{dlog m}, поэтому
--     m^{(p−1)/2} = (b^{(p−1)/2})^{dlog m} = (−1)^{dlog m}
-- (§3: b^{(p−1)/2} = −1, т.к. b — первообразный корень и p нечётно).

/-- χ-ТОЖДЕСТВО (основная форма): для нечётного p и первообразного корня b
квадратичный характер равен знаку dlog: `χ(m) = (−1)^{dlog_b(m)}`. -/
theorem quadraticChar_eq_neg_one_pow_dlog {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1))
    (hpodd : p % 2 = 1) {m : ZMod p} (hm : m ≠ 0) :
    quadraticChar (ZMod p) m = (-1 : ℤ) ^ dlog b hb m := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    omega
  have hpdiv : p / 2 = (p - 1) / 2 := by omega
  have hpow : m ^ (p / 2) = (-1 : ZMod p) ^ dlog b hb m := by
    calc m ^ (p / 2) = (b ^ dlog b hb m) ^ (p / 2) := by rw [dlog_spec hb hm]
      _ = (b ^ dlog b hb m) ^ ((p - 1) / 2) := by rw [hpdiv]
      _ = (b ^ ((p - 1) / 2)) ^ dlog b hb m := by
            simp only [← pow_mul, Nat.mul_comm ((p - 1) / 2) (dlog b hb m)]
      _ = (-1 : ZMod p) ^ dlog b hb m := by rw [pow_div_two_eq_neg_one hb hpodd]
  rcases Nat.even_or_odd (dlog b hb m) with he | ho
  · have hZ : ((-1 : ZMod p) ^ dlog b hb m) = 1 := he.neg_one_pow
    have hZi : ((-1 : ℤ) ^ dlog b hb m) = 1 := he.neg_one_pow
    rw [quadraticChar_eq_pow_of_char_ne_two hchar hm, ZMod.card p, hpow, hZ, ite_eq_left rfl, hZi]
  · have hZ : ((-1 : ZMod p) ^ dlog b hb m) = -1 := ho.neg_one_pow
    have hZi : ((-1 : ℤ) ^ dlog b hb m) = -1 := ho.neg_one_pow
    rw [quadraticChar_eq_pow_of_char_ne_two hchar hm, ZMod.card p, hpow, hZ,
      ite_eq_right (Ring.neg_one_ne_one_of_char_ne_two hchar), hZi]

/-- χ-ТОЖДЕСТВО в форме знака Лежандра: `(a/p) = (−1)^{dlog_b(a)}` для `p ∤ a`. -/
theorem legendreSym_eq_neg_one_pow_dlog {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1))
    (hpodd : p % 2 = 1) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = (-1 : ℤ) ^ dlog b hb (a : ZMod p) :=
  quadraticChar_eq_neg_one_pow_dlog hb hpodd ha

/-- СЛЕДСТВИЕ: у квадратичного вычета (`IsSquare m`, m ≠ 0) дискретный логарифм
чётен — знак χ(m) = 1 читается как `(−1)^{dlog m} = 1`. -/
theorem even_dlog_of_isSquare {b : ZMod p} (hb : IsPrimitiveRoot b (p - 1))
    (hpodd : p % 2 = 1) {m : ZMod p} (hm : m ≠ 0) (hs : IsSquare m) :
    Even (dlog b hb m) := by
  have hchi : quadraticChar (ZMod p) m = 1 := (quadraticChar_one_iff_isSquare hm).mpr hs
  have h := quadraticChar_eq_neg_one_pow_dlog hb hpodd hm
  rw [hchi] at h
  rcases Nat.even_or_odd (dlog b hb m) with he | ho
  · exact he
  · exfalso
    have h1 : ((-1 : ℤ) ^ dlog b hb m) = -1 := ho.neg_one_pow
    rw [h1] at h
    omega

-- ============================================================
-- §5. ВИТРИНЫ: p = 7 (база 3 = 10 mod 7) и p = 13 (база 2)
-- ============================================================

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- `3` — первообразный корень mod 7 (порядок 6 = 7−1; 3^i ≠ 1 при 1 ≤ i < 6).
Замечание: `3 = 10` в `ZMod 7`, т.е. это в точности база циклического числа 1/7. -/
theorem isPrimitiveRoot_seven : IsPrimitiveRoot (3 : ZMod 7) (7 - 1) := by
  rw [show (7 : ℕ) - 1 = 6 by norm_num]
  refine (IsPrimitiveRoot.iff (by norm_num)).mpr ⟨by decide, fun l _ hl6 => ?_⟩
  interval_cases l <;> decide

/-- `10 = 3` в `ZMod 7` — база первообразного корня совпадает с базой
циклического числа `C = 142857` из `rotate_shift.lean`. -/
theorem isPrimitiveRoot_ten_seven : IsPrimitiveRoot (10 : ZMod 7) (7 - 1) := by
  rw [show (10 : ZMod 7) = 3 by decide]
  exact isPrimitiveRoot_seven

/-- ВИТРИНА p = 7, m = 1: `dlog(1) = 0`. -/
theorem dlog_seven_1 : dlog (3 : ZMod 7) isPrimitiveRoot_seven 1 = 0 :=
  (dlog_eq_iff isPrimitiveRoot_seven one_ne_zero 0).mpr ⟨by norm_num, by decide⟩

/-- ВИТРИНА p = 7, m = 2: `dlog(2) = 2` (3² = 9 ≡ 2). -/
theorem dlog_seven_2 : dlog (3 : ZMod 7) isPrimitiveRoot_seven 2 = 2 :=
  (dlog_eq_iff isPrimitiveRoot_seven (by decide) 2).mpr ⟨by norm_num, by decide⟩

/-- ВИТРИНА p = 7, m = 3: `dlog(3) = 1`. -/
theorem dlog_seven_3 : dlog (3 : ZMod 7) isPrimitiveRoot_seven 3 = 1 :=
  (dlog_eq_iff isPrimitiveRoot_seven (by decide) 1).mpr ⟨by norm_num, by decide⟩

/-- ВИТРИНА p = 7, m = 4: `dlog(4) = 4` (3⁴ = 81 ≡ 4). -/
theorem dlog_seven_4 : dlog (3 : ZMod 7) isPrimitiveRoot_seven 4 = 4 :=
  (dlog_eq_iff isPrimitiveRoot_seven (by decide) 4).mpr ⟨by norm_num, by decide⟩

/-- ВИТРИНА p = 7, m = 5: `dlog(5) = 5` (3⁵ = 243 ≡ 5). -/
theorem dlog_seven_5 : dlog (3 : ZMod 7) isPrimitiveRoot_seven 5 = 5 :=
  (dlog_eq_iff isPrimitiveRoot_seven (by decide) 5).mpr ⟨by norm_num, by decide⟩

/-- ВИТРИНА p = 7, m = 6: `dlog(6) = 3` (3³ = 27 ≡ 6 = −1). -/
theorem dlog_seven_6 : dlog (3 : ZMod 7) isPrimitiveRoot_seven 6 = 3 :=
  (dlog_eq_iff isPrimitiveRoot_seven (by decide) 3).mpr ⟨by norm_num, by decide⟩

/-- ТАБЛИЦА p = 7 (база 3 = 10): `dlog(m)` для m = 1..6 есть `[0, 2, 1, 4, 5, 3]`
(потому что 10^j mod 7 = 1, 3, 2, 6, 4, 5 при j = 0..5 — та самая таблица
«бегущей единицы» циклического числа 142857). -/
theorem dlog_seven_table :
    [dlog (3 : ZMod 7) isPrimitiveRoot_seven 1, dlog (3 : ZMod 7) isPrimitiveRoot_seven 2,
     dlog (3 : ZMod 7) isPrimitiveRoot_seven 3, dlog (3 : ZMod 7) isPrimitiveRoot_seven 4,
     dlog (3 : ZMod 7) isPrimitiveRoot_seven 5, dlog (3 : ZMod 7) isPrimitiveRoot_seven 6]
      = [0, 2, 1, 4, 5, 3] := by
  rw [dlog_seven_1, dlog_seven_2, dlog_seven_3, dlog_seven_4, dlog_seven_5, dlog_seven_6]

/-- ВИТРИНА основного тождества `dlog_pow`: `dlog(b^9) = 9 mod 6 = 3` (b = 3). -/
theorem dlog_pow_seven : dlog (3 : ZMod 7) isPrimitiveRoot_seven ((3 : ZMod 7) ^ 9) = 3 := by
  have h := dlog_pow isPrimitiveRoot_seven 9
  norm_num at h
  exact h

/-- ВИТРИНА `dlog(−1) = (p−1)/2` при p = 7: `dlog(6) = 3 = 6/2` —
в обозначениях плана §78: `dlog(p−1) = T/2` (T = 6). -/
theorem dlog_seven_neg_one : dlog (3 : ZMod 7) isPrimitiveRoot_seven (-1) = 3 := by
  have h := dlog_neg_one isPrimitiveRoot_seven (by norm_num)
  norm_num at h
  exact h

/-- ТАБЛИЦА ЗНАКОВ χ при p = 7: `χ(m) = (−1)^{dlog m}` для m = 1..6 даёт
`[1, 1, −1, 1, −1, −1]` (квадратичные вычеты 1, 2, 4 — плюс; 3, 5, 6 — минус). -/
theorem chi_seven_table :
    [quadraticChar (ZMod 7) 1, quadraticChar (ZMod 7) 2, quadraticChar (ZMod 7) 3,
     quadraticChar (ZMod 7) 4, quadraticChar (ZMod 7) 5, quadraticChar (ZMod 7) 6]
      = [1, 1, -1, 1, -1, -1] := by
  have h1 := quadraticChar_eq_neg_one_pow_dlog isPrimitiveRoot_seven (by norm_num)
    (by decide : (1 : ZMod 7) ≠ 0)
  have h2 := quadraticChar_eq_neg_one_pow_dlog isPrimitiveRoot_seven (by norm_num)
    (by decide : (2 : ZMod 7) ≠ 0)
  have h3 := quadraticChar_eq_neg_one_pow_dlog isPrimitiveRoot_seven (by norm_num)
    (by decide : (3 : ZMod 7) ≠ 0)
  have h4 := quadraticChar_eq_neg_one_pow_dlog isPrimitiveRoot_seven (by norm_num)
    (by decide : (4 : ZMod 7) ≠ 0)
  have h5 := quadraticChar_eq_neg_one_pow_dlog isPrimitiveRoot_seven (by norm_num)
    (by decide : (5 : ZMod 7) ≠ 0)
  have h6 := quadraticChar_eq_neg_one_pow_dlog isPrimitiveRoot_seven (by norm_num)
    (by decide : (6 : ZMod 7) ≠ 0)
  rw [h1, h2, h3, h4, h5, h6, dlog_seven_1, dlog_seven_2, dlog_seven_3, dlog_seven_4,
    dlog_seven_5, dlog_seven_6]
  decide

/-- `2` — первообразный корень mod 13 (порядок 12 = 13−1; 2^i ≠ 1 при 1 ≤ i < 12). -/
theorem isPrimitiveRoot_thirteen : IsPrimitiveRoot (2 : ZMod 13) (13 - 1) := by
  rw [show (13 : ℕ) - 1 = 12 by norm_num]
  refine (IsPrimitiveRoot.iff (by norm_num)).mpr ⟨by decide, fun l _ hl12 => ?_⟩
  interval_cases l <;> decide

/-- ВИТРИНА p = 13, база 2: `dlog(m)` для m = 1..12 — таблица
`[0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6]` (цикл 2^j mod 13). -/
theorem dlog_thirteen_table :
    [dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 1, dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 2,
     dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 3, dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 4,
     dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 5, dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 6,
     dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 7, dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 8,
     dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 9, dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 10,
     dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 11,
     dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 12]
      = [0, 1, 4, 2, 9, 5, 11, 3, 8, 10, 7, 6] := by
  have e1 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 1 = 0 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen one_ne_zero 0).mpr ⟨by norm_num, by decide⟩
  have e2 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 2 = 1 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 1).mpr ⟨by norm_num, by decide⟩
  have e3 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 3 = 4 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 4).mpr ⟨by norm_num, by decide⟩
  have e4 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 4 = 2 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 2).mpr ⟨by norm_num, by decide⟩
  have e5 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 5 = 9 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 9).mpr ⟨by norm_num, by decide⟩
  have e6 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 6 = 5 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 5).mpr ⟨by norm_num, by decide⟩
  have e7 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 7 = 11 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 11).mpr ⟨by norm_num, by decide⟩
  have e8 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 8 = 3 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 3).mpr ⟨by norm_num, by decide⟩
  have e9 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 9 = 8 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 8).mpr ⟨by norm_num, by decide⟩
  have e10 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 10 = 10 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 10).mpr ⟨by norm_num, by decide⟩
  have e11 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 11 = 7 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 7).mpr ⟨by norm_num, by decide⟩
  have e12 : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen 12 = 6 :=
    (dlog_eq_iff isPrimitiveRoot_thirteen (by decide) 6).mpr ⟨by norm_num, by decide⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

/-- ВИТРИНА p = 13: `dlog(−1) = 6 = (13−1)/2`. -/
theorem dlog_thirteen_neg_one : dlog (2 : ZMod 13) isPrimitiveRoot_thirteen (-1) = 6 := by
  have h := dlog_neg_one isPrimitiveRoot_thirteen (by norm_num)
  norm_num at h
  exact h

/-- ВИТРИНА p = 13: `dlog(b^17) = 17 mod 12 = 5`. -/
theorem dlog_pow_thirteen :
    dlog (2 : ZMod 13) isPrimitiveRoot_thirteen ((2 : ZMod 13) ^ 17) = 5 := by
  have h := dlog_pow isPrimitiveRoot_thirteen 17
  norm_num at h
  exact h

-- ============================================================
-- §6. МОСТ К rotate_shift.lean: C·m = L_{dlog(m)}(C)
-- ============================================================
-- Циклическое число C = 142857 = (10^6 − 1)/7; умножение на k (1 ≤ k ≤ 6) есть
-- циклический сдвиг цифр. В rotate_shift.lean доказано
--     cycle_iter_table : (rot 6)^[s] 142857 = 142857 · (10^s mod 7),
-- т.е. s-кратный сдвиг влево = умножение на 10^s mod 7. Комбинируя с тем, что
-- dlog по базе 10 (≡ 3 mod 7) даёт 10^{dlog k} = k, получаем
--     C·k = L_{dlog(k)}(C),  где L_s := (rot 6)^[s],  C := 142857.

/-- МОСТ: умножение циклического числа `142857` на `k` (1 ≤ k ≤ 6) равно
циклическому сдвигу его цифр на `dlog(k)` позиций (dlog по базе 10 в ZMod 7,
первообразный корень 10 ≡ 3). Иначе: `C·m = L_{dlog(m)}(C)`. -/
theorem bridge_cyclic_seven (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (RotateShift.rot 6)^[dlog (10 : ZMod 7) isPrimitiveRoot_ten_seven (k : ZMod 7)]
        142857
      = 142857 * k := by
  have hkpos : (k : ZMod 7) ≠ 0 := by
    intro h
    have hdvd : 7 ∣ k := (ZMod.natCast_eq_zero_iff k 7).mp h
    omega
  have hdl : (10 : ZMod 7) ^ dlog (10 : ZMod 7) isPrimitiveRoot_ten_seven (k : ZMod 7)
      = (k : ZMod 7) := dlog_spec isPrimitiveRoot_ten_seven hkpos
  have hlt : dlog (10 : ZMod 7) isPrimitiveRoot_ten_seven (k : ZMod 7) ≤ 5 := by
    have := dlog_lt isPrimitiveRoot_ten_seven hkpos
    omega
  rw [RotateShift.cycle_iter_table _ hlt]
  congr 1
  have hcast : ((10 ^ dlog (10 : ZMod 7) isPrimitiveRoot_ten_seven (k : ZMod 7) : ℕ) : ZMod 7)
      = (k : ZMod 7) := by
    rw [Nat.cast_pow]
    exact hdl
  have hmod : (10 ^ dlog (10 : ZMod 7) isPrimitiveRoot_ten_seven (k : ZMod 7)) % 7 = k % 7 :=
    (ZMod.natCast_eq_natCast_iff' _ _ 7).mp hcast
  have hk7 : k % 7 = k := Nat.mod_eq_of_lt (by omega)
  omega

/-- Числовая иллюстрация моста при k = 2: `dlog(2) = 2`, значит
`C·2 = L_2(C) = rot⁴… через два поворота` = 285714. -/
theorem bridge_seven_two :
    (RotateShift.rot 6)^[dlog (10 : ZMod 7) isPrimitiveRoot_ten_seven ((2 : ℕ) : ZMod 7)]
        142857 = 285714 := by
  rw [bridge_cyclic_seven 2 (by norm_num) (by norm_num)]

/-- Числовая иллюстрация моста при k = 6: `dlog(6) = 3` (= T/2), значит
`C·6 = L_3(C)` = 857142. -/
theorem bridge_seven_six :
    (RotateShift.rot 6)^[dlog (10 : ZMod 7) isPrimitiveRoot_ten_seven ((6 : ℕ) : ZMod 7)]
        142857 = 857142 := by
  rw [bridge_cyclic_seven 6 (by norm_num) (by norm_num)]

-- ============================================================
-- §7. ГРАНИЦЫ ЗАКРЫТОГО / TODO
-- ============================================================
-- Machine-checked здесь:
--   * существование, единственность и модулярные свойства dlog (§1–§2);
--   * b^{(p−1)/2} = −1, dlog(−1) = (p−1)/2 (§3);
--   * χ-тождество χ(m) = (−1)^{dlog m} и его лежандрова форма, чётность dlog
--     на квадратичных вычетах (§4);
--   * витрины p = 7, 13 (таблицы dlog, знаковая таблица χ) (§5);
--   * мост «C·k = сдвиг на dlog(k)» к rotate_shift.lean (§6).
--
-- Честный TODO (вне этого файла):
--   1) ПРОИЗВОЛЬНАЯ БАЗА b = 10 mod p: здесь dlog работает для любого
--      первообразного корня; для базы 10 нужна гипотеза ord_p(10) = p−1
--      (полные рептенды). Общий мост при ord_p(10) = T < p−1 требует
--      dlog по подгруппе ⟨10⟩ (индекс), это отдельный слой.
--   2) ЦИФРОВОЙ СЛОЙ rotate_shift (toDigits/List.rotate) — не входит;
--      здесь мост использует готовую числовую лемму cycle_iter_table.
--   3) Алгоритмическая сложность/вычисление dlog (DLP) — вне Lean; dlog
--      определён через Nat.find (невычислимо), витрины доказаны проверками.
-- ============================================================

end DlogTable
