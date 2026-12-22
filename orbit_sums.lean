/-
# orbit_sums.lean — ОРБИТАЛЬНЫЕ СУММЫ S_j И 9-ЗАМКНУТОСТЬ НАБОРОВ ЦИФР
(план LEANIFY §33–34, агент A7 «ORBITS-SYM»)

**Численные основания:** `ath/research/k_orbits_research.md` §4.2 (орбитальные
суммы: 166 проверок, 0 нарушений) и §4.1 (наборы цифр орбит: 71 проверка,
0 нарушений); артефакты — `ath/research/k_orbits.py`,
`ath/research/k_orbits_results.txt`.

## Постановка

p — простое, b — база (gcd(b, p) = 1), T = ord_p(b) = orderOf (b : ZMod p),
k = (p−1)/T, g — примитивный корень mod p, ⟨b⟩ = ⟨g^k⟩,

    O_j = g^j·⟨b⟩   (j = 0, …, k−1) — K-орбиты (классы циклических сдвигов
                     периода дроби n/p, теорема B: `orbit_classes.lean`),
    S_j = Σ_{n ∈ O_j} n   (сумма числителей орбиты).

## §33 (орбитальные суммы)

* `coset_sum_total`: Σ_{j<k} S_j = p(p−1)/2 — орбиты разбивают {1, …, p−1};
  сводится к биекции (j, s) ↦ g^j·b^s пары индексов ↦ единицы (ZMod p)ˣ
  (мощность k·T = p−1, инъективность — индексная арифметика `ko_gpow_mem_zpowers_iff`);
* `orb_digit_sum_mul`: p·Σ_{i<T} d_i(n/p) = (b−1)·Σ_{i<T} r_i(n/p) — телескоп
  длинного деления по орбите n (обобщение главной теоремы `sum_digits_orbits.lean`
  с числителя 1 на любое n; цикл r_T = r_0 — из b^T ≡ 1);
* следствия для базы b: (b−1)·S_j = p·(сумма цифр периода любого n ∈ O_j),
  т.е. Σ d_i = (b−1)·S_j/p и p ∣ (b−1)·S_j; при b = 10: Σ d_i = 9·S_j/p,
  p ∣ 9·S_j;
* `orbit_digit_total`: сумма цифр по всей орбите равна T·(b−1)·S_j/p
  (все T числителей дают один и тот же период с точностью до сдвига).

## §34 (9-замкнутость)

* `digits` — мультимножество цифр периода n/p; `orbDigits` — мультимножество
  цифр орбиты (объединение периодов всех её числителей);
* T чётно: каждая орбита 9-замкнута — `digits_map_compl_self`
  (мультимножество цифр периода замкнуто относительно d ↦ 9−d: цифровая
  форма Миди-сдвига d_{i+T/2} = 9−d_i) и `orbDigits_nine_closed`
  для орбиты (объединение инвариантных мультимножеств);
* T нечётно: O_{j+k/2} — 9-комплемент O_j — `orbDigits_compl`
  (отражение n ↦ p−n переводит мультимножество цифр орбиты в комплемент)
  и `compl_mem_coset_odd` (единичный уровень: n ∈ O_j ⟹ p−n ∈ O_{j+k/2},
  δ = k/2 по `k_delta_rule.lean`).

Запрещённые конструкции (sorry/axiom/admit/native_decide/unsafe) не
используются. Определения и леммы переиспользуются из `orbit_symmetry.lean`
(os_rn/os_dn/os_digit_comp/…), `orbit_classes.lean` (oc_orbit, oc_shift_multi,
oc_card_orbit, oc_in_orbit, …), `k_delta_rule.lean` (kd_coset, …),
`k_orbits.lean` (ko_gpow_mem_zpowers_iff).
-/

import Mathlib
import orbit_symmetry
import orbit_classes
import k_delta_rule
import k_orbits
import sum_digits_orbits

open Finset OrbitSymmetry OrbitClasses

open scoped BigOperators

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace OrbitSums

-- ============================================================
-- §0. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Канонический числитель-представитель единицы u ∈ (ZMod p)ˣ: значение
val(u) ∈ [0, p); для u ≠ 0 это номер дроби val(u)/p. -/
def unitVal {p : ℕ} (u : (ZMod p)ˣ) : ℕ := ((u : ZMod p)).val

/-- Числитель-представитель класса γ^j: val((γ^j : ZMod p)). -/
def repVal {p : ℕ} (γ : (ZMod p)ˣ) (j : ℕ) : ℕ := unitVal (γ ^ j)

/-- S_j — сумма числителей орбиты O_j = γ^j·⟨β⟩, прочитанная через остатки
длинного деления: Σ_{s<T} r_s(n/p) = Σ_{s<T} (n·b^s mod p), где
n = repVal γ j, b = unitVal β. -/
def cosetSum {p : ℕ} (γ β : (ZMod p)ˣ) (j T : ℕ) : ℕ :=
  ∑ s ∈ Finset.range T, os_rn p (unitVal β) (repVal γ j) s

/-- S орбиты числителя n на натуральном уровне: Σ_{s<T} (n·b^s mod p). -/
def orbSum (p b n T : ℕ) : ℕ := ∑ s ∈ Finset.range T, os_rn p b n s

/-- Мультимножество цифр периода дроби n/p в базе b (длина периода T):
{d_i(n/p) : i < T}. -/
def digits (p b n T : ℕ) : Multiset ℕ := (Multiset.range T).map (os_dn p b n)

/-- Мультимножество цифр орбиты: объединение (с кратностями) цифр периодов
всех числителей орбиты n под ×b. -/
def orbDigits (p b n T : ℕ) : Multiset ℕ :=
  ∑ m ∈ oc_orbit p b n T, digits p b m T

-- ============================================================
-- §1. ЕДИНИЦЫ ↔ ЧИСЛИТЕЛИ: КАСТЫ И ИНЪЕКТИВНОСТЬ ПАР
-- ============================================================

/-- Каст числителя единицы: (unitVal u : ZMod p) = u. -/
lemma cast_unitVal {p : ℕ} [NeZero p] (u : (ZMod p)ˣ) :
    ((unitVal u : ℕ) : ZMod p) = (u : ZMod p) :=
  ZMod.natCast_zmod_val (u : ZMod p)

/-- Каст числителя класса: (repVal γ j : ZMod p) = γ^j. -/
lemma cast_repVal {p : ℕ} [NeZero p] (γ : (ZMod p)ˣ) (j : ℕ) :
    ((repVal γ j : ℕ) : ZMod p) = (γ : ZMod p) ^ j := by
  unfold repVal unitVal
  rw [ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]

/-- Равенство степеней при показателях меньше порядка: x^a = x^b, a, b < T,
orderOf x = T ⟹ a = b. -/
lemma pow_eq_of_lt_of_lt {G : Type*} [Group G] {x : G} {T a b : ℕ}
    (hT : orderOf x = T) (ha : a < T) (hb : b < T) (h : x ^ a = x ^ b) : a = b := by
  have hmod : a % orderOf x = b % orderOf x := pow_inj_mod.mp h
  rwa [hT, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- ИНЪЕКТИВНОСТЬ ПАР (j₁ ≤ j₂): если γ^j₁·β^s₁ = γ^j₂·β^s₂, j₁, j₂ < k,
s₁, s₂ < T, orderOf γ = k·T, ⟨β⟩ = ⟨γ^k⟩, orderOf β = T, то j₁ = j₂ и s₁ = s₂.
Доказательство: сокращаем γ^j₁, умножаем на β^{T−s₂} — получаем
γ^e = β^{s₁+(T−s₂)} при e = j₂−j₁; значит γ^e ∈ ⟨β⟩ = ⟨γ^k⟩ и k ∣ e, что
невозможно при 0 < e < k (индексная лемма `ko_gpow_mem_zpowers_iff`). -/
theorem coset_pair_inj_le {p : ℕ} [Fact p.Prime] {γ β : (ZMod p)ˣ} {k T : ℕ}
    (hk : 0 < k) (hγ : orderOf γ = k * T)
    (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)) (hβT : orderOf β = T)
    {j₁ j₂ s₁ s₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hs₁ : s₁ < T) (hs₂ : s₂ < T)
    (hle : j₁ ≤ j₂) (h : γ ^ j₁ * β ^ s₁ = γ ^ j₂ * β ^ s₂) :
    j₁ = j₂ ∧ s₁ = s₂ := by
  have hβTpow : β ^ T = 1 := by rw [← hβT]; exact pow_orderOf_eq_one β
  rcases eq_or_lt_of_le hle with heq | hlt
  · subst heq
    have hs : s₁ = s₂ :=
      pow_eq_of_lt_of_lt hβT hs₁ hs₂ (mul_left_cancel h)
    exact ⟨rfl, hs⟩
  · exfalso
    obtain ⟨e, he⟩ : ∃ e, j₂ = j₁ + e := ⟨j₂ - j₁, by omega⟩
    have h' : γ ^ j₁ * β ^ s₁ = (γ ^ j₁ * γ ^ e) * β ^ s₂ := by
      rw [he, pow_add] at h
      exact h
    have h1 : β ^ s₁ = γ ^ e * β ^ s₂ := by
      have h2 : γ ^ j₁ * β ^ s₁ = γ ^ j₁ * (γ ^ e * β ^ s₂) := by
        rw [← mul_assoc]
        exact h'
      exact mul_left_cancel h2
    have h4 : γ ^ e = β ^ (s₁ + (T - s₂)) := by
      calc γ ^ e = γ ^ e * 1 := by rw [mul_one]
        _ = γ ^ e * β ^ T := by rw [hβTpow]
        _ = γ ^ e * (β ^ s₂ * β ^ (T - s₂)) := by
              congr 1
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hs₂)]
        _ = (γ ^ e * β ^ s₂) * β ^ (T - s₂) := by rw [mul_assoc]
        _ = β ^ s₁ * β ^ (T - s₂) := by rw [← h1]
        _ = β ^ (s₁ + (T - s₂)) := by rw [pow_add]
    have hmem : γ ^ e ∈ Subgroup.zpowers β :=
      Subgroup.mem_zpowers_iff.mpr
        ⟨(((s₁ + (T - s₂)) : ℕ) : ℤ), by rw [zpow_natCast]; exact h4.symm⟩
    have hdvd : k ∣ e := (KOrbits.ko_gpow_mem_zpowers_iff hk hγ hzp hβT).mp hmem
    have hlt' : e < k := by omega
    have hzero : e = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
    omega

/-- ИНЪЕКТИВНОСТЬ ПАР (общая форма). -/
theorem coset_pair_inj {p : ℕ} [Fact p.Prime] {γ β : (ZMod p)ˣ} {k T : ℕ}
    (hk : 0 < k) (hγ : orderOf γ = k * T)
    (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)) (hβT : orderOf β = T)
    {j₁ j₂ s₁ s₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hs₁ : s₁ < T) (hs₂ : s₂ < T)
    (h : γ ^ j₁ * β ^ s₁ = γ ^ j₂ * β ^ s₂) : j₁ = j₂ ∧ s₁ = s₂ := by
  rcases le_total j₁ j₂ with hle | hle
  · exact coset_pair_inj_le hk hγ hzp hβT hj₁ hj₂ hs₁ hs₂ hle h
  · obtain ⟨h1, h2⟩ :=
      coset_pair_inj_le hk hγ hzp hβT hj₂ hj₁ hs₂ hs₁ hle h.symm
    exact ⟨h1.symm, h2.symm⟩

-- ============================================================
-- §2. ГЛАВНАЯ ТЕОРЕМА §33: Σ_j S_j = p(p−1)/2
-- ============================================================

/-- Сумма по отрезку: Σ_{m ∈ [1, p−1]} m = p(p−1)/2. -/
lemma sum_Icc_one (p : ℕ) (hp : 1 ≤ p) :
    (∑ m ∈ Finset.Icc 1 (p - 1), m) = p * (p - 1) / 2 := by
  have hIcc : Finset.Icc 1 (p - 1) = (Finset.range (p - 1)).image (fun i => i + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (g := fun i => i + 1) (f := fun m => m)
    (by intro a _ c _ h; exact Nat.add_right_cancel h)]
  have hshift : (∑ i ∈ Finset.range (p - 1), (i + 1)) = ∑ k ∈ Finset.range p, k := by
    have hs := Finset.sum_range_succ' (fun k : ℕ => k) (p - 1)
    rw [Nat.sub_add_cancel hp] at hs
    simpa using hs.symm
  rw [hshift, Finset.sum_range_id]

/-- ***§33, главное тождество орбитальных сумм:*** сумма S_j = cosetSum γ β j T
по всем k орбитам равна p(p−1)/2. Сводится к биекции пар индексов
(j, s) ↦ γ^j·β^s на единицы (ZMod p)ˣ: мощность k·T = p−1 и инъективность
(`coset_pair_inj`); множество числителей — это в точности [1, p−1]. -/
theorem coset_sum_total {p : ℕ} [Fact p.Prime] {γ β : (ZMod p)ˣ} {k T : ℕ}
    (hk : 0 < k) (hkT : k * T = p - 1) (hγ : orderOf γ = k * T)
    (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)) (hβT : orderOf β = T) :
    (∑ j ∈ Finset.range k, cosetSum γ β j T) = p * (p - 1) / 2 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hinj : Set.InjOn (fun q : ℕ × ℕ => os_rn p (unitVal β) (repVal γ q.1) q.2)
      ↑((Finset.range k) ×ˢ (Finset.range T)) := by
    intro q hq r hr h
    obtain ⟨j₁, s₁⟩ := q
    obtain ⟨j₂, s₂⟩ := r
    have hq' : j₁ < k ∧ s₁ < T := by
      have h₁ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      exact ⟨Finset.mem_range.mp h₁.1, Finset.mem_range.mp h₁.2⟩
    have hr' : j₂ < k ∧ s₂ < T := by
      have h₂ := Finset.mem_product.mp (Finset.mem_coe.mp hr)
      exact ⟨Finset.mem_range.mp h₂.1, Finset.mem_range.mp h₂.2⟩
    have hmod : (repVal γ j₁ * unitVal β ^ s₁) % p
        = (repVal γ j₂ * unitVal β ^ s₂) % p := h
    have hcast : ((repVal γ j₁ * unitVal β ^ s₁ : ℕ) : ZMod p)
        = ((repVal γ j₂ * unitVal β ^ s₂ : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
    have hEl : (γ : ZMod p) ^ j₁ * (β : ZMod p) ^ s₁
        = (γ : ZMod p) ^ j₂ * (β : ZMod p) ^ s₂ := by
      simpa [Nat.cast_mul, Nat.cast_pow, cast_repVal, cast_unitVal] using hcast
    have hUnits : γ ^ j₁ * β ^ s₁ = γ ^ j₂ * β ^ s₂ :=
      Units.ext (by simpa [Units.val_pow_eq_pow_val] using hEl)
    obtain ⟨hjj, hss⟩ :=
      coset_pair_inj hk hγ hzp hβT hq'.1 hr'.1 hq'.2 hr'.2 hUnits
    simp [hjj, hss]
  have hcard_s : ((Finset.range k) ×ˢ (Finset.range T)).card = p - 1 := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, hkT]
  have hsub : ((Finset.range k) ×ˢ (Finset.range T)).image
        (fun q : ℕ × ℕ => os_rn p (unitVal β) (repVal γ q.1) q.2) ⊆
      Finset.Icc 1 (p - 1) := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨q, -, rfl⟩ := hm
    have hpos : 0 < os_rn p (unitVal β) (repVal γ q.1) q.2 :=
      Nat.pos_of_ne_zero (os_rn_ne_zero p (unitVal β) (repVal γ q.1)
        (ZMod.val_coe_unit_coprime β) (ZMod.val_coe_unit_coprime (γ ^ q.1)) q.2)
    have hlt : os_rn p (unitVal β) (repVal γ q.1) q.2 < p :=
      os_rn_lt p (unitVal β) (repVal γ q.1) q.2 (Fact.out : p.Prime).pos
    rw [Finset.mem_Icc]
    omega
  have hcard_img : (((Finset.range k) ×ˢ (Finset.range T)).image
      (fun q : ℕ × ℕ => os_rn p (unitVal β) (repVal γ q.1) q.2)).card = p - 1 := by
    rw [Finset.card_image_of_injOn hinj, hcard_s]
  have hcard_Icc : (Finset.Icc 1 (p - 1)).card = p - 1 := by
    rw [Nat.card_Icc]
    omega
  have himg : ((Finset.range k) ×ˢ (Finset.range T)).image
      (fun q : ℕ × ℕ => os_rn p (unitVal β) (repVal γ q.1) q.2) =
      Finset.Icc 1 (p - 1) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_Icc, hcard_img])
  calc (∑ j ∈ Finset.range k, cosetSum γ β j T)
      = ∑ q ∈ (Finset.range k) ×ˢ (Finset.range T),
          os_rn p (unitVal β) (repVal γ q.1) q.2 :=
        (Finset.sum_product' (Finset.range k) (Finset.range T)
          (fun j t => os_rn p (unitVal β) (repVal γ j) t)).symm
    _ = ∑ m ∈ ((Finset.range k) ×ˢ (Finset.range T)).image
          (fun q : ℕ × ℕ => os_rn p (unitVal β) (repVal γ q.1) q.2), m :=
        (Finset.sum_image (s := (Finset.range k) ×ˢ (Finset.range T))
          (g := fun q : ℕ × ℕ => os_rn p (unitVal β) (repVal γ q.1) q.2)
          (f := fun m : ℕ => m) hinj).symm
    _ = ∑ m ∈ Finset.Icc 1 (p - 1), m := by rw [himg]
    _ = p * (p - 1) / 2 := sum_Icc_one p hp1

-- ============================================================
-- §3. §33: ЦИФРОВАЯ СУММА ОРБИТЫ: p·Σd = (b−1)·S
-- ============================================================

/-- Шаг длинного деления для числителя n: b·r_i(n) = p·d_i(n) + r_{i+1}(n),
где r_{i+1}(n) = (b·r_i(n)) mod p. -/
lemma os_rn_step (p b n i : ℕ) :
    b * os_rn p b n i = p * os_dn p b n i + os_rn p b n (i + 1) := by
  have hrest : (b * os_rn p b n i) % p = os_rn p b n (i + 1) := by
    simpa only [os_rn, oc_r] using oc_rest_step p b n i
  unfold os_dn
  rw [← hrest]
  exact (Nat.div_add_mod (b * os_rn p b n i) p).symm

/-- Цикличность остатков: если (b : ZMod p)^T = 1 и n < p, то r_T(n) = r_0(n)
(длинное деление возвращается к началу: n·b^T ≡ n (mod p), n ∈ [0, p)). -/
lemma os_rn_cycle_of_pow_one {p b n T : ℕ} (hp : 0 < p) (hnlt : n < p)
    (hbT : (b : ZMod p) ^ T = 1) : os_rn p b n T = os_rn p b n 0 := by
  have h0 : os_rn p b n 0 = n := by
    unfold os_rn
    rw [pow_zero, mul_one, Nat.mod_eq_of_lt hnlt]
  rw [h0]
  refine os_zmod_inj_lt (p := p) (os_rn_lt p b n T hp) hnlt ?_
  rw [os_rn_zmod, hbT, mul_one]

/-- Сдвиг суммы остатков по циклу: Σ_{i<T} r_{i+1}(n) = Σ_{i<T} r_i(n)
при r_T(n) = r_0(n). -/
lemma orb_sum_shift {p b n T : ℕ} (hcycle : os_rn p b n T = os_rn p b n 0) :
    (∑ i ∈ Finset.range T, os_rn p b n (i + 1)) = ∑ i ∈ Finset.range T, os_rn p b n i :=
  SumDigitsOrbits.sum_range_shift_of_eq (f := fun i => os_rn p b n i) hcycle

/-- ***§33 (телескоп по орбите):*** для любого числителя n с циклом r_T = r_0
    p · Σ_{i<T} d_i(n/p) = (b−1) · Σ_{i<T} r_i(n/p) = (b−1) · S(n),
т.е. сумма цифр периода, умноженная на p, равна (b−1), умноженному на сумму
числителей орбиты S(n) = orbSum p b n T. Обобщение главной теоремы
`SumDigitsOrbits.dig_sum_mul` с числителя 1 на произвольное n. -/
theorem orb_digit_sum_mul {p b n T : ℕ} (hcycle : os_rn p b n T = os_rn p b n 0) :
    p * (∑ i ∈ Finset.range T, os_dn p b n i) = (b - 1) * orbSum p b n T := by
  have hshift := orb_sum_shift hcycle
  have hmain : b * (∑ i ∈ Finset.range T, os_rn p b n i)
      = p * (∑ i ∈ Finset.range T, os_dn p b n i)
        + ∑ i ∈ Finset.range T, os_rn p b n i := by
    calc b * (∑ i ∈ Finset.range T, os_rn p b n i)
        = ∑ i ∈ Finset.range T, b * os_rn p b n i :=
          Finset.mul_sum (Finset.range T) (os_rn p b n) b
      _ = ∑ i ∈ Finset.range T, (p * os_dn p b n i + os_rn p b n (i + 1)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact os_rn_step p b n i
      _ = (∑ i ∈ Finset.range T, p * os_dn p b n i)
            + ∑ i ∈ Finset.range T, os_rn p b n (i + 1) := Finset.sum_add_distrib
      _ = p * (∑ i ∈ Finset.range T, os_dn p b n i)
            + ∑ i ∈ Finset.range T, os_rn p b n (i + 1) := by
          rw [Finset.mul_sum]
      _ = p * (∑ i ∈ Finset.range T, os_dn p b n i)
            + ∑ i ∈ Finset.range T, os_rn p b n i := by rw [hshift]
  have hsub : b * (∑ i ∈ Finset.range T, os_rn p b n i)
      - (∑ i ∈ Finset.range T, os_rn p b n i)
      = p * (∑ i ∈ Finset.range T, os_dn p b n i) := by omega
  rw [Nat.sub_mul, one_mul]
  exact hsub.symm

/-- §33 при b = 10 (форма без деления): p · Σd = 9 · S(n). -/
theorem orb_digit_sum_ten {p n T : ℕ} (hcycle : os_rn p 10 n T = os_rn p 10 n 0) :
    p * (∑ i ∈ Finset.range T, os_dn p 10 n i) = 9 * orbSum p 10 n T := by
  have h := orb_digit_sum_mul (p := p) (b := 10) (n := n) (T := T) hcycle
  simpa using h

/-- §33 при b = 10 (деленная форма): Σd = 9·S(n)/p — «сумма цифр орбиты
равна 9·S_j/p» для представителя n орбиты. -/
theorem orb_digit_sum_ten_div {p n T : ℕ} (hp : 0 < p)
    (hcycle : os_rn p 10 n T = os_rn p 10 n 0) :
    (∑ i ∈ Finset.range T, os_dn p 10 n i) = 9 * orbSum p 10 n T / p := by
  have h := orb_digit_sum_ten hcycle
  rw [← h]
  exact (Nat.mul_div_right (∑ i ∈ Finset.range T, os_dn p 10 n i) (m := p) hp).symm

/-- §33 при b = 10: p ∣ 9·S(n) — «p делит 9·S_j». -/
theorem nine_mul_orbSum_dvd {p n T : ℕ} (hcycle : os_rn p 10 n T = os_rn p 10 n 0) :
    p ∣ 9 * orbSum p 10 n T :=
  ⟨∑ i ∈ Finset.range T, os_dn p 10 n i, (orb_digit_sum_ten hcycle).symm⟩

/-- Цикл ×10: (10 : ZMod p)^T = 1, n < p ⟹ r_T(n) = r_0(n). -/
lemma os_rn_cycle_ten {p n T : ℕ} (hp : 0 < p) (hnlt : n < p)
    (hT : orderOf (10 : ZMod p) = T) : os_rn p 10 n T = os_rn p 10 n 0 :=
  os_rn_cycle_of_pow_one hp hnlt (by rw [← hT]; exact pow_orderOf_eq_one (10 : ZMod p))

/-- S(n) = orbSum p b n T есть сумма числителей орбиты: Σ_{m ∈ O(n)} m. -/
theorem orbSum_eq_orbit_sum {p b n T : ℕ} [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hb0 : (b : ZMod p) ≠ 0) (hn0 : (n : ZMod p) ≠ 0) :
    orbSum p b n T = ∑ m ∈ oc_orbit p b n T, m := by
  unfold orbSum oc_orbit
  exact (Finset.sum_image (s := Finset.range T) (g := fun s => oc_r p b n s)
    (f := fun m : ℕ => m) (oc_injOn_orbit p b n hT hb0 hn0)).symm

/-- S(n) — инвариант орбиты: если m лежит в орбите n под ×b (m = n·b^s mod p),
то суммы числителей орбит совпадают (периоды отличаются циклическим сдвигом). -/
theorem orbSum_eq_of_mem_orbit {p b n m T : ℕ} [Fact p.Prime]
    (hT : orderOf (b : ZMod p) = T) (hb0 : (b : ZMod p) ≠ 0) (hn0 : (n : ZMod p) ≠ 0)
    (hm : m ∈ oc_orbit p b n T) : orbSum p b m T = orbSum p b n T := by
  obtain ⟨s, -, rfl⟩ := (oc_mem_orbit_iff p b n m T).mp hm
  have hzn' : ((oc_r p b n s : ℕ) : ZMod p) ≠ 0 :=
    oc_r_zmod_ne_zero p b n s hb0 hn0
  rw [orbSum_eq_orbit_sum (p := p) (b := b) (n := oc_r p b n s) (T := T) hT hb0 hzn',
    orbSum_eq_orbit_sum (p := p) (b := b) (n := n) (T := T) hT hb0 hn0,
    oc_orbit_eq_of_shift p b n s hT hb0 hn0]

/-- Сводная форма §33 в натуральных S_j: Σ_j S_j = p(p−1)/2, где
S_j = orbSum p (unitVal β) (repVal γ j) T читается как сумма числителей
орбиты O_j = γ^j·⟨β⟩. -/
theorem orb_sum_total {p : ℕ} [Fact p.Prime] {γ β : (ZMod p)ˣ} {k T : ℕ}
    (hk : 0 < k) (hkT : k * T = p - 1) (hγ : orderOf γ = k * T)
    (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)) (hβT : orderOf β = T) :
    (∑ j ∈ Finset.range k, orbSum p (unitVal β) (repVal γ j) T) = p * (p - 1) / 2 :=
  coset_sum_total hk hkT hγ hzp hβT

/-- Цикл ×β для представителя n_j = repVal γ j: r_T = r_0
(из orderOf β = T; (unitVal β : ZMod p) = β). -/
lemma coset_cycle {p : ℕ} {γ β : (ZMod p)ˣ} {T j : ℕ} (hβT : orderOf β = T)
    (hp : 0 < p) :
    os_rn p (unitVal β) (repVal γ j) T = os_rn p (unitVal β) (repVal γ j) 0 := by
  haveI : NeZero p := ⟨hp.ne'⟩
  have hbT : ((unitVal β : ℕ) : ZMod p) ^ T = 1 := by
    rw [cast_unitVal]
    have hpow : β ^ T = 1 := by rw [← hβT]; exact pow_orderOf_eq_one β
    have hcoe := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow
    simpa [Units.val_pow_eq_pow_val] using hcoe
  have hnlt : repVal γ j < p := by
    unfold repVal unitVal
    exact ZMod.val_lt ((γ ^ j : (ZMod p)ˣ) : ZMod p)
  exact os_rn_cycle_of_pow_one hp hnlt hbT

/-- ***§33, форма S_j:*** p·(сумма цифр периода представителя O_j)
= (unitVal β − 1)·S_j, где S_j = cosetSum γ β j T. При b = 10 (unitVal β = 10)
это p·L_j = 9·S_j, т.е. L_j = 9·S_j/p и p ∣ 9·S_j. -/
theorem coset_digit_sum {p : ℕ} [Fact p.Prime] {γ β : (ZMod p)ˣ} {T j : ℕ}
    (hβT : orderOf β = T) (hp : 0 < p) :
    p * (∑ i ∈ Finset.range T, os_dn p (unitVal β) (repVal γ j) i)
      = (unitVal β - 1) * cosetSum γ β j T :=
  orb_digit_sum_mul (coset_cycle hβT hp)

/-- ***§33, итог по орбите (b = 10):*** сумма цифр по всем T числителям
орбиты равна T·(9·S/p) — «всего T·9·S_j/p». Все числители орбиты дают один
и тот же период с точностью до циклического сдвига, потому и одно и то же
значение 9·S_j/p. -/
theorem orbit_digit_total {p n T : ℕ} [Fact p.Prime] (hp : 0 < p)
    (hT : orderOf (10 : ZMod p) = T) (hb0 : (10 : ZMod p) ≠ 0)
    (hn0 : (n : ZMod p) ≠ 0) :
    (∑ m ∈ oc_orbit p 10 n T, (∑ i ∈ Finset.range T, os_dn p 10 m i))
      = T * (9 * orbSum p 10 n T / p) := by
  have hbT : (10 : ZMod p) ^ T = 1 := by
    rw [← hT]; exact pow_orderOf_eq_one (10 : ZMod p)
  have hcard : (oc_orbit p 10 n T).card = T := oc_card_orbit p 10 n T hT hb0 hn0
  have hterm : ∀ m ∈ oc_orbit p 10 n T,
      (∑ i ∈ Finset.range T, os_dn p 10 m i) = 9 * orbSum p 10 n T / p := by
    intro m hm
    have hmlt : m < p := by
      obtain ⟨s, -, rfl⟩ := (oc_mem_orbit_iff p 10 n m T).mp hm
      exact os_rn_lt p 10 n s (Fact.out : p.Prime).pos
    have hcyc_m : os_rn p 10 m T = os_rn p 10 m 0 :=
      os_rn_cycle_of_pow_one hp hmlt hbT
    have hS : orbSum p 10 m T = orbSum p 10 n T :=
      orbSum_eq_of_mem_orbit hT hb0 hn0 hm
    rw [orb_digit_sum_ten_div hp hcyc_m, hS]
  calc (∑ m ∈ oc_orbit p 10 n T, (∑ i ∈ Finset.range T, os_dn p 10 m i))
      = ∑ m ∈ oc_orbit p 10 n T, (9 * orbSum p 10 n T / p) :=
        Finset.sum_congr rfl hterm
    _ = (oc_orbit p 10 n T).card * (9 * orbSum p 10 n T / p) :=
        Finset.sum_const_nat (fun _ _ => rfl)
    _ = T * (9 * orbSum p 10 n T / p) := by rw [hcard]

-- ============================================================
-- §4. §34: 9-ЗАМКНУТОСТЬ И КОМПЛЕМЕНТ НАБОРОВ ЦИФР ОРБИТ
-- ============================================================

/-- Цифра меньше базы: d_i ≤ b − 1 (0 < b, 0 < p). -/
lemma os_dn_le {p b n i : ℕ} (hb : 0 < b) (hp : 0 < p) : os_dn p b n i ≤ b - 1 := by
  unfold os_dn
  have hrm : os_rn p b n i < p := os_rn_lt p b n i hp
  have hbr : b * os_rn p b n i < b * p := (Nat.mul_lt_mul_left hb).mpr hrm
  have hdiv : (b * os_rn p b n i) / p < b :=
    os_div_lt_of_lt_mul (p := p) (b := b) hp hb (by simpa [Nat.mul_comm] using hbr)
  omega

/-- Отражение числителя при сдвиге на полуход: если (b : ZMod p)^h = −1,
то (n·b^h) mod p = p − n (1 ≤ n < p). -/
lemma os_rn_mul_pow_eq_p_sub {p b n h : ℕ} [Fact p.Prime]
    (hn1 : 1 ≤ n) (hnp : n < p) (hb : (b : ZMod p) ^ h = -1) :
    os_rn p b n h = p - n := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hsub : (n * b ^ h) % p = p - n := by
    refine os_zmod_inj_lt (p := p) (os_rn_lt p b n h hp0) (by omega) ?_
    show ((os_rn p b n h : ℕ) : ZMod p) = ((p - n : ℕ) : ZMod p)
    rw [os_rn_zmod, hb, mul_neg_one]
    exact (os_zmod_p_sub_eq_neg p n (le_of_lt hnp)).symm
  exact hsub

/-- Миди-сдвиг для числителя n: (b : ZMod p)^h = −1 ⟹ d_{i+h}(n/p) = b−1−d_i(n/p)
(обобщение `os_nine_sym` с числителя 1 на любое n). -/
lemma os_dn_shift_h {p b n h i : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) (hb1 : 0 < b)
    (hn1 : 1 ≤ n) (hnp : n < p) (hb : (b : ZMod p) ^ h = -1) :
    os_dn p b n (i + h) = b - 1 - os_dn p b n i := by
  have hsub : os_rn p b n h = p - n := os_rn_mul_pow_eq_p_sub hn1 hnp hb
  have hsub' : (n * b ^ h) % p = p - n := hsub
  have h1 : os_dn p b n (i + h) = os_dn p b (p - n) i := by
    have hstep := oc_shift_multi p b n h i
    rw [mul_comm (b ^ h) n, hsub'] at hstep
    exact hstep.symm
  rw [h1]
  exact os_dn_comp p b n hcop hb1 hn1 hnp i

/-- Миди-сдвиг по модулю T (для индексов из [0, T)): при T = 2h, h > 0,
orderOf b = T, d_{(i+h) mod T}(n/p) = b−1−d_i(n/p) для всех i. -/
lemma os_dn_compl_shift_mod {p b n h T : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb1 : 0 < b) (hn1 : 1 ≤ n) (hnp : n < p) (hord : orderOf (b : ZMod p) = T)
    (hT : T = 2 * h) (hpos : 0 < h) (i : ℕ) :
    os_dn p b n ((i + h) % T) = b - 1 - os_dn p b n i := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hbh : (b : ZMod p) ^ h = -1 :=
    os_pow_half_eq_neg_one (p := p) (b := (b : ZMod p)) (T := T) (h := h) hord hT hpos
  have hTpos : 0 < T := by omega
  have key : ∀ j < T, os_dn p b n ((j + h) % T) = b - 1 - os_dn p b n j := by
    intro j hj
    by_cases hlt : j + h < T
    · rw [Nat.mod_eq_of_lt hlt]
      exact os_dn_shift_h (p := p) (b := b) (n := n) (h := h) (i := j)
        hcop hb1 hn1 hnp hbh
    · have hmodj : (j + h) % T = j - h := by
        rw [Nat.mod_eq_sub_mod (by omega : T ≤ j + h)]
        rw [Nat.mod_eq_of_lt (by omega : j + h - T < T)]
        omega
      rw [hmodj]
      have hsh := os_dn_shift_h (p := p) (b := b) (n := n) (h := h) (i := j - h)
        hcop hb1 hn1 hnp hbh
      have hsum : j - h + h = j := by omega
      rw [hsum] at hsh
      have hdle : os_dn p b n (j - h) ≤ b - 1 := os_dn_le hb1 hp0
      omega
  have h1 : os_dn p b n i = os_dn p b n (i % T) := oc_d_periodic_mod p b n i hord
  have h2 : (i + h) % T = ((i % T) + h) % T := by
    rw [Nat.add_mod, Nat.add_mod_mod]
  rw [h1, h2]
  exact key (i % T) (Nat.mod_lt _ hTpos)

/-- Точечный 9-комплемент: мультимножество цифр периода (p−n)/p — покомпонентный
(b−1)-комплемент мультимножества цифр периода n/p (Midy, поразрядно). -/
theorem digits_map_compl {p b n T : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb1 : 0 < b) (hn1 : 1 ≤ n) (hnp : n < p) :
    (digits p b n T).map (fun d => b - 1 - d) = digits p b (p - n) T := by
  unfold digits
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  exact (os_dn_comp p b n hcop hb1 hn1 hnp i).symm

/-- ***§34 (T чётно, период):*** мультимножество цифр периода n/p 9-замкнуто:
{d_i} = {9 − d_i} (для базы b: d ↦ b−1−d). Цифры распадаются на пары
d_i ↔ d_{i+h} = b−1−d_i, h = T/2 (Миди-сдвиг). -/
theorem digits_map_compl_self {p b n h T : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb1 : 0 < b) (hn1 : 1 ≤ n) (hnp : n < p) (hord : orderOf (b : ZMod p) = T)
    (hT : T = 2 * h) (hpos : 0 < h) :
    (digits p b n T).map (fun d => b - 1 - d) = digits p b n T := by
  set A : Multiset ℕ := (Multiset.range h).map (os_dn p b n) with hA
  have hsplit : digits p b n T = A + A.map (fun d => b - 1 - d) := by
    unfold digits
    rw [show T = h + h by omega, Multiset.range_add, Multiset.map_add, Multiset.map_map]
    have hX : (Multiset.range h).map (os_dn p b n ∘ (fun x => h + x))
        = (Multiset.range h).map ((fun d => b - 1 - d) ∘ os_dn p b n) := by
      apply Multiset.map_congr rfl
      intro i hi
      rw [Multiset.mem_range] at hi
      have hmod : (i + h) % T = i + h := Nat.mod_eq_of_lt (by omega)
      have hsh := os_dn_compl_shift_mod (p := p) (b := b) (n := n) (h := h) (T := T) (i := i)
        hcop hb1 hn1 hnp hord hT hpos
      rw [hmod] at hsh
      simpa [Nat.add_comm] using hsh
    rw [hX, hA, Multiset.map_map]
  have hflip : (A.map (fun d => b - 1 - d)).map (fun d => b - 1 - d) = A := by
    rw [Multiset.map_map]
    calc A.map ((fun d => b - 1 - d) ∘ (fun d => b - 1 - d))
        = A.map (id : ℕ → ℕ) := by
          apply Multiset.map_congr rfl
          intro d hd
          show b - 1 - (b - 1 - d) = d
          rw [hA] at hd
          obtain ⟨i, hi, hdi⟩ := Multiset.mem_map.mp hd
          rw [← hdi]
          rw [Multiset.mem_range] at hi
          have hdle : os_dn p b n i ≤ b - 1 := os_dn_le hb1 (Fact.out : p.Prime).pos
          omega
      _ = A := Multiset.map_id A
  calc (digits p b n T).map (fun d => b - 1 - d)
      = (A + A.map (fun d => b - 1 - d)).map (fun d => b - 1 - d) := by rw [hsplit]
    _ = A.map (fun d => b - 1 - d)
          + (A.map (fun d => b - 1 - d)).map (fun d => b - 1 - d) := by
        rw [Multiset.map_add]
    _ = A.map (fun d => b - 1 - d) + A := by rw [hflip]
    _ = A + A.map (fun d => b - 1 - d) := Multiset.add_comm _ _
    _ = digits p b n T := hsplit.symm

/-- Отражение m ↦ p−m переводит орбиту n в орбиту p−n:
O(p−n) = image (p−·) O(n) (поточечно: p − (n·b^s mod p) = ((p−n)·b^s) mod p). -/
lemma oc_orbit_p_sub {p b n T : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hn1 : 1 ≤ n) (hnp : n < p) :
    oc_orbit p b (p - n) T = (oc_orbit p b n T).image (fun m => p - m) := by
  show (Finset.range T).image (fun s => oc_r p b (p - n) s)
      = ((Finset.range T).image (fun s => oc_r p b n s)).image (fun m => p - m)
  rw [Finset.image_image]
  congr 1
  funext s
  simp only [Function.comp_apply]
  show os_rn p b (p - n) s = p - os_rn p b n s
  exact os_rn_p_sub p b n hcop hn1 hnp s

/-- Сумма мультимножеств под общим отображением: (Σ f) .map g = Σ (f .map g). -/
lemma map_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ) (g : ℕ → ℕ) :
    (∑ x ∈ s, f x).map g = ∑ x ∈ s, (f x).map g := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

/-- ***§34 (мультимножества цифр орбит):*** мультимножество цифр орбиты
O(p−n) — покомпонентный (b−1)-комплемент мультимножества цифр орбиты O(n).
Вместе с `compl_unit_mem_coset_odd` (T нечётно) это даёт «O_{j+k/2} —
комплемент O_j»; при чётном T p−n лежит в той же орбите, и получается
9-замкнутость (см. `orbDigits_nine_closed`). -/
theorem orbDigits_compl {p b n T : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) (hb1 : 0 < b)
    (hn1 : 1 ≤ n) (hnp : n < p) :
    (orbDigits p b n T).map (fun d => b - 1 - d) = orbDigits p b (p - n) T := by
  unfold orbDigits
  rw [map_finset_sum]
  rw [oc_orbit_p_sub hcop hn1 hnp]
  rw [Finset.sum_image (f := fun m => digits p b m T) (g := fun m => p - m)
    (by
      intro x hx y hy hxy
      have hxlt : x < p := by
        obtain ⟨s, -, rfl⟩ := (oc_mem_orbit_iff p b n x T).mp hx
        exact os_rn_lt p b n s (Fact.out : p.Prime).pos
      have hylt : y < p := by
        obtain ⟨s, -, rfl⟩ := (oc_mem_orbit_iff p b n y T).mp hy
        exact os_rn_lt p b n s (Fact.out : p.Prime).pos
      have hxy' : p - x = p - y := by simpa using hxy
      omega)]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨s, -, rfl⟩ := (oc_mem_orbit_iff p b n m T).mp hm
  have hmlt : (n * b ^ s) % p < p := os_rn_lt p b n s (Fact.out : p.Prime).pos
  have hm1 : 1 ≤ (n * b ^ s) % p :=
    Nat.pos_of_ne_zero (os_rn_ne_zero p b n hcop (os_coprime_of_lt_prime hn1 hnp) s)
  exact digits_map_compl hcop hb1 hm1 hmlt

/-- ***§34 (T чётно, орбита):*** каждая орбита 9-замкнута — мультимножество
цифр орбиты не меняется под d ↦ b−1−d. Складываем покомпонентно-замкнутые
мультимножества периодов числителей орбиты. -/
theorem orbDigits_nine_closed {p b n h T : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hb1 : 0 < b) (hn1 : 1 ≤ n) (hnp : n < p) (hord : orderOf (b : ZMod p) = T)
    (hT : T = 2 * h) (hpos : 0 < h) :
    (orbDigits p b n T).map (fun d => b - 1 - d) = orbDigits p b n T := by
  unfold orbDigits
  rw [map_finset_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨s, -, rfl⟩ := (oc_mem_orbit_iff p b n m T).mp hm
  have hmlt : (n * b ^ s) % p < p := os_rn_lt p b n s (Fact.out : p.Prime).pos
  have hm1 : 1 ≤ (n * b ^ s) % p :=
    Nat.pos_of_ne_zero (os_rn_ne_zero p b n hcop (os_coprime_of_lt_prime hn1 hnp) s)
  exact digits_map_compl_self hcop hb1 hm1 hmlt hord hT hpos

/-- ***§34 (T нечётно, единичный уровень):*** комплементарность орбит:
отражение ×(−1) переводит O_j в O_{j+k/2}. При T нечётном δ = k/2
(`k_delta_rule.lean`), т.е. n ∈ O_j ⟹ p−n ∈ O_{j+k/2}. -/
theorem compl_unit_mem_coset_odd {p : ℕ} [Fact p.Prime] {γ β u : (ZMod p)ˣ} {k T s j : ℕ}
    (hp : p % 2 = 1) (hkT : k * T = p - 1) (hγk : orderOf (γ ^ k) = T)
    (hβ : β = (γ ^ k) ^ s) (hβT : orderOf β = T)
    (hnegpow : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2)) (hT : T % 2 = 1)
    (hu : u ∈ KDelta.kd_coset γ β j T) :
    -u ∈ KDelta.kd_coset γ β (j + k / 2) T := by
  have hneg : (-1 : (ZMod p)ˣ) ∈ KDelta.kd_coset γ β (k / 2) T := by
    have h0 := KDelta.kd_neg_mem_coset_of_pow hγk hβ hβT hnegpow
    rwa [(KDelta.kd_delta_eq_half_of_odd hp hkT hT).2] at h0
  have hTpos : 0 < T := by rw [← hβT]; exact orderOf_pos β
  have hβTpow : β ^ T = 1 := by rw [← hβT]; exact pow_orderOf_eq_one β
  have himg := KDelta.kd_coset_mul_mem hneg hβTpow hTpos (j := j)
  have hmem : -u ∈ (fun x => (-1 : (ZMod p)ˣ) * x) '' KDelta.kd_coset γ β j T :=
    ⟨u, hu, by show (-1 : (ZMod p)ˣ) * u = -u; rw [neg_one_mul]⟩
  rwa [himg] at hmem

-- ============================================================
-- §5. ВИТРИНЫ: p = 13 (T = 6, чётно), p = 53 (T = 13, нечётно),
--     p = 103 (T = 34, k = 3)
-- ============================================================

namespace OrbitSumsWitness

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 53) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 103) := ⟨by norm_num⟩

/-- unitVal(unitOfCoprime n) = n при n < p. -/
lemma unitVal_unitOfCoprime_of_lt {p n : ℕ} (h : n < p) (hcop : Nat.Coprime n p) :
    unitVal (ZMod.unitOfCoprime n hcop) = n := by
  unfold unitVal
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt h]

-- --- p = 13: k = 2, T = 6 (T чётно), γ = 2, β = 10 ---

/-- ord_13(2) = 12 (γ = 2 примитивен). -/
theorem w13_gord : orderOf (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) = 12 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 12)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- ord_13(2^2) = 6: порядок ⟨β⟩ = ⟨γ²⟩. -/
theorem w13_gk : orderOf ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) ^ 2) = 6 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 6)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- β = 10 = (γ²)^5: 10 ∈ ⟨γ²⟩. -/
theorem w13_beta : ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)
    = ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) ^ 2) ^ 5 := by decide

/-- ord_13(10) = 6 (единичный уровень). -/
theorem w13_betaT : orderOf (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) = 6 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 6)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- ⟨10⟩ = ⟨γ²⟩ в (ZMod 13)ˣ. -/
theorem w13_hzp : Subgroup.zpowers (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13))
    = Subgroup.zpowers ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) ^ 2) :=
  KDelta.kd_zpowers_eq_of_orderOf w13_gk w13_beta w13_betaT

/-- ***§33, p = 13:*** Σ_j S_j = 78 = 13·12/2 (S_0 = S_1 = 39). -/
theorem w13_sum_total :
    (∑ j ∈ Finset.range 2,
        orbSum 13 (unitVal (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)))
          (repVal (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) j) 6)
      = 13 * 12 / 2 :=
  orb_sum_total (p := 13) (γ := ZMod.unitOfCoprime 2 (by norm_num))
    (β := ZMod.unitOfCoprime 10 (by norm_num)) (k := 2) (T := 6)
    (by norm_num) (by norm_num) w13_gord w13_hzp w13_betaT

/-- §33, p = 13: S_0 = S_1 = 39 — орбитальные суммы числителей. -/
theorem w13_S : orbSum 13 10 1 6 = 39 ∧ orbSum 13 10 2 6 = 39 := by decide

/-- §33, p = 13: сумма цифр периода 1/13 (076923) равна 27 = 9·39/13. -/
theorem w13_digit : (∑ i ∈ Finset.range 6, os_dn 13 10 1 i) = 27 := by decide

/-- §33, p = 13: 13 ∣ 9·S_0 (9·39 = 27·13). -/
theorem w13_dvd : 13 ∣ 9 * orbSum 13 10 1 6 := ⟨27, by decide⟩

/-- ord_13(10) = 6 на натуральном уровне (10 : ZMod 13). -/
theorem w13_ten_ord : orderOf (10 : ZMod 13) = 6 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 6)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- §33, p = 13: деленная форма L_0 = 9·S_0/p (из теоремы для числителя 1). -/
theorem w13_digit_div :
    (∑ i ∈ Finset.range 6, os_dn 13 10 1 i) = 9 * orbSum 13 10 1 6 / 13 :=
  orb_digit_sum_ten_div (p := 13) (n := 1) (T := 6) (by norm_num)
    (os_rn_cycle_ten (p := 13) (n := 1) (T := 6) (by norm_num) (by norm_num) w13_ten_ord)

/-- §33, p = 13: сумма цифр по всей орбите = T·9·S_0/p = 6·27 = 162. -/
theorem w13_orbit_digit_total :
    (∑ m ∈ oc_orbit 13 10 1 6, (∑ i ∈ Finset.range 6, os_dn 13 10 m i))
      = 6 * (9 * orbSum 13 10 1 6 / 13) :=
  orbit_digit_total (p := 13) (n := 1) (T := 6) (by norm_num) w13_ten_ord
    (by decide) (by decide)

/-- §33, p = 13: единичная форма S_j (coset_digit_sum): 13·27 = 9·39. -/
theorem w13_coset_digit :
    13 * (∑ i ∈ Finset.range 6,
        os_dn 13 (unitVal (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)))
          (repVal (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) 0) i)
      = (unitVal (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) - 1)
        * cosetSum (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13))
          (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) 0 6 :=
  coset_digit_sum (p := 13) (γ := ZMod.unitOfCoprime 2 (by norm_num))
    (β := ZMod.unitOfCoprime 10 (by norm_num)) (T := 6) (j := 0) w13_betaT (by norm_num)

/-- §34 (T чётно), p = 13: период 1/13 9-замкнут по теореме (d ↔ 9−d). -/
theorem w13_digits_closed :
    (digits 13 10 1 6).map (fun d => 9 - d) = digits 13 10 1 6 :=
  digits_map_compl_self (p := 13) (b := 10) (n := 1) (h := 3) (T := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) w13_ten_ord (by norm_num)
    (by norm_num)

/-- §34 (T чётно), p = 13: численная сверка 9-замкнутости периода (076923). -/
theorem w13_digits_closed_dec :
    (digits 13 10 1 6).map (fun d => 9 - d) = digits 13 10 1 6 := by decide

/-- §34 (T чётно), p = 13: каждая орбита 9-замкнута (орбита 1 под ×10). -/
theorem w13_orb_closed :
    (orbDigits 13 10 1 6).map (fun d => 9 - d) = orbDigits 13 10 1 6 :=
  orbDigits_nine_closed (p := 13) (b := 10) (n := 1) (h := 3) (T := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) w13_ten_ord (by norm_num)
    (by norm_num)

/-- §34 (T чётно), p = 13: то же численно (мультимножество из 36 цифр). -/
theorem w13_orb_closed_dec :
    (orbDigits 13 10 1 6).map (fun d => 9 - d) = orbDigits 13 10 1 6 := by decide

-- --- p = 53: k = 4, T = 13 (T нечётно): O_2 — 9-комплемент O_0 ---

/-- §34 (T нечётно), p = 53: мультимножества цифр O(1) и O(52) комплементарны
(отражение n ↦ p−n переводит орбиту в парную). -/
theorem w53_orb_compl :
    (orbDigits 53 10 1 13).map (fun d => 9 - d) = orbDigits 53 10 52 13 :=
  orbDigits_compl (p := 53) (b := 10) (n := 1) (T := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- §34 (T нечётно), p = 53: численная сверка комплемента O(1) ↔ O(52). -/
theorem w53_orb_compl_dec :
    (orbDigits 53 10 1 13).map (fun d => 9 - d) = orbDigits 53 10 52 13 := by decide

/-- §34 (T нечётно), p = 53: отражение ×(−1) переводит O_0 в O_{0+k/2} = O_2
(комплементарность орбит через δ = k/2 = 2): −1 = unitOfCoprime 52 ∈ O_2. -/
theorem w53_neg_one_odd :
    (ZMod.unitOfCoprime 52 (by norm_num : Nat.Coprime 52 53)) ∈ KDelta.kd_coset
      (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53))
      (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) (0 + 4 / 2) 13 := by
  have hmem1 : (1 : (ZMod 53)ˣ) ∈ KDelta.kd_coset
      (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53))
      (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) 0 13 := by
    refine ⟨0, by norm_num, ?_⟩
    simp
  have h := compl_unit_mem_coset_odd (p := 53) (γ := ZMod.unitOfCoprime 2 (by norm_num))
    (β := ZMod.unitOfCoprime 10 (by norm_num)) (k := 4) (T := 13) (s := 12) (j := 0)
    (by norm_num) (by norm_num) KDelta.KDeltaWitness.w53_gk (by decide)
    KDelta.KDeltaWitness.w53_T KOrbits.KOrbitsWitness.w53_hneg (by norm_num) hmem1
  have h52 : (ZMod.unitOfCoprime 52 (by norm_num : Nat.Coprime 52 53) : (ZMod 53)ˣ)
      = -1 := by decide
  rw [h52]
  simpa using h

-- --- p = 103: k = 3, T = 34 (T чётно) ---

/-- §33, p = 103: S_0 = 1751 (сумма числителей орбиты 1 под ×10, T = 34). -/
theorem w103_S : orbSum 103 10 1 34 = 1751 := by decide

/-- §33, p = 103: сумма цифр периода 1/103 равна 153 = 9·1751/103. -/
theorem w103_digit :
    (∑ i ∈ Finset.range 34, os_dn 103 10 1 i) = 9 * orbSum 103 10 1 34 / 103 := by
  decide

/-- §33, p = 103: 103 ∣ 9·S_0 (9·1751 = 153·103). -/
theorem w103_dvd : 103 ∣ 9 * orbSum 103 10 1 34 := ⟨153, by decide⟩

end OrbitSumsWitness

-- ============================================================
-- §6. СТАТУС: ЧТО ЗАКРЫТО, ЧТО ОСТАЛОСЬ (без заглушек)
-- ============================================================

/-!
### Закрыто в этом файле

* §33: Σ_j S_j = p(p−1)/2 (`coset_sum_total`, `orb_sum_total`) — через биекцию
  пар (j, s) ↦ γ^j·β^s на единицы (мощность k·T = p−1 + `coset_pair_inj`);
* §33: телескоп по орбите p·Σd = (b−1)·S(n) (`orb_digit_sum_mul`), его
  следствия при b = 10: Σd = 9·S/p, p ∣ 9·S (`orb_digit_sum_ten_div`,
  `nine_mul_orbSum_dvd`), инвариантность S по орбите (`orbSum_eq_of_mem_orbit`,
  `orbSum_eq_orbit_sum`) и сумма по всей орбите T·9·S/p (`orbit_digit_total`);
* §34: Миди-сдвиг d_{i+h} = b−1−d_i для произвольного числителя
  (`os_dn_shift_h`), его модульная форма (`os_dn_compl_shift_mod`);
  9-замкнутость периода при чётном T (`digits_map_compl_self`) и каждой
  орбиты (`orbDigits_nine_closed`) как равенство мультимножеств цифр;
  комплемент орбит (`orbDigits_compl`, `oc_orbit_p_sub`) и единичная форма
  «−u ∈ O_{j+k/2}» (`compl_unit_mem_coset_odd`);
* витрины: p = 13 (T = 6), p = 53 (T = 13), p = 103 (T = 34) — численные
  сверки S_j, сумм цифр и мультимножеств (см. `OrbitSumsWitness`).

### Осталось (не в этом файле)

1. X-инварианты (п.32 плана: X(p−n) = −X / 9−X, сдвиг X(n·10^s) = (−1)^s X) —
   отдельный файл со знакопеременными суммами (мост к A4/A10);
2. Fold-случаи (п.35): равенство S_j у разных орбит (p = 103) — критерий
   открыт (research);
3. Безусловное ⟨10⟩ = ⟨g^k⟩ (TODO-1 `k_delta_rule.lean`): здесь hzp
   передаётся гипотезой; для витрин проверено через
   `kd_zpowers_eq_of_orderOf`;
4. Полная 9-замкнутость как биекция числителей (n ↦ p−n) на уровне
   Finset-орбит числителей — производная от `oc_orbit_p_sub`; цифровая
   формулировка закрыта.
-/

end OrbitSums
