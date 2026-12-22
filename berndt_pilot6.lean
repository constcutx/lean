import berndt_pilot5

/-!
# berndt_pilot6.lean — BERNDT-LEAN-6: кирпич №6 — E-блок (B1) как интерфейс,
# редукция Th 8.1/Th 7.1 к шести точкам (B1), лифты b = 2, 4, 5 и инстансы E-блока

Шестой Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22**
(1976), 261–304). Продолжение `berndt_pilot5.lean`.

## Что делает этот файл

1. **Интерфейс E-блока**: шесть точек (B1) SUZ'95 Eq. (6) зафиксированы именованными
   предикатами `EB5 1`, `EB5 2` (b = 5), `EB8 1`, `EB8 3` (b = 8), `EB10 1`, `EB10 3`
   (b = 10) — в точной общей форме (сумма по чётным характерам X_b⁺ с
   `B_{χψ} = VarianceTh2.BchiPsi`);
2. **РЕДУКЦИЯ**: `BerndtTh81_b10` (Th 8.1) и `BerndtTh71_b8` (Th 7.1) доказаны ИЗ этих
   шести точек (`berndtTh81_b10_of_eblock`, `berndtTh71_b8_of_eblock`,
   `main_goals_of_eblock`); вся оставшаяся щель до безусловных теорем — ровно эти шесть
   утверждений (B1);
3. **Безусловные инстансы E-блока**: `EB2_holds` (b = 2), `EB4_holds` (b = 4) — сводятся
   к P1/P2 (`OctalQuarter`, `OctalQuarter2`);
4. **Лифты (B3) для тривиального ψ₀**: b = 2, 4, 5 (`BchiPsi{2,4,5}_zero_eq`);
5. **Мост `B_χ = −h₁` в ℂ-форме** (`Bchi_eq_neg_h1`);
6. **Ядерные витрины REDO (§8)**: `EBAssembly 7` и `EBAssembly 67` — все шесть точек (B1)
   доказаны ядром для p = 7, 67; через `main_goals_of_eblock` получены Th 8.1/Th 7.1
   для этих p (сквозной конвейер E-блок ⇒ главные теоремы).

## Честный статус

* Аналитическое ядро (B1) (character analogues of Poisson summation + Washington/Hasse)
  НЕ доказано; теперь оно локализовано в шести точках `EBAssembly`.
* 0 sorry / axiom / admit / native_decide / unsafe.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section

open scoped BigOperators

namespace BerndtPilot6

-- ============================================================
-- §0. ЭЛЕМЕНТАРНЫЙ СЛОЙ: КАСТЫ, ЗНАЧЕНИЯ ХАРАКТЕРОВ, ДИАПАЗОНЫ
-- ============================================================

/-- ℤ-каст в ℂ проходит через ℚ. -/
lemma intCast_eq_ratCast (z : ℤ) : ((z : ℤ) : ℂ) = ((z : ℚ) : ℂ) := by
  push_cast
  ring

/-- χ_p на натуральном касте = целочисленный `GiriFreq.chi` (= Лежандр). -/
lemma chiP_natCast_zmod (p : ℕ) [Fact p.Prime] (k : ℕ) :
    OctalSpike.chiP p ((k : ℕ) : ZMod p) = ((GiriFreq.chi p k : ℤ) : ℂ) := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  rfl

/-- χ_p на натуральном касте = `GiriFreq.chi`, каст через ℚ. -/
lemma chiP_natCast_zmod' (p : ℕ) [Fact p.Prime] (k : ℕ) :
    OctalSpike.chiP p ((k : ℕ) : ZMod p) = ((GiriFreq.chi p k : ℚ) : ℂ) := by
  rw [chiP_natCast_zmod, intCast_eq_ratCast]

/-- `k % 2 = 1 ↔ ¬ 2 ∣ k` (ср. `berndt_pilot5.odd_iff_not_dvd_two`). -/
lemma odd_iff_not_dvd_two (k : ℕ) : k % 2 = 1 ↔ ¬ (2 ∣ k) := by omega

/-- Квадрат χ_p(k): `(χ_p(k))² = 1` при `p ∤ k` (ℤ-форма). -/
lemma chi_sq_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) :
    (GiriFreq.chi p k : ℤ) ^ 2 = 1 := by
  have hz : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro hz0
    exact hk (Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) p).mp hz0))
  simpa only [GiriFreq.chi] using legendreSym.sq_one p hz

/-- Значения χ_p(k) только ±1 (при `p ∤ k`). -/
lemma chi_value_cases (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) :
    GiriFreq.chi p k = 1 ∨ GiriFreq.chi p k = -1 := by
  have h := chi_sq_one p hk
  have hz : (GiriFreq.chi p k - 1) * (GiriFreq.chi p k + 1) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp hz with h1 | h1
  · left; linarith
  · right; linarith

/-- Квадрат χ_p(k) в ℂ: `χ_p(k)·χ_p(k) = 1` при `p ∤ k` (нат-каст). -/
lemma chiP_sq_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) :
    OctalSpike.chiP p ((k : ℕ) : ZMod p) * OctalSpike.chiP p ((k : ℕ) : ZMod p) = 1 := by
  rw [chiP_natCast_zmod p k]
  have h := chi_sq_one p hk
  calc ((GiriFreq.chi p k : ℤ) : ℂ) * ((GiriFreq.chi p k : ℤ) : ℂ)
      = (((GiriFreq.chi p k : ℤ) ^ 2 : ℤ) : ℂ) := by push_cast; ring
    _ = 1 := by rw [h]; norm_num

/-- Тривиальный характер mod m (как `1 : MulChar`) на взаимно простом аргументе. -/
lemma one_mulChar_natCast_of_coprime {m k : ℕ} (h : k.Coprime m) :
    (1 : MulChar (ZMod m) ℂ) ((k : ℕ) : ZMod m) = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime k m).mpr h)

/-- `(p,2) = 1` для простого p ≠ 2. -/
lemma prime_coprime_two (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : Nat.Coprime p 2 := by
  rw [Nat.coprime_two_right, Nat.odd_iff]
  rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
  · exact absurd h h2
  · exact h

/-- `(p,4) = 1` для простого p ≠ 2. -/
lemma prime_coprime_four (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : Nat.Coprime p 4 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_right_iff (by norm_num : 0 < 2)]
  exact prime_coprime_two p h2

/-- `(p,5) = 1` для простого p ≠ 5. -/
lemma prime_coprime_five (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : Nat.Coprime p 5 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (5 : ℕ) ≠ 1)).mp hd)

/-- `(p,10) = 1` для простого p ≠ 2, 5. -/
lemma prime_coprime_ten (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    Nat.Coprime p 10 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.coprime_mul_iff_right]
  exact ⟨prime_coprime_two p h2, prime_coprime_five p h5⟩

/-- `¬ 2 ∣ p` для простого p ≠ 2. -/
lemma not_two_dvd_of_ne (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ¬ (2 ∣ p) := by
  intro hd
  exact h2 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (2 : ℕ) ≠ 1)).mp hd)

/-- `¬ p ∣ 2` для простого p ≠ 2. -/
lemma not_dvd_two_of_ne (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ¬ (p ∣ 2) := by
  intro hd
  exact h2 ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 2)
    (Fact.out : p.Prime).ne_one).mp hd).symm

/-- `¬ p ∣ 5` для простого p ≠ 5. -/
lemma not_dvd_five_of_ne (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : ¬ (p ∣ 5) := by
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 5)
    (Fact.out : p.Prime).ne_one).mp hd).symm

/-- `¬ 5 ∣ p` для простого p ≠ 5. -/
lemma not_five_dvd_of_ne (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : ¬ (5 ∣ p) := by
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (5 : ℕ) ≠ 1)).mp hd)

/-- `¬ 2 ∣ a*b` для нечётных a, b. -/
lemma not_two_dvd_mul {a b : ℕ} (ha : ¬ (2 ∣ a)) (hb : ¬ (2 ∣ b)) :
    ¬ (2 ∣ a * b) := by
  intro hd
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h | h
  · exact ha h
  · exact hb h

/-- Обратимость в ZMod 2 ⟺ нечётность. -/
lemma isUnit_zmod_two_iff (k : ℕ) : IsUnit ((k : ℕ) : ZMod 2) ↔ ¬ (2 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime]
  show Nat.Coprime k 2 ↔ ¬ (2 ∣ k)
  rw [Nat.coprime_two_right, Nat.odd_iff]
  exact odd_iff_not_dvd_two k

/-- Обратимость в ZMod 4 ⟺ нечётность. -/
lemma isUnit_zmod_four_iff (k : ℕ) : IsUnit ((k : ℕ) : ZMod 4) ↔ ¬ (2 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime]
  show Nat.Coprime k 4 ↔ ¬ (2 ∣ k)
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_right_iff (by norm_num : 0 < 2),
    Nat.coprime_two_right, Nat.odd_iff]
  exact odd_iff_not_dvd_two k

/-- Обратимость в ZMod 5 ⟺ `¬ 5 ∣ k`. -/
lemma isUnit_zmod_five_iff (k : ℕ) : IsUnit ((k : ℕ) : ZMod 5) ↔ ¬ (5 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]

/-- Тривиальный характер mod 2: 1 на нечётных, 0 на чётных. -/
lemma e2c_natCast (k : ℕ) : (1 : MulChar (ZMod 2) ℂ) ((k : ℕ) : ZMod 2) =
    (if ¬ (2 ∣ k) then (1 : ℂ) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 2)
  · rw [MulChar.one_apply h, if_pos ((isUnit_zmod_two_iff k).mp h)]
  · rw [MulChar.map_nonunit _ h, if_neg (fun hc => h ((isUnit_zmod_two_iff k).mpr hc))]

/-- Тривиальный характер mod 4: 1 на нечётных, 0 на чётных. -/
lemma e4c_natCast (k : ℕ) : (1 : MulChar (ZMod 4) ℂ) ((k : ℕ) : ZMod 4) =
    (if ¬ (2 ∣ k) then (1 : ℂ) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 4)
  · rw [MulChar.one_apply h, if_pos ((isUnit_zmod_four_iff k).mp h)]
  · rw [MulChar.map_nonunit _ h, if_neg (fun hc => h ((isUnit_zmod_four_iff k).mpr hc))]

/-- Тривиальный характер mod 5: 1 на не кратных 5, 0 на кратных. -/
lemma e5c_natCast (k : ℕ) : (1 : MulChar (ZMod 5) ℂ) ((k : ℕ) : ZMod 5) =
    (if ¬ (5 ∣ k) then (1 : ℂ) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 5)
  · rw [MulChar.one_apply h, if_pos ((isUnit_zmod_five_iff k).mp h)]
  · rw [MulChar.map_nonunit _ h, if_neg (fun hc => h ((isUnit_zmod_five_iff k).mpr hc))]

/-- **Квадратичная взаимность для пары (5,p)**: `(p/5) = (5/p)` (5 ≡ 1 mod 4). -/
lemma chiP_five_swap (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    OctalSpike.chiP 5 ((p : ℕ) : ZMod 5) = OctalSpike.chiP p ((5 : ℕ) : ZMod p) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmul := OctalSpike.chiP_five_mul_chiP_eq_one hp2 hp5
  have hsq : OctalSpike.chiP 5 ((p : ℕ) : ZMod 5) * OctalSpike.chiP 5 ((p : ℕ) : ZMod 5) = 1 :=
    chiP_sq_one 5 (not_five_dvd_of_ne p hp5)
  calc OctalSpike.chiP 5 ((p : ℕ) : ZMod 5)
      = OctalSpike.chiP 5 ((p : ℕ) : ZMod 5) * 1 := (mul_one _).symm
    _ = OctalSpike.chiP 5 ((p : ℕ) : ZMod 5)
        * (OctalSpike.chiP 5 ((p : ℕ) : ZMod 5)
          * OctalSpike.chiP p ((5 : ℕ) : ZMod p)) := by rw [← hmul]
    _ = (OctalSpike.chiP 5 ((p : ℕ) : ZMod 5)
          * OctalSpike.chiP 5 ((p : ℕ) : ZMod 5))
        * OctalSpike.chiP p ((5 : ℕ) : ZMod p) := by ring
    _ = 1 * OctalSpike.chiP p ((5 : ℕ) : ZMod p) := by rw [hsq]
    _ = OctalSpike.chiP p ((5 : ℕ) : ZMod p) := by rw [one_mul]

/-- `χ_p(8) = χ_p(2)` (8 = 2³, χ(2) = ±1). -/
lemma chiP_eight_eq_chiP_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    OctalSpike.chiP p ((8 : ℕ) : ZMod p) = OctalSpike.chiP p ((2 : ℕ) : ZMod p) := by
  have h : ((8 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) ^ 3 := by push_cast; ring
  rw [h, map_pow]
  have hsq := chiP_sq_one p (not_dvd_two_of_ne p hp2)
  calc OctalSpike.chiP p ((2 : ℕ) : ZMod p) ^ 3
      = OctalSpike.chiP p ((2 : ℕ) : ZMod p)
        * (OctalSpike.chiP p ((2 : ℕ) : ZMod p)
          * OctalSpike.chiP p ((2 : ℕ) : ZMod p)) := by ring
    _ = OctalSpike.chiP p ((2 : ℕ) : ZMod p) * 1 := by rw [hsq]
    _ = OctalSpike.chiP p ((2 : ℕ) : ZMod p) := by ring

/-- `χ_p(4) = 1` (4 = 2², χ(2)² = 1). -/
lemma chiP_four_eq_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    OctalSpike.chiP p ((4 : ℕ) : ZMod p) = 1 := by
  have h : ((4 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p) := by
    push_cast; ring
  rw [h, map_mul]
  exact chiP_sq_one p (not_dvd_two_of_ne p hp2)

/-- χ_p(2) = −1 при p ≡ 3 (mod 8). -/
lemma chiP_two_three (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 3) :
    OctalSpike.chiP p ((2 : ℕ) : ZMod p) = -1 := by
  rw [chiP_natCast_zmod]
  rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
  norm_num

/-- χ_p(2) = 1 при p ≡ 7 (mod 8). -/
lemma chiP_two_seven (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) :
    OctalSpike.chiP p ((2 : ℕ) : ZMod p) = 1 := by
  rw [chiP_natCast_zmod]
  rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
  norm_num

/-- ψ₅(2) = (2/5) = −1. -/
lemma chiP_five_two : OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5) = -1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

/-- ψ₅(3) = (3/5) = −1. -/
lemma chiP_five_three : OctalSpike.chiP 5 ((3 : ℕ) : ZMod 5) = -1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

/-- χ₈ на 1. -/
lemma chi8C_one : K2pFinal.chi8C ((1 : ℕ) : ZMod 8) = 1 := by
  change ((ZMod.χ₈ ((1 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
  rw [show ZMod.χ₈ ((1 : ℕ) : ZMod 8) = (1 : ℤ) from by decide]
  norm_num

/-- χ₈ на 3. -/
lemma chi8C_three : K2pFinal.chi8C ((3 : ℕ) : ZMod 8) = -1 := by
  change ((ZMod.χ₈ ((3 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₈ ((3 : ℕ) : ZMod 8) = (-1 : ℤ) from by decide]
  norm_num

/-- χ₈(p) = −1 при p ≡ 3 (mod 8). -/
lemma chi8C_p_three (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 3) :
    K2pFinal.chi8C ((p : ℕ) : ZMod 8) = -1 := by
  have h : ((p : ℕ) : ZMod 8) = ((3 : ℕ) : ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff' p 3 8).mpr (by rw [hp8]; try norm_num)
  rw [h]
  change ((ZMod.χ₈ ((3 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₈ ((3 : ℕ) : ZMod 8) = (-1 : ℤ) from by decide]
  norm_num

/-- χ₈(p) = 1 при p ≡ 7 (mod 8). -/
lemma chi8C_p_seven (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) :
    K2pFinal.chi8C ((p : ℕ) : ZMod 8) = 1 := by
  have h : ((p : ℕ) : ZMod 8) = ((7 : ℕ) : ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff' p 7 8).mpr (by rw [hp8]; try norm_num)
  rw [h]
  change ((ZMod.χ₈ ((7 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
  rw [show ZMod.χ₈ ((7 : ℕ) : ZMod 8) = (1 : ℤ) from by decide]
  norm_num

/-- Мультипликативность χ₈ на произведении нат-кастов. -/
lemma chi8C_mul (k p : ℕ) :
    K2pFinal.chi8C (((k * p : ℕ)) : ZMod 8)
      = K2pFinal.chi8C ((k : ℕ) : ZMod 8) * K2pFinal.chi8C ((p : ℕ) : ZMod 8) := by
  rw [Nat.cast_mul, map_mul]

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N`. -/
private lemma range_eq_insert_Icc {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N : Finset ℕ) = insert 0 (Finset.Icc 1 (N - 1)) := by
  ext r
  constructor
  · intro hmem
    have hrp : r < N := Finset.mem_range.mp hmem
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst r; simp
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Finset.mem_Icc]; omega
  · intro hmem
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hmem with h0mem | hicc
    · subst r; omega
    · rw [Finset.mem_Icc] at hicc; omega

/-- Мост `range` ↔ `Icc 1 (N−1)` для функций с нулевым членом `f 0 = 0`. -/
private lemma sum_range_eq_sum_Icc {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℂ) (h0 : f 0 = 0) :
    (∑ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.Icc 1 (N - 1), f k := by
  rw [range_eq_insert_Icc hN, Finset.sum_insert (by simp [Finset.mem_Icc]), h0, zero_add]

/-- **Переиндексация d-кратных**: `Σ_{k<dM, d|k} f k = Σ_{m<M} f(d·m)`. -/
lemma sum_range_filter_dvd (d M : ℕ) (hd : 0 < d) (f : ℕ → ℂ) :
    (∑ k ∈ (Finset.range (d * M)).filter (fun k => d ∣ k), f k)
      = ∑ m ∈ Finset.range M, f (d * m) := by
  have hset : (Finset.range (d * M)).filter (fun k => d ∣ k)
      = (Finset.range M).image (fun m => d * m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, m, rfl⟩
      exact ⟨m, (Nat.mul_lt_mul_left hd).mp hk, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hd).mpr hm, ⟨m, rfl⟩⟩
  rw [hset, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.mul_left_cancel hd hab

-- ============================================================
-- §1. МОСТ `B_χ = −h₁` В ℂ-ФОРМЕ
-- ============================================================

/-- **МОСТ `B_χ = −h₁`** (ℂ-форма координат `BerndtPilot2/3`). -/
theorem Bchi_eq_neg_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    VarianceTh2.Bchi p (OctalSpike.chiP p) = -((BerndtPilot2.h1 p : ℚ) : ℂ) := by
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) = GiriSurvey.Bchi p (GiriSurvey.chi2 p) := by
    unfold VarianceTh2.Bchi GiriSurvey.Bchi GiriSurvey.Ssum
    apply congrArg (fun s => (p : ℂ)⁻¹ * s)
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rw [hB, OctalQuarter.Bchi_chi2_eq_neg_classNumber p hp7]
  unfold BerndtPilot2.h1 OctalClose.h1
  push_cast
  ring

-- ============================================================
-- §2. ЛИФТЫ (B3) ДЛЯ ТРИВИАЛЬНОГО ψ₀: b = 2, 4, 5
-- ============================================================

/-- `B_{χψ₀^{(2)}}` — тривиальный характер mod 2. -/
abbrev BchiPsi2_zero (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 2 (OctalSpike.chiP p) (1 : MulChar (ZMod 2) ℂ)

/-- `B_{χψ₀^{(4)}}` — тривиальный характер mod 4. -/
abbrev BchiPsi4_zero (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 4 (OctalSpike.chiP p) (1 : MulChar (ZMod 4) ℂ)

/-- `B_{χψ₀^{(5)}}` — тривиальный характер mod 5. -/
abbrev BchiPsi5_zero (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 5 (OctalSpike.chiP p) (1 : MulChar (ZMod 5) ℂ)

/-- **ЛИФТ (B3), b = 2, тривиальный ψ₀:** `B_{χψ₀^{(2)}} = (1 − χ_p(2))·B_χ`. -/
theorem BchiPsi2_zero_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi2_zero p
      = (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)) * VarianceTh2.Bchi p (OctalSpike.chiP p) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h2p : 1 ≤ 2 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hA : BchiPsi2_zero p = ((2 * p : ℕ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range (2 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 2) ℂ) (k : ZMod 2))) := by
    unfold BchiPsi2_zero VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 2]
    congr 1
    exact (sum_range_eq_sum_Icc h2p _ (by simp)).symm
  have hterm : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 2) ℂ) (k : ZMod 2))
        = (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0) := by
    intro k
    rw [e2c_natCast k]
    by_cases h : 2 ∣ k <;> simp [h]
  have hsplit :
      (∑ k ∈ Finset.range (2 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ m ∈ Finset.range p,
            (((2 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p) := by
    have h1 : (∑ k ∈ Finset.range (2 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (2 * p),
            (if 2 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 2 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter]
    exact sum_range_filter_dvd 2 p (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
  have hEven :
      (∑ m ∈ Finset.range p,
          (((2 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p))
        = 2 * OctalSpike.chiP p ((2 : ℕ) : ZMod p) * BerndtPilot5.Sslot p p := by
    rw [BerndtPilot5.Sslot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hmul : OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p)
        = OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hcast : (((2 * m : ℕ)) : ZMod p)
          = (((2 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul]
    rw [hmul]
    push_cast
    ring
  have hmain :
      (∑ k ∈ Finset.range (2 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 2) ℂ) (k : ZMod 2)))
        = 2 * (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)) * BerndtPilot5.Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (2 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 2) ℂ) (k : ZMod 2)))
        = ∑ k ∈ Finset.range (2 * p),
            ((k : ℂ) * OctalSpike.chiP p (k : ZMod p)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
                * (if 2 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [h1, Finset.sum_sub_distrib, hsplit, hEven]
    rw [show (∑ x ∈ Finset.range (2 * p), (x : ℂ) * OctalSpike.chiP p (x : ZMod p))
        = BerndtPilot5.Sslot p (2 * p) from rfl, BerndtPilot5.Sslot_period p 2 hp3]
    ring
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) = (p : ℂ)⁻¹ * BerndtPilot5.Sslot p p := by
    unfold VarianceTh2.Bchi
    congr 1
    exact (sum_range_eq_sum_Icc hp1 _ (by simp)).symm
  rw [hA, hmain, hB]
  have h2c : ((2 * p : ℕ) : ℂ) = 2 * (p : ℂ) := by push_cast; ring
  rw [h2c]
  field_simp
  try ring

/-- **ЛИФТ (B3), b = 4, тривиальный ψ₀:** `B_{χψ₀^{(4)}} = (1 − χ_p(2))·B_χ`. -/
theorem BchiPsi4_zero_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi4_zero p
      = (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)) * VarianceTh2.Bchi p (OctalSpike.chiP p) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h4p : 1 ≤ 4 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hA : BchiPsi4_zero p = ((4 * p : ℕ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range (4 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 4) ℂ) (k : ZMod 4))) := by
    unfold BchiPsi4_zero VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 4]
    congr 1
    exact (sum_range_eq_sum_Icc h4p _ (by simp)).symm
  have hterm : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 4) ℂ) (k : ZMod 4))
        = (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0) := by
    intro k
    rw [e4c_natCast k]
    by_cases h : 2 ∣ k <;> simp [h]
  have hsplit :
      (∑ k ∈ Finset.range (4 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ m ∈ Finset.range (2 * p),
            (((2 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p) := by
    have h1 : (∑ k ∈ Finset.range (4 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (4 * p),
            (if 2 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 2 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (4 : ℕ) * p = 2 * (2 * p) by ring]
    exact sum_range_filter_dvd 2 (2 * p) (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
  have hEven :
      (∑ m ∈ Finset.range (2 * p),
          (((2 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p))
        = 2 * OctalSpike.chiP p ((2 : ℕ) : ZMod p) * BerndtPilot5.Sslot p (2 * p) := by
    rw [BerndtPilot5.Sslot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hmul : OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p)
        = OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hcast : (((2 * m : ℕ)) : ZMod p)
          = (((2 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul]
    rw [hmul]
    push_cast
    ring
  have hmain :
      (∑ k ∈ Finset.range (4 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 4) ℂ) (k : ZMod 4)))
        = 4 * (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)) * BerndtPilot5.Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (4 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 4) ℂ) (k : ZMod 4)))
        = ∑ k ∈ Finset.range (4 * p),
            ((k : ℂ) * OctalSpike.chiP p (k : ZMod p)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
                * (if 2 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [h1, Finset.sum_sub_distrib, hsplit, hEven]
    rw [show (∑ x ∈ Finset.range (4 * p), (x : ℂ) * OctalSpike.chiP p (x : ZMod p))
        = BerndtPilot5.Sslot p (4 * p) from rfl,
      BerndtPilot5.Sslot_period p 4 hp3, BerndtPilot5.Sslot_period p 2 hp3]
    ring
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) = (p : ℂ)⁻¹ * BerndtPilot5.Sslot p p := by
    unfold VarianceTh2.Bchi
    congr 1
    exact (sum_range_eq_sum_Icc hp1 _ (by simp)).symm
  rw [hA, hmain, hB]
  have h4c : ((4 * p : ℕ) : ℂ) = 4 * (p : ℂ) := by push_cast; ring
  rw [h4c]
  field_simp
  try ring

/-- **ЛИФТ (B3), b = 5, тривиальный ψ₀:** `B_{χψ₀^{(5)}} = (1 − χ_p(5))·B_χ`. -/
theorem BchiPsi5_zero_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi5_zero p
      = (1 - OctalSpike.chiP p ((5 : ℕ) : ZMod p)) * VarianceTh2.Bchi p (OctalSpike.chiP p) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h5p : 1 ≤ 5 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hA : BchiPsi5_zero p = ((5 * p : ℕ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range (5 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5))) := by
    unfold BchiPsi5_zero VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 5]
    congr 1
    exact (sum_range_eq_sum_Icc h5p _ (by simp)).symm
  have hterm : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5))
        = (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0) := by
    intro k
    rw [e5c_natCast k]
    by_cases h : 5 ∣ k <;> simp [h]
  have hsplit :
      (∑ k ∈ Finset.range (5 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0))
        = ∑ m ∈ Finset.range p,
            (((5 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((5 * m : ℕ)) : ZMod p) := by
    have h1 : (∑ k ∈ Finset.range (5 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (5 * p),
            (if 5 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 5 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter]
    exact sum_range_filter_dvd 5 p (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
  have hFive :
      (∑ m ∈ Finset.range p,
          (((5 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((5 * m : ℕ)) : ZMod p))
        = 5 * OctalSpike.chiP p ((5 : ℕ) : ZMod p) * BerndtPilot5.Sslot p p := by
    rw [BerndtPilot5.Sslot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hmul : OctalSpike.chiP p (((5 * m : ℕ)) : ZMod p)
        = OctalSpike.chiP p ((5 : ℕ) : ZMod p) * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hcast : (((5 * m : ℕ)) : ZMod p)
          = (((5 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul]
    rw [hmul]
    push_cast
    ring
  have hmain :
      (∑ k ∈ Finset.range (5 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5)))
        = 5 * (1 - OctalSpike.chiP p ((5 : ℕ) : ZMod p)) * BerndtPilot5.Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (5 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5)))
        = ∑ k ∈ Finset.range (5 * p),
            ((k : ℂ) * OctalSpike.chiP p (k : ZMod p)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
                * (if 5 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [h1, Finset.sum_sub_distrib, hsplit, hFive]
    rw [show (∑ x ∈ Finset.range (5 * p), (x : ℂ) * OctalSpike.chiP p (x : ZMod p))
        = BerndtPilot5.Sslot p (5 * p) from rfl, BerndtPilot5.Sslot_period p 5 hp3]
    ring
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) = (p : ℂ)⁻¹ * BerndtPilot5.Sslot p p := by
    unfold VarianceTh2.Bchi
    congr 1
    exact (sum_range_eq_sum_Icc hp1 _ (by simp)).symm
  rw [hA, hmain, hB]
  have h5c : ((5 * p : ℕ) : ℂ) = 5 * (p : ℂ) := by push_cast; ring
  rw [h5c]
  field_simp
  try ring

-- ============================================================
-- §3. E-БЛОК (B1): ИНТЕРФЕЙС — ШЕСТЬ ТОЧЕК
-- ============================================================

/-- **E-блок (B1), b = 2, k = 1** (X₂⁺ = {ψ₀}; φ(2) = 1). -/
def EB2 (p : ℕ) [Fact p.Prime] : Prop :=
  (GiriFreq.gamma p 2 1 : ℂ) = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + ((OctalSpike.chiP p) ((2 : ℕ) : ZMod p) / (1 : ℂ)) *
      ((1 : MulChar (ZMod 2) ℂ) ((p : ℕ) : ZMod 2)
        * BchiPsi2_zero p)

/-- **E-блок (B1), b = 4, k = 1** (X₄⁺ = {ψ₀}; φ(4) = 2). -/
def EB4 (p : ℕ) [Fact p.Prime] : Prop :=
  (GiriFreq.gamma p 4 1 : ℂ) = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + ((OctalSpike.chiP p) ((4 : ℕ) : ZMod p) / (2 : ℂ)) *
      ((1 : MulChar (ZMod 4) ℂ) ((p : ℕ) : ZMod 4)
        * BchiPsi4_zero p)

/-- **E-блок (B1), b = 5** (X₅⁺ = {ψ₀, ψ₅}; φ(5) = 4); домен k = 1, 2. -/
def EB5 (k p : ℕ) [Fact p.Prime] : Prop :=
  (GiriFreq.gamma p 5 k : ℂ) = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + ((OctalSpike.chiP p) ((5 : ℕ) : ZMod p) / (4 : ℂ)) *
      ((1 : MulChar (ZMod 5) ℂ) (((k * p : ℕ)) : ZMod 5)
          * BchiPsi5_zero p
        + (OctalSpike.chiP 5) (((k * p : ℕ)) : ZMod 5)
          * BerndtPilot4.BchiPsi5 p)

/-- **E-блок (B1), b = 8** (X₈⁺ = {ψ₀, ψ₈}; φ(8) = 4); домен k = 1, 3. -/
def EB8 (k p : ℕ) [Fact p.Prime] : Prop :=
  (GiriFreq.gamma p 8 k : ℂ) = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + ((OctalSpike.chiP p) ((8 : ℕ) : ZMod p) / (4 : ℂ)) *
      (BerndtPilot5.e8c (((k * p : ℕ)) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
        + K2pFinal.chi8C (((k * p : ℕ)) : ZMod 8) * BerndtPilot4.BchiPsi8 p)

/-- **E-блок (B1), b = 10** (X₁₀⁺ = {ψ₀, ψ₅^{(10)}}; φ(10) = 4); домен k = 1, 3. -/
def EB10 (k p : ℕ) [Fact p.Prime] : Prop :=
  (GiriFreq.gamma p 10 k : ℂ) = -(VarianceTh2.Bchi p (OctalSpike.chiP p))
    + ((OctalSpike.chiP p) ((10 : ℕ) : ZMod p) / (4 : ℂ)) *
      (BerndtPilot5.e10c (((k * p : ℕ)) : ZMod 10) * BerndtPilot5.BchiPsi10_zero p
        + BerndtPilot5.chi5lift10 (((k * p : ℕ)) : ZMod 10) * BerndtPilot5.BchiPsi10_five p)

/-- **Щель до Th 8.1/Th 7.1**: шесть точек E-блока (B1). -/
def EBAssembly (p : ℕ) [Fact p.Prime] : Prop :=
  EB5 1 p ∧ EB5 2 p ∧ EB8 1 p ∧ EB8 3 p ∧ EB10 1 p ∧ EB10 3 p

-- ============================================================
-- §4. ИНСТАНСЫ E-БЛОКА, ДОКАЗАННЫЕ БЕЗУСЛОВНО: b = 2, b = 4
-- ============================================================

/-- **E-блок при b = 2 — ТЕОРЕМА.** (B1) сводится к P1 (полупериодная классика
Дирихле) + лифт `B_{χψ₀^{(2)}} = (1−χ(2))B_χ` + мост `B_χ = −h₁`. -/
theorem EB2_holds (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    EB2 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hP1 : (GiriFreq.gamma p 2 1 : ℚ) =
      (2 - (GiriFreq.chi p 2 : ℚ)) * BerndtPilot2.h1 p :=
    OctalQuarter.gamma_half_h1 p hp7
  have hgoal : ((GiriFreq.gamma p 2 1 : ℚ) : ℂ) =
      (2 - ((GiriFreq.chi p 2 : ℚ) : ℂ)) * ((BerndtPilot2.h1 p : ℚ) : ℂ) := by
    have h := congrArg (fun q : ℚ => (q : ℂ)) hP1
    push_cast at h
    exact h
  unfold EB2
  rw [show (GiriFreq.gamma p 2 1 : ℂ) = ((GiriFreq.gamma p 2 1 : ℚ) : ℂ) by
    push_cast; ring, hgoal]
  have he : (1 : MulChar (ZMod 2) ℂ) ((p : ℕ) : ZMod 2) = 1 :=
    one_mulChar_natCast_of_coprime (prime_coprime_two p hp2)
  rw [BchiPsi2_zero_eq p (Fact.out : p % 4 = 3), Bchi_eq_neg_h1 p hp7,
    he, chiP_natCast_zmod' p 2]
  rcases chi_value_cases p (not_dvd_two_of_ne p hp2) with h2v | h2v <;>
    · rw [h2v]; push_cast; ring

/-- **E-блок при b = 4 — ТЕОРЕМА.** (B1) сводится к P2 (`γ_{8,2}`), редукции
`γ_{8,2} = γ_{4,1}`, лифту `B_{χψ₀^{(4)}} = (1−χ(2))B_χ` и мосту `B_χ = −h₁`. -/
theorem EB4_holds (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    EB4 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hred : GiriFreq.gamma p 4 1 = GiriFreq.gamma p 8 2 :=
    (GiriFreq.gamma_dvd_gcd p 8 2 (by norm_num : 0 < 8)).symm
  unfold EB4
  rw [hred]
  have he : (1 : MulChar (ZMod 4) ℂ) ((p : ℕ) : ZMod 4) = 1 :=
    one_mulChar_natCast_of_coprime (prime_coprime_four p hp2)
  rw [BchiPsi4_zero_eq p (Fact.out : p % 4 = 3), Bchi_eq_neg_h1 p hp7,
    he, chiP_four_eq_one p hp2, chiP_natCast_zmod' p 2]
  by_cases hp8 : p % 8 = 3
  · have hg : (GiriFreq.gamma p 8 2 : ℚ) = 0 := by
      rw [OctalQuarter2.gamma_eight_two_3mod8 p hp8]; norm_num
    have hgc : (GiriFreq.gamma p 8 2 : ℂ) = 0 := by
      have h := congrArg (fun q : ℚ => (q : ℂ)) hg
      push_cast at h
      exact h
    have hc2v : ((GiriFreq.chi p 2 : ℚ) : ℂ) = -1 := by
      rw [OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]; norm_num
    rw [hgc, hc2v]; push_cast; ring
  · have hp8' : p % 8 = 7 :=
      OctalQuarter2.mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) hp8
    have hg := OctalQuarter2.gamma_eight_two_7mod8 p hp8' hp7
    have hgc : (GiriFreq.gamma p 8 2 : ℂ) = ((BerndtPilot2.h1 p : ℚ) : ℂ) := by
      have h := congrArg (fun q : ℚ => (q : ℂ)) hg
      push_cast at h
      exact h
    have hc2v : ((GiriFreq.chi p 2 : ℚ) : ℂ) = 1 := by
      rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8']; norm_num
    rw [hgc, hc2v]; push_cast; ring

-- ============================================================
-- §5. ЗАМКНУТЫЕ ВИДЫ ПРАВОЙ ЧАСТИ (B1) И РЕДУКЦИЯ Th 8.1/7.1
-- ============================================================

/-- Замкнутый вид (B1) при b = 5, k = 1 (= `[(5−χ(5))h₁ − h₅]/4`). -/
lemma eb5_one_eval (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((5 : ℕ) : ZMod p) / (4 : ℂ)) *
        ((1 : MulChar (ZMod 5) ℂ) (((1 * p : ℕ)) : ZMod 5)
            * BchiPsi5_zero p
          + (OctalSpike.chiP 5) (((1 * p : ℕ)) : ZMod 5)
            * BerndtPilot4.BchiPsi5 p)
      = (((((5 - (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p
          - BerndtPilot3.h5 p) / 4 : ℚ)) : ℂ) := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hp3' : p % 4 = 3 := Fact.out
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3'
  have he5 : (1 : MulChar (ZMod 5) ℂ) (((1 * p : ℕ)) : ZMod 5) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime (prime_coprime_five p hp5)
  have hswap : (OctalSpike.chiP 5) (((1 * p : ℕ)) : ZMod 5) =
      ((GiriFreq.chi p 5 : ℚ) : ℂ) := by
    rw [Nat.one_mul, chiP_five_swap p hp2 hp5, chiP_natCast_zmod']
  rw [BchiPsi5_zero_eq p (Fact.out : p % 4 = 3), BerndtPilot4.BchiPsi_five_eq_neg_h2 p,
    Bchi_eq_neg_h1 p hp7, he5, hswap, chiP_natCast_zmod' p 5]
  rcases chi_value_cases p (not_dvd_five_of_ne p hp5) with h5v | h5v <;>
    · rw [h5v]; push_cast; ring

/-- Замкнутый вид (B1) при b = 5, k = 2 (= `[(5−χ(5))h₁ + h₅]/4`). -/
lemma eb5_two_eval (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((5 : ℕ) : ZMod p) / (4 : ℂ)) *
        ((1 : MulChar (ZMod 5) ℂ) (((2 * p : ℕ)) : ZMod 5)
            * BchiPsi5_zero p
          + (OctalSpike.chiP 5) (((2 * p : ℕ)) : ZMod 5)
            * BerndtPilot4.BchiPsi5 p)
      = (((((5 - (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p
          + BerndtPilot3.h5 p) / 4 : ℚ)) : ℂ) := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hp3' : p % 4 = 3 := Fact.out
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3'
  have he5 : (1 : MulChar (ZMod 5) ℂ) (((2 * p : ℕ)) : ZMod 5) = 1 :=
    one_mulChar_natCast_of_coprime (by
      rw [Nat.coprime_comm, Nat.coprime_mul_iff_right]
      exact ⟨(by decide : Nat.Coprime 5 2),
        (Nat.coprime_comm).mpr (prime_coprime_five p hp5)⟩)
  have hswap : (OctalSpike.chiP 5) (((2 * p : ℕ)) : ZMod 5) =
      -((GiriFreq.chi p 5 : ℚ) : ℂ) := by
    rw [Nat.cast_mul, map_mul, chiP_five_two, chiP_five_swap p hp2 hp5,
      chiP_natCast_zmod']
    ring
  rw [BchiPsi5_zero_eq p (Fact.out : p % 4 = 3), BerndtPilot4.BchiPsi_five_eq_neg_h2 p,
    Bchi_eq_neg_h1 p hp7, he5, hswap, chiP_natCast_zmod' p 5]
  rcases chi_value_cases p (not_dvd_five_of_ne p hp5) with h5v | h5v <;>
    · rw [h5v]; push_cast; ring

/-- Замкнутый вид (B1) при b = 10, k = 1 (произведение-форма χ(10) = χ(2)χ(5)). -/
lemma eb10_one_eval (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((10 : ℕ) : ZMod p) / (4 : ℂ)) *
        (BerndtPilot5.e10c (((1 * p : ℕ)) : ZMod 10) * BerndtPilot5.BchiPsi10_zero p
          + BerndtPilot5.chi5lift10 (((1 * p : ℕ)) : ZMod 10)
            * BerndtPilot5.BchiPsi10_five p)
      = ((((3 + (GiriFreq.chi p 2 : ℚ) + (GiriFreq.chi p 5 : ℚ)
            - (GiriFreq.chi p 2 : ℚ) * (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p
          - (1 + (GiriFreq.chi p 2 : ℚ)) * BerndtPilot3.h5 p) / 4 : ℚ) : ℂ) := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hp3' : p % 4 = 3 := Fact.out
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3'
  have hcop : Nat.Coprime p 10 := prime_coprime_ten p hp2 hp5
  have he10 : BerndtPilot5.e10c (((1 * p : ℕ)) : ZMod 10) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime hcop
  have hlift : BerndtPilot5.chi5lift10 (((1 * p : ℕ)) : ZMod 10) =
      ((GiriFreq.chi p 5 : ℚ) : ℂ) := by
    rw [Nat.one_mul, BerndtPilot5.chi5lift10_apply
        ((ZMod.isUnit_iff_coprime p 10).mpr hcop),
      chiP_five_swap p hp2 hp5, chiP_natCast_zmod']
  rw [BerndtPilot5.BchiPsi10_zero_eq p (Fact.out : p % 4 = 3),
    BerndtPilot5.BchiPsi10_five_eq p (Fact.out : p % 4 = 3),
    BerndtPilot4.BchiPsi_five_eq_neg_h2 p, Bchi_eq_neg_h1 p hp7,
    he10, hlift, chiP_natCast_zmod' p 10, chiP_five_two,
    chiP_natCast_zmod' p 2, chiP_natCast_zmod' p 5, BerndtPilot3.chi_ten_eq_mul_q p]
  push_cast
  rcases chi_value_cases p (not_dvd_two_of_ne p hp2) with h2v | h2v <;>
  rcases chi_value_cases p (not_dvd_five_of_ne p hp5) with h5v | h5v <;>
  rw [h2v, h5v] <;> push_cast <;> ring

/-- Замкнутый вид (B1) при b = 10, k = 3. -/
lemma eb10_three_eval (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    -(VarianceTh2.Bchi p (OctalSpike.chiP p))
      + ((OctalSpike.chiP p) ((10 : ℕ) : ZMod p) / (4 : ℂ)) *
        (BerndtPilot5.e10c (((3 * p : ℕ)) : ZMod 10) * BerndtPilot5.BchiPsi10_zero p
          + BerndtPilot5.chi5lift10 (((3 * p : ℕ)) : ZMod 10)
            * BerndtPilot5.BchiPsi10_five p)
      = ((((3 + (GiriFreq.chi p 2 : ℚ) + (GiriFreq.chi p 5 : ℚ)
            - (GiriFreq.chi p 2 : ℚ) * (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p
          + (1 + (GiriFreq.chi p 2 : ℚ)) * BerndtPilot3.h5 p) / 4 : ℚ) : ℂ) := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hp3' : p % 4 = 3 := Fact.out
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3'
  have hcop : Nat.Coprime p 10 := prime_coprime_ten p hp2 hp5
  have hcop3 : Nat.Coprime (3 * p) 10 := by
    rw [Nat.coprime_comm, Nat.coprime_mul_iff_right]
    exact ⟨(by decide : Nat.Coprime 10 3), (Nat.coprime_comm).mpr hcop⟩
  have he10 : BerndtPilot5.e10c (((3 * p : ℕ)) : ZMod 10) = 1 :=
    one_mulChar_natCast_of_coprime hcop3
  have hlift : BerndtPilot5.chi5lift10 (((3 * p : ℕ)) : ZMod 10) =
      -((GiriFreq.chi p 5 : ℚ) : ℂ) := by
    rw [BerndtPilot5.chi5lift10_apply ((ZMod.isUnit_iff_coprime (3 * p) 10).mpr hcop3),
      Nat.cast_mul, map_mul, chiP_five_three, chiP_five_swap p hp2 hp5,
      chiP_natCast_zmod']
    ring
  rw [BerndtPilot5.BchiPsi10_zero_eq p (Fact.out : p % 4 = 3),
    BerndtPilot5.BchiPsi10_five_eq p (Fact.out : p % 4 = 3),
    BerndtPilot4.BchiPsi_five_eq_neg_h2 p, Bchi_eq_neg_h1 p hp7,
    he10, hlift, chiP_natCast_zmod' p 10, chiP_five_two,
    chiP_natCast_zmod' p 2, chiP_natCast_zmod' p 5, BerndtPilot3.chi_ten_eq_mul_q p]
  push_cast
  rcases chi_value_cases p (not_dvd_two_of_ne p hp2) with h2v | h2v <;>
  rcases chi_value_cases p (not_dvd_five_of_ne p hp5) with h5v | h5v <;>
  rw [h2v, h5v] <;> push_cast <;> ring

-- γ-координаты базы 10 из E-блока ----------------------------------------

/-- `γ_{10,1}` из `EB10 1` (Th 8.1, первая координата). -/
theorem gamma_ten_one_of_EB (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EB10 1 p) :
    (GiriFreq.gamma p 10 1 : ℚ) =
      ((3 + (GiriFreq.chi p 2 : ℚ) + (GiriFreq.chi p 5 : ℚ)
          - (GiriFreq.chi p 10 : ℚ)) * BerndtPilot3.h1 p
        - (1 + (GiriFreq.chi p 2 : ℚ)) * BerndtPilot3.h5 p) / 4 := by
  have key := h
  unfold EB10 at key
  have hgoal : ((GiriFreq.gamma p 10 1 : ℚ) : ℂ) =
      ((((3 + (GiriFreq.chi p 2 : ℚ) + (GiriFreq.chi p 5 : ℚ)
            - (GiriFreq.chi p 10 : ℚ)) * BerndtPilot3.h1 p
          - (1 + (GiriFreq.chi p 2 : ℚ)) * BerndtPilot3.h5 p) / 4 : ℚ) : ℂ) := by
    rw [show ((GiriFreq.gamma p 10 1 : ℚ) : ℂ) = (GiriFreq.gamma p 10 1 : ℂ) by
      push_cast; ring, key]
    rw [eb10_one_eval p hp7]
    congr 1
    rw [BerndtPilot3.chi_ten_eq_mul_q p]
  exact_mod_cast hgoal

/-- `γ_{10,3}` из `EB10 3`. -/
theorem gamma_ten_three_of_EB (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EB10 3 p) :
    (GiriFreq.gamma p 10 3 : ℚ) =
      ((3 + (GiriFreq.chi p 2 : ℚ) + (GiriFreq.chi p 5 : ℚ)
          - (GiriFreq.chi p 10 : ℚ)) * BerndtPilot3.h1 p
        + (1 + (GiriFreq.chi p 2 : ℚ)) * BerndtPilot3.h5 p) / 4 := by
  have key := h
  unfold EB10 at key
  have hgoal : ((GiriFreq.gamma p 10 3 : ℚ) : ℂ) =
      ((((3 + (GiriFreq.chi p 2 : ℚ) + (GiriFreq.chi p 5 : ℚ)
            - (GiriFreq.chi p 10 : ℚ)) * BerndtPilot3.h1 p
          + (1 + (GiriFreq.chi p 2 : ℚ)) * BerndtPilot3.h5 p) / 4 : ℚ) : ℂ) := by
    rw [show ((GiriFreq.gamma p 10 3 : ℚ) : ℂ) = (GiriFreq.gamma p 10 3 : ℂ) by
      push_cast; ring, key]
    rw [eb10_three_eval p hp7]
    congr 1
    rw [BerndtPilot3.chi_ten_eq_mul_q p]
  exact_mod_cast hgoal

/-- `γ_{5,1}` из `EB5 1`. -/
theorem gamma_five_one_of_EB (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EB5 1 p) :
    (GiriFreq.gamma p 5 1 : ℚ) =
      ((5 - (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p - BerndtPilot3.h5 p) / 4 := by
  have key := h
  unfold EB5 at key
  have hgoal : ((GiriFreq.gamma p 5 1 : ℚ) : ℂ) =
      ((((5 - (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p
          - BerndtPilot3.h5 p) / 4 : ℚ) : ℂ) := by
    rw [show ((GiriFreq.gamma p 5 1 : ℚ) : ℂ) = (GiriFreq.gamma p 5 1 : ℂ) by
      push_cast; ring, key]
    exact eb5_one_eval p hp7
  exact_mod_cast hgoal

/-- `γ_{5,2}` из `EB5 2`. -/
theorem gamma_five_two_of_EB (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EB5 2 p) :
    (GiriFreq.gamma p 5 2 : ℚ) =
      ((5 - (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p + BerndtPilot3.h5 p) / 4 := by
  have key := h
  unfold EB5 at key
  have hgoal : ((GiriFreq.gamma p 5 2 : ℚ) : ℂ) =
      ((((5 - (GiriFreq.chi p 5 : ℚ)) * BerndtPilot3.h1 p
          + BerndtPilot3.h5 p) / 4 : ℚ) : ℂ) := by
    rw [show ((GiriFreq.gamma p 5 2 : ℚ) : ℂ) = (GiriFreq.gamma p 5 2 : ℂ) by
      push_cast; ring, key]
    exact eb5_two_eval p hp7
  exact_mod_cast hgoal

-- γ-координаты базы 8 из E-блока ----------------------------------------

/-- `γ_{8,1} = (6h₁−h₂)/4` (ветвь H8, p ≡ 3 mod 8) из `EB8 1`. -/
theorem gamma_eight_one_h8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 3) (h : EB8 1 p) :
    (GiriFreq.gamma p 8 1 : ℚ) =
      (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((1 * p : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.one_mul, BerndtPilot5.e8c_natCast, if_pos (not_two_dvd_of_ne p hp2)]
  have hc8 : (OctalSpike.chiP p) ((8 : ℕ) : ZMod p) = -1 := by
    rw [chiP_eight_eq_chiP_two p hp2, chiP_two_three p hp8]
  have h88 : K2pFinal.chi8C (((1 * p : ℕ)) : ZMod 8) = -1 := by
    rw [chi8C_mul, chi8C_one, chi8C_p_three p hp8]
    ring
  have key := h
  unfold EB8 at key
  have hgoal : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ) =
      ((((6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 : ℚ)) : ℂ) := by
    rw [show ((GiriFreq.gamma p 8 1 : ℚ) : ℂ) = (GiriFreq.gamma p 8 1 : ℂ) by
      push_cast; ring, key]
    rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3),
      BerndtPilot4.BchiPsi_eight_eq_neg_h2 p, Bchi_eq_neg_h1 p hp7,
      he8, hc8, h88, chiP_two_three p hp8]
    push_cast
    ring
  exact_mod_cast hgoal

/-- `γ_{8,3} = (6h₁+h₂)/4` (ветвь H8) из `EB8 3`. -/
theorem gamma_eight_three_h8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 3) (h : EB8 3 p) :
    (GiriFreq.gamma p 8 3 : ℚ) =
      (6 * BerndtPilot2.h1 p + BerndtPilot2.h2 p) / 4 := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) = 1 := by
    rw [BerndtPilot5.e8c_natCast,
      if_pos (not_two_dvd_mul (by norm_num : ¬ (2 ∣ 3)) (not_two_dvd_of_ne p hp2))]
  have hc8 : (OctalSpike.chiP p) ((8 : ℕ) : ZMod p) = -1 := by
    rw [chiP_eight_eq_chiP_two p hp2, chiP_two_three p hp8]
  have h88 : K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) = 1 := by
    rw [chi8C_mul, chi8C_three, chi8C_p_three p hp8]
    ring
  have key := h
  unfold EB8 at key
  have hgoal : ((GiriFreq.gamma p 8 3 : ℚ) : ℂ) =
      ((((6 * BerndtPilot2.h1 p + BerndtPilot2.h2 p) / 4 : ℚ)) : ℂ) := by
    rw [show ((GiriFreq.gamma p 8 3 : ℚ) : ℂ) = (GiriFreq.gamma p 8 3 : ℂ) by
      push_cast; ring, key]
    rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3),
      BerndtPilot4.BchiPsi_eight_eq_neg_h2 p, Bchi_eq_neg_h1 p hp7,
      he8, hc8, h88, chiP_two_three p hp8]
    push_cast
    ring
  exact_mod_cast hgoal

/-- `γ_{8,1} = h₁−h₂/4` (ветвь Th.3, p ≡ 7 mod 8) из `EB8 1`. -/
theorem gamma_eight_one_th3 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 7) (h : EB8 1 p) :
    (GiriFreq.gamma p 8 1 : ℚ) =
      BerndtPilot2.h1 p - BerndtPilot2.h2 p / 4 := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((1 * p : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.one_mul, BerndtPilot5.e8c_natCast, if_pos (not_two_dvd_of_ne p hp2)]
  have hc8 : (OctalSpike.chiP p) ((8 : ℕ) : ZMod p) = 1 := by
    rw [chiP_eight_eq_chiP_two p hp2, chiP_two_seven p hp8]
  have h88 : K2pFinal.chi8C (((1 * p : ℕ)) : ZMod 8) = 1 := by
    rw [chi8C_mul, chi8C_one, chi8C_p_seven p hp8]
    ring
  have key := h
  unfold EB8 at key
  have hgoal : ((GiriFreq.gamma p 8 1 : ℚ) : ℂ) =
      (((BerndtPilot2.h1 p - BerndtPilot2.h2 p / 4 : ℚ)) : ℂ) := by
    rw [show ((GiriFreq.gamma p 8 1 : ℚ) : ℂ) = (GiriFreq.gamma p 8 1 : ℂ) by
      push_cast; ring, key]
    rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3),
      BerndtPilot4.BchiPsi_eight_eq_neg_h2 p, Bchi_eq_neg_h1 p hp7,
      he8, hc8, h88, chiP_two_seven p hp8]
    push_cast
    ring
  exact_mod_cast hgoal

/-- `γ_{8,3} = h₁+h₂/4` (ветвь Th.3) из `EB8 3`. -/
theorem gamma_eight_three_th3 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 7) (h : EB8 3 p) :
    (GiriFreq.gamma p 8 3 : ℚ) =
      BerndtPilot2.h1 p + BerndtPilot2.h2 p / 4 := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have he8 : BerndtPilot5.e8c (((3 * p : ℕ)) : ZMod 8) = 1 := by
    rw [BerndtPilot5.e8c_natCast,
      if_pos (not_two_dvd_mul (by norm_num : ¬ (2 ∣ 3)) (not_two_dvd_of_ne p hp2))]
  have hc8 : (OctalSpike.chiP p) ((8 : ℕ) : ZMod p) = 1 := by
    rw [chiP_eight_eq_chiP_two p hp2, chiP_two_seven p hp8]
  have h88 : K2pFinal.chi8C (((3 * p : ℕ)) : ZMod 8) = -1 := by
    rw [chi8C_mul, chi8C_three, chi8C_p_seven p hp8]
    ring
  have key := h
  unfold EB8 at key
  have hgoal : ((GiriFreq.gamma p 8 3 : ℚ) : ℂ) =
      (((BerndtPilot2.h1 p + BerndtPilot2.h2 p / 4 : ℚ)) : ℂ) := by
    rw [show ((GiriFreq.gamma p 8 3 : ℚ) : ℂ) = (GiriFreq.gamma p 8 3 : ℂ) by
      push_cast; ring, key]
    rw [BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3),
      BerndtPilot4.BchiPsi_eight_eq_neg_h2 p, Bchi_eq_neg_h1 p hp7,
      he8, hc8, h88, chiP_two_seven p hp8]
    push_cast
    ring
  exact_mod_cast hgoal

-- Сборка ----------------------------------------------------------------

/-- **Th 8.1 ИЗ E-БЛОКА**: `BerndtTh81_b10` следует из шести точек (B1)
(здесь используются `EB5 1`, `EB5 2`, `EB10 1`, `EB10 3`; γ_{10,5} — наша P1,
γ_{10,2}/γ_{10,4} — редукция (B4) к базе 5). -/
theorem berndtTh81_b10_of_eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EBAssembly p) : BerndtPilot3.BerndtTh81_b10 p := by
  refine ⟨gamma_ten_one_of_EB p hp7 h.2.2.2.2.1, ?_,
    gamma_ten_three_of_EB p hp7 h.2.2.2.2.2, ?_,
    BerndtPilot3.gamma_ten_five_p1 p hp7⟩
  · rw [BerndtPilot3.gamma_ten_two_reduce p]
    exact gamma_five_one_of_EB p hp7 h.1
  · rw [BerndtPilot3.gamma_ten_four_reduce p]
    exact gamma_five_two_of_EB p hp7 h.2.1

/-- **Th 7.1 ИЗ E-БЛОКА**: `BerndtTh71_b8` следует из точек `EB8 1`, `EB8 3`
(γ_{8,2}/γ_{8,4} — наши P2/P1). -/
theorem berndtTh71_b8_of_eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EBAssembly p) : BerndtPilot2.BerndtTh71_b8 p := by
  constructor
  · intro hp8
    exact ⟨gamma_eight_one_h8 p hp7 hp8 h.2.2.1,
      by rw [OctalQuarter2.gamma_eight_two_3mod8 p hp8]; norm_num,
      gamma_eight_three_h8 p hp7 hp8 h.2.2.2.1,
      OctalQuarter.gamma_eight_four_3mod8 p hp8 hp7⟩
  · intro hp8
    exact ⟨gamma_eight_one_th3 p hp7 hp8 h.2.2.1,
      OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7,
      gamma_eight_three_th3 p hp7 hp8 h.2.2.2.1,
      OctalQuarter.gamma_eight_four_7mod8 p hp8 hp7⟩

/-- 🎯 **РЕДУКЦИЯ**: Th 8.1 и Th 7.1 следуют из шести точек E-блока (B1). -/
theorem main_goals_of_eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EBAssembly p) :
    BerndtPilot3.BerndtTh81_b10 p ∧ BerndtPilot2.BerndtTh71_b8 p :=
  ⟨berndtTh81_b10_of_eblock p hp7 h, berndtTh71_b8_of_eblock p hp7 h⟩

-- Витрины: δ-векторы из E-блока (через готовые потребители pilot2/pilot3) -----

/-- **ВИТРИНА (Th 8.1, Th.1/3 mod 8)**: δ-вектор из E-блока. -/
theorem delta_ten_th1_three_of_eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBAssembly p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (GiriFreq.delta p 10 0 : ℚ) = 0 ∧
      (GiriFreq.delta p 10 1 : ℚ) = (6 * BerndtPilot3.h1 p - BerndtPilot3.h5 p) / 4 ∧
      (GiriFreq.delta p 10 2 : ℚ) = (-6 * BerndtPilot3.h1 p + BerndtPilot3.h5 p) / 4 ∧
      (GiriFreq.delta p 10 3 : ℚ) = (6 * BerndtPilot3.h1 p + BerndtPilot3.h5 p) / 4 ∧
      (GiriFreq.delta p 10 4 : ℚ) = (6 * BerndtPilot3.h1 p - BerndtPilot3.h5 p) / 4 :=
  BerndtPilot3.delta_ten_th1_three p (berndtTh81_b10_of_eblock p hp7 h) hp8 hord

/-- **ВИТРИНА (Th 7.1, H8)**: H8-вектор δ из E-блока. -/
theorem delta_eight_h8_of_eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EBAssembly p) (hp8 : p % 8 = 3) :
    (GiriFreq.delta p 8 0 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 ∧
      (GiriFreq.delta p 8 1 : ℚ) = (-6 * BerndtPilot2.h1 p + BerndtPilot2.h2 p) / 4 ∧
      (GiriFreq.delta p 8 2 : ℚ) = (6 * BerndtPilot2.h1 p + BerndtPilot2.h2 p) / 4 ∧
      (GiriFreq.delta p 8 3 : ℚ) = (6 * BerndtPilot2.h1 p - BerndtPilot2.h2 p) / 4 :=
  BerndtPilot2.delta_eight_h8 p (berndtTh71_b8_of_eblock p hp7 h) hp8 hp7

-- ============================================================
-- §6. ВИТРИНЫ: ЧИСЛОВЫЕ ИНСТАНСЫ EB2/EB4
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА: E-блок при b = 2 доказан для p = 7. -/
theorem EB2_seven : EB2 7 := EB2_holds 7 (by norm_num)

/-- ВИТРИНА: E-блок при b = 2 доказан для p = 11. -/
theorem EB2_eleven : EB2 11 := EB2_holds 11 (by norm_num)

/-- ВИТРИНА: E-блок при b = 2 доказан для p = 19. -/
theorem EB2_nineteen : EB2 19 := EB2_holds 19 (by norm_num)

/-- ВИТРИНА: E-блок при b = 2 доказан для p = 31. -/
theorem EB2_thirtyone : EB2 31 := EB2_holds 31 (by norm_num)

/-- ВИТРИНА: E-блок при b = 4 доказан для p = 7 (через P2: γ_{8,2} = h₁). -/
theorem EB4_seven : EB4 7 := EB4_holds 7 (by norm_num)

/-- ВИТРИНА: E-блок при b = 4 доказан для p = 11 (через P2: γ_{8,2} = 0). -/
theorem EB4_eleven : EB4 11 := EB4_holds 11 (by norm_num)

/-- ВИТРИНА: E-блок при b = 4 доказан для p = 23. -/
theorem EB4_twentythree : EB4 23 := EB4_holds 23 (by norm_num)

end Showcases

-- ============================================================
-- §7. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms BerndtPilot6.Bchi_eq_neg_h1
#print axioms BerndtPilot6.BchiPsi5_zero_eq
#print axioms BerndtPilot6.EB2_holds
#print axioms BerndtPilot6.EB4_holds
#print axioms BerndtPilot6.main_goals_of_eblock

-- ============================================================
-- §8. ВИТРИНЫ REDO (BERNDT-6-REDO): ЯДЕРНЫЕ ИНСТАНСЫ E-БЛОКА
-- Все шесть точек EBAssembly доказаны ядром для p = 7 и p = 67;
-- вместе с main_goals_of_eblock это даёт сквозной конвейер
-- EBAssembly ⇒ Th 8.1/Th 7.1 в этих точках.
-- ============================================================

section EblockKernel

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

-- ------ значения характеров и B-чисел при p = 7 ------------------------------

/-- χ₇(5) = −1. -/
private lemma chi_seven_five : (OctalSpike.chiP 7) ((5 : ℕ) : ZMod 7) = -1 := by
  rw [chiP_natCast_zmod, show GiriFreq.chi 7 5 = -1 by decide]
  norm_num

/-- χ₇(8) = χ₇(2) = 1. -/
private lemma chi_seven_eight : (OctalSpike.chiP 7) ((8 : ℕ) : ZMod 7) = 1 := by
  rw [chiP_natCast_zmod, show GiriFreq.chi 7 8 = 1 by decide]
  norm_num

/-- χ₇(10) = χ₇(2)·χ₇(5) = −1. -/
private lemma chi_seven_ten : (OctalSpike.chiP 7) ((10 : ℕ) : ZMod 7) = -1 := by
  rw [chiP_natCast_zmod, show GiriFreq.chi 7 10 = -1 by decide]
  norm_num

/-- B_{χψ₀^{(5)}} при p = 7: `(1−χ(5))·B_χ = 2·(−1) = −2`. -/
private lemma BchiPsi5_zero_seven_redo : BchiPsi5_zero 7 = -2 := by
  have h1v : BerndtPilot2.h1 7 = 1 := OctalClose.h1_seven
  rw [BchiPsi5_zero_eq 7 (by norm_num), Bchi_eq_neg_h1 7 (by norm_num), h1v, chi_seven_five]
  norm_num

-- ------ шесть точек (B1) при p = 7 --------------------------------------------

/-- **ВИТРИНА p = 7:** точка E-блока (B1) при b = 5, k = 1 — доказана ядром. -/
theorem EB5_one_seven : EB5 1 7 := by
  have h1v : BerndtPilot2.h1 7 = 1 := OctalClose.h1_seven
  have hg : (GiriFreq.gamma 7 5 1 : ℂ) = 1 := by
    exact_mod_cast (show GiriFreq.gamma 7 5 1 = 1 by decide)
  have hB : BchiPsi5_zero 7 = -2 := BchiPsi5_zero_seven_redo
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) (((1 * 7 : ℕ)) : ZMod 5) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime 7 5)
  have hpsi5 : (OctalSpike.chiP 5) (((1 * 7 : ℕ)) : ZMod 5) = -1 := by
    rw [Nat.one_mul, OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB5
  rw [hg, Bchi_eq_neg_h1 7 (by norm_num), h1v, chi_seven_five, hB,
    BerndtPilot4.BchiPsi5_seven, hpsi0, hpsi5]
  norm_num

/-- **ВИТРИНА p = 7:** точка E-блока (B1) при b = 5, k = 2 — доказана ядром. -/
theorem EB5_two_seven : EB5 2 7 := by
  have h1v : BerndtPilot2.h1 7 = 1 := OctalClose.h1_seven
  have hg : (GiriFreq.gamma 7 5 2 : ℂ) = 2 := by
    exact_mod_cast (show GiriFreq.gamma 7 5 2 = 2 by decide)
  have hB : BchiPsi5_zero 7 = -2 := BchiPsi5_zero_seven_redo
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) (((2 * 7 : ℕ)) : ZMod 5) = 1 := by
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime (2 * 7) 5)
  have hpsi5 : (OctalSpike.chiP 5) (((2 * 7 : ℕ)) : ZMod 5) = 1 := by
    rw [OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB5
  rw [hg, Bchi_eq_neg_h1 7 (by norm_num), h1v, chi_seven_five, hB,
    BerndtPilot4.BchiPsi5_seven, hpsi0, hpsi5]
  norm_num

/-- **ВИТРИНА p = 7:** точка E-блока (B1) при b = 8, k = 1 — доказана ядром. -/
theorem EB8_one_seven : EB8 1 7 := by
  have h1v : BerndtPilot2.h1 7 = 1 := OctalClose.h1_seven
  have hg : (GiriFreq.gamma 7 8 1 : ℂ) = 0 := by
    exact_mod_cast (show GiriFreq.gamma 7 8 1 = 0 by decide)
  have hB0 : BerndtPilot5.BchiPsi8_zero 7 = 0 := BerndtPilot5.BchiPsi8_zero_seven
  have he : BerndtPilot5.e8c (((1 * 7 : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime 7 8)
  have h8 : K2pFinal.chi8C (((1 * 7 : ℕ)) : ZMod 8) = 1 := by
    rw [chi8C_mul 1 7, chi8C_one, chi8C_p_seven 7 (by norm_num : 7 % 8 = 7)]
    ring
  unfold EB8
  rw [hg, Bchi_eq_neg_h1 7 (by norm_num), h1v, chi_seven_eight, hB0,
    BerndtPilot4.BchiPsi8_seven, he, h8]
  norm_num

/-- **ВИТРИНА p = 7:** точка E-блока (B1) при b = 8, k = 3 — доказана ядром. -/
theorem EB8_three_seven : EB8 3 7 := by
  have h1v : BerndtPilot2.h1 7 = 1 := OctalClose.h1_seven
  have hg : (GiriFreq.gamma 7 8 3 : ℂ) = 2 := by
    exact_mod_cast (show GiriFreq.gamma 7 8 3 = 2 by decide)
  have hB0 : BerndtPilot5.BchiPsi8_zero 7 = 0 := BerndtPilot5.BchiPsi8_zero_seven
  have he : BerndtPilot5.e8c (((3 * 7 : ℕ)) : ZMod 8) = 1 := by
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime (3 * 7) 8)
  have h8 : K2pFinal.chi8C (((3 * 7 : ℕ)) : ZMod 8) = -1 := by
    rw [chi8C_mul 3 7, chi8C_three, chi8C_p_seven 7 (by norm_num : 7 % 8 = 7)]
    ring
  unfold EB8
  rw [hg, Bchi_eq_neg_h1 7 (by norm_num), h1v, chi_seven_eight, hB0,
    BerndtPilot4.BchiPsi8_seven, he, h8]
  norm_num

/-- **ВИТРИНА p = 7:** точка E-блока (B1) при b = 10, k = 1 — доказана ядром. -/
theorem EB10_one_seven : EB10 1 7 := by
  have h1v : BerndtPilot2.h1 7 = 1 := OctalClose.h1_seven
  have hg : (GiriFreq.gamma 7 10 1 : ℂ) = 0 := by
    exact_mod_cast (show GiriFreq.gamma 7 10 1 = 0 by decide)
  have hB10 : BerndtPilot5.BchiPsi10_zero 7 = 0 := BerndtPilot5.BchiPsi10_zero_seven
  have he : BerndtPilot5.e10c (((1 * 7 : ℕ)) : ZMod 10) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime 7 10)
  have hlift : BerndtPilot5.chi5lift10 (((1 * 7 : ℕ)) : ZMod 10) = -1 := by
    rw [Nat.one_mul]
    have hu : IsUnit ((7 : ℕ) : ZMod 10) :=
      (BerndtPilot5.isUnit_zmod_ten_iff 7).mpr ⟨by decide, by decide⟩
    rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB10
  rw [hg, Bchi_eq_neg_h1 7 (by norm_num), h1v, chi_seven_ten, hB10,
    BerndtPilot5.BchiPsi10_five_seven, he, hlift]
  norm_num

/-- **ВИТРИНА p = 7:** точка E-блока (B1) при b = 10, k = 3 — доказана ядром. -/
theorem EB10_three_seven : EB10 3 7 := by
  have h1v : BerndtPilot2.h1 7 = 1 := OctalClose.h1_seven
  have hg : (GiriFreq.gamma 7 10 3 : ℂ) = 2 := by
    exact_mod_cast (show GiriFreq.gamma 7 10 3 = 2 by decide)
  have hB10 : BerndtPilot5.BchiPsi10_zero 7 = 0 := BerndtPilot5.BchiPsi10_zero_seven
  have he : BerndtPilot5.e10c (((3 * 7 : ℕ)) : ZMod 10) = 1 := by
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime (3 * 7) 10)
  have hlift : BerndtPilot5.chi5lift10 (((3 * 7 : ℕ)) : ZMod 10) = 1 := by
    have hu : IsUnit ((21 : ℕ) : ZMod 10) :=
      (BerndtPilot5.isUnit_zmod_ten_iff 21).mpr ⟨by decide, by decide⟩
    show BerndtPilot5.chi5lift10 ((21 : ℕ) : ZMod 10) = 1
    rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB10
  rw [hg, Bchi_eq_neg_h1 7 (by norm_num), h1v, chi_seven_ten, hB10,
    BerndtPilot5.BchiPsi10_five_seven, he, hlift]
  norm_num

-- ------ значения характеров и B-чисел при p = 67 -----------------------------

/-- χ₆₇(5) = −1. -/
private lemma chi_sixtyseven_five : (OctalSpike.chiP 67) ((5 : ℕ) : ZMod 67) = -1 := by
  rw [chiP_natCast_zmod, show GiriFreq.chi 67 5 = -1 by decide]
  norm_num

/-- χ₆₇(8) = χ₆₇(2) = −1. -/
private lemma chi_sixtyseven_eight : (OctalSpike.chiP 67) ((8 : ℕ) : ZMod 67) = -1 := by
  rw [chiP_natCast_zmod, show GiriFreq.chi 67 8 = -1 by decide]
  norm_num

/-- χ₆₇(10) = χ₆₇(2)·χ₆₇(5) = 1. -/
private lemma chi_sixtyseven_ten : (OctalSpike.chiP 67) ((10 : ℕ) : ZMod 67) = 1 := by
  rw [chiP_natCast_zmod, show GiriFreq.chi 67 10 = 1 by decide]
  norm_num

/-- B_{χψ₀^{(5)}} при p = 67: `(1−χ(5))·B_χ = 2·(−1) = −2`. -/
private lemma BchiPsi5_zero_sixtyseven_redo : BchiPsi5_zero 67 = -2 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  rw [BchiPsi5_zero_eq 67 (by norm_num), Bchi_eq_neg_h1 67 (by norm_num), h1v,
    chi_sixtyseven_five]
  norm_num

/-- B_{χψ₀^{(8)}} при p = 67: `(1−χ(2))·B_χ = 2·(−1) = −2`. -/
private lemma BchiPsi8_zero_sixtyseven_redo : BerndtPilot5.BchiPsi8_zero 67 = -2 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  rw [BerndtPilot5.BchiPsi8_zero_eq 67 (by norm_num), Bchi_eq_neg_h1 67 (by norm_num), h1v,
    BerndtPilot5.chiP_sixtyseven_two]
  ring

/-- B_{χψ₀^{(10)}} при p = 67: `(1−χ(2))(1−χ(5))·B_χ = 4·(−1) = −4`. -/
private lemma BchiPsi10_zero_sixtyseven_redo : BerndtPilot5.BchiPsi10_zero 67 = -4 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  rw [BerndtPilot5.BchiPsi10_zero_eq 67 (by norm_num), Bchi_eq_neg_h1 67 (by norm_num), h1v,
    BerndtPilot5.chiP_sixtyseven_two, chi_sixtyseven_five]
  ring

-- ------ шесть точек (B1) при p = 67 -------------------------------------------

/-- **ВИТРИНА p = 67:** точка E-блока (B1) при b = 5, k = 1 — доказана ядром. -/
theorem EB5_one_sixtyseven : EB5 1 67 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  have hg : (GiriFreq.gamma 67 5 1 : ℂ) = -3 := by
    exact_mod_cast (show GiriFreq.gamma 67 5 1 = -3 by decide)
  have hB : BchiPsi5_zero 67 = -2 := BchiPsi5_zero_sixtyseven_redo
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) (((1 * 67 : ℕ)) : ZMod 5) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime 67 5)
  have hpsi5 : (OctalSpike.chiP 5) (((1 * 67 : ℕ)) : ZMod 5) = -1 := by
    rw [Nat.one_mul, OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB5
  rw [hg, Bchi_eq_neg_h1 67 (by norm_num), h1v, chi_sixtyseven_five, hB,
    BerndtPilot4.BchiPsi5_sixtyseven, hpsi0, hpsi5]
  norm_num

/-- **ВИТРИНА p = 67:** точка E-блока (B1) при b = 5, k = 2 — доказана ядром. -/
theorem EB5_two_sixtyseven : EB5 2 67 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  have hg : (GiriFreq.gamma 67 5 2 : ℂ) = 6 := by
    exact_mod_cast (show GiriFreq.gamma 67 5 2 = 6 by decide)
  have hB : BchiPsi5_zero 67 = -2 := BchiPsi5_zero_sixtyseven_redo
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) (((2 * 67 : ℕ)) : ZMod 5) = 1 := by
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime (2 * 67) 5)
  have hpsi5 : (OctalSpike.chiP 5) (((2 * 67 : ℕ)) : ZMod 5) = 1 := by
    rw [OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB5
  rw [hg, Bchi_eq_neg_h1 67 (by norm_num), h1v, chi_sixtyseven_five, hB,
    BerndtPilot4.BchiPsi5_sixtyseven, hpsi0, hpsi5]
  norm_num

/-- **ВИТРИНА p = 67:** точка E-блока (B1) при b = 8, k = 1 — доказана ядром. -/
theorem EB8_one_sixtyseven : EB8 1 67 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  have hg : (GiriFreq.gamma 67 8 1 : ℂ) = -2 := by
    exact_mod_cast (show GiriFreq.gamma 67 8 1 = -2 by decide)
  have hB0 : BerndtPilot5.BchiPsi8_zero 67 = -2 := BchiPsi8_zero_sixtyseven_redo
  have he : BerndtPilot5.e8c (((1 * 67 : ℕ)) : ZMod 8) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime 67 8)
  have h8 : K2pFinal.chi8C (((1 * 67 : ℕ)) : ZMod 8) = -1 := by
    rw [chi8C_mul 1 67, chi8C_one, chi8C_p_three 67 (by norm_num : 67 % 8 = 3)]
    ring
  unfold EB8
  rw [hg, Bchi_eq_neg_h1 67 (by norm_num), h1v, chi_sixtyseven_eight, hB0,
    BerndtPilot4.BchiPsi8_sixtyseven, he, h8]
  norm_num

/-- **ВИТРИНА p = 67:** точка E-блока (B1) при b = 8, k = 3 — доказана ядром. -/
theorem EB8_three_sixtyseven : EB8 3 67 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  have hg : (GiriFreq.gamma 67 8 3 : ℂ) = 5 := by
    exact_mod_cast (show GiriFreq.gamma 67 8 3 = 5 by decide)
  have hB0 : BerndtPilot5.BchiPsi8_zero 67 = -2 := BchiPsi8_zero_sixtyseven_redo
  have he : BerndtPilot5.e8c (((3 * 67 : ℕ)) : ZMod 8) = 1 := by
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime (3 * 67) 8)
  have h8 : K2pFinal.chi8C (((3 * 67 : ℕ)) : ZMod 8) = 1 := by
    rw [chi8C_mul 3 67, chi8C_three, chi8C_p_three 67 (by norm_num : 67 % 8 = 3)]
    ring
  unfold EB8
  rw [hg, Bchi_eq_neg_h1 67 (by norm_num), h1v, chi_sixtyseven_eight, hB0,
    BerndtPilot4.BchiPsi8_sixtyseven, he, h8]
  norm_num

/-- **ВИТРИНА p = 67:** точка E-блока (B1) при b = 10, k = 1 — доказана ядром. -/
theorem EB10_one_sixtyseven : EB10 1 67 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  have hg : (GiriFreq.gamma 67 10 1 : ℂ) = 0 := by
    exact_mod_cast (show GiriFreq.gamma 67 10 1 = 0 by decide)
  have hB10 : BerndtPilot5.BchiPsi10_zero 67 = -4 := BchiPsi10_zero_sixtyseven_redo
  have he : BerndtPilot5.e10c (((1 * 67 : ℕ)) : ZMod 10) = 1 := by
    rw [Nat.one_mul]
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime 67 10)
  have hlift : BerndtPilot5.chi5lift10 (((1 * 67 : ℕ)) : ZMod 10) = -1 := by
    rw [Nat.one_mul]
    have hu : IsUnit ((67 : ℕ) : ZMod 10) :=
      (BerndtPilot5.isUnit_zmod_ten_iff 67).mpr ⟨by decide, by decide⟩
    rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB10
  rw [hg, Bchi_eq_neg_h1 67 (by norm_num), h1v, chi_sixtyseven_ten, hB10,
    BerndtPilot5.BchiPsi10_five_sixtyseven, he, hlift]
  norm_num

/-- **ВИТРИНА p = 67:** точка E-блока (B1) при b = 10, k = 3 — доказана ядром. -/
theorem EB10_three_sixtyseven : EB10 3 67 := by
  have h1v : BerndtPilot2.h1 67 = 1 := OctalUltimate.h1_sixtyseven
  have hg : (GiriFreq.gamma 67 10 3 : ℂ) = 0 := by
    exact_mod_cast (show GiriFreq.gamma 67 10 3 = 0 by decide)
  have hB10 : BerndtPilot5.BchiPsi10_zero 67 = -4 := BchiPsi10_zero_sixtyseven_redo
  have he : BerndtPilot5.e10c (((3 * 67 : ℕ)) : ZMod 10) = 1 := by
    exact one_mulChar_natCast_of_coprime (by decide : Nat.Coprime (3 * 67) 10)
  have hlift : BerndtPilot5.chi5lift10 (((3 * 67 : ℕ)) : ZMod 10) = 1 := by
    have hu : IsUnit ((201 : ℕ) : ZMod 10) :=
      (BerndtPilot5.isUnit_zmod_ten_iff 201).mpr ⟨by decide, by decide⟩
    show BerndtPilot5.chi5lift10 ((201 : ℕ) : ZMod 10) = 1
    rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
    norm_num
  unfold EB10
  rw [hg, Bchi_eq_neg_h1 67 (by norm_num), h1v, chi_sixtyseven_ten, hB10,
    BerndtPilot5.BchiPsi10_five_sixtyseven, he, hlift]
  norm_num

-- ------ сборка витрин: EBAssembly и сквозной конвейер -------------------------

/-- **ЖИВАЯ ВИТРИНА: `EBAssembly 7`** — все шесть точек (B1) доказаны ядром. -/
theorem EBAssembly_seven : EBAssembly 7 :=
  ⟨EB5_one_seven, EB5_two_seven, EB8_one_seven, EB8_three_seven,
    EB10_one_seven, EB10_three_seven⟩

/-- **ЖИВАЯ ВИТРИНА: `EBAssembly 67`** — все шесть точек (B1) доказаны ядром. -/
theorem EBAssembly_sixtyseven : EBAssembly 67 :=
  ⟨EB5_one_sixtyseven, EB5_two_sixtyseven, EB8_one_sixtyseven, EB8_three_sixtyseven,
    EB10_one_sixtyseven, EB10_three_sixtyseven⟩

/-- **СКВОЗНОЙ КОНВЕЙЕР p = 7:** Th 8.1 (`BerndtTh81_b10`) из E-блока, доказанного ядром. -/
theorem BerndtTh81_b10_seven_via_EBAssembly : BerndtPilot3.BerndtTh81_b10 7 :=
  berndtTh81_b10_of_eblock 7 (by norm_num) EBAssembly_seven

/-- **СКВОЗНОЙ КОНВЕЙЕР p = 7:** Th 7.1 (`BerndtTh71_b8`) из E-блока, доказанного ядром. -/
theorem BerndtTh71_b8_seven_via_EBAssembly : BerndtPilot2.BerndtTh71_b8 7 :=
  berndtTh71_b8_of_eblock 7 (by norm_num) EBAssembly_seven

/-- **СКВОЗНОЙ КОНВЕЙЕР p = 67:** Th 8.1 из E-блока, доказанного ядром. -/
theorem BerndtTh81_b10_sixtyseven_via_EBAssembly : BerndtPilot3.BerndtTh81_b10 67 :=
  berndtTh81_b10_of_eblock 67 (by norm_num) EBAssembly_sixtyseven

/-- **СКВОЗНОЙ КОНВЕЙЕР p = 67:** Th 7.1 из E-блока, доказанного ядром. -/
theorem BerndtTh71_b8_sixtyseven_via_EBAssembly : BerndtPilot2.BerndtTh71_b8 67 :=
  berndtTh71_b8_of_eblock 67 (by norm_num) EBAssembly_sixtyseven

#print axioms BerndtPilot6.EB5_one_seven
#print axioms BerndtPilot6.EB8_three_seven
#print axioms BerndtPilot6.EB10_three_seven
#print axioms BerndtPilot6.EBAssembly_seven
#print axioms BerndtPilot6.EBAssembly_sixtyseven
#print axioms BerndtPilot6.BerndtTh81_b10_seven_via_EBAssembly
#print axioms BerndtPilot6.BerndtTh81_b10_sixtyseven_via_EBAssembly

end EblockKernel

end BerndtPilot6
