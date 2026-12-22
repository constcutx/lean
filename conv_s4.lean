import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime


/-!
# conv_s4.lean — ШАГ S4 свёртки Эйзенштейна–Лерха (conv_plan.md §1 S4, NL1–NL5, NL11–NL12)

Цель шага (пик сложности NL11/NL12):
```
p·E = (b+1)·S,  где
  E = Σ_{x∈Icc 1 (p−1)} χ(x)·⌊b·x/p⌋   (та же E, что в conv_s3.lean / s3_E)
  S = Σ_{x∈Icc 1 (p−1)} χ(x)·x          (сумма Дирихле; ср. dirichletSum в x_alt_hminus.lean,
                                         там та же сумма по Finset.range p — мост s4_S_eq_range)
  χ(x) = legendreSym p (x : ℤ) = (x/p),  условие: χ(b) = −1 (NL5).
```

Математика (из x_alt_theorem_proof.md, «доказательство свертки», случай k=1, χ = χ₂):
для r ∈ {1,…,p−1} точное равенство (NL1):  p·⌊b·r/p⌋ = b·r − (b·r mod p)
(= dr_mul_div_eq_sub_mod_int / cb0_term_floor_mod_eq). Умножаем на χ(r), суммируем:
```
p·E = b·S − Σ_{r∈Icc} χ(r)·(b·r mod p)                  (s4_pE_decomp + s4_split)
```
Вторая сумма — перестановка y = (b·r) mod p (биекция Icc 1 (p−1), т.к. gcd(b,p)=1):
r ≡ b⁻¹·y (mod p) ⟹ χ(r) = χ(b)·χ(y) (мультипликативность legendreSym.mul +
инвариантность χ к классу mod p + χ(b)² = 1) ⟹
```
Σ_{r∈Icc} χ(r)·(b·r mod p) = χ(b)·Σ_{y∈Icc} χ(y)·y = χ(b)·S   (s4_second = NL11)
```
Итог при χ(b) = −1 (s4_ls_base_neg, копия NL5): p·E = b·S − (−1)·S = (b+1)·S (s4_main = NL12).

САМОДОСТАТОЧНОСТЬ: import только Mathlib; namespace ConvS4; префиксы s4_.
Скопированные леммы (с комментарием-источником): NL1 (cb0_term_floor_mod_eq),
χ-классы (cb0_legendreSym_eq_of_zmod_eq / cb0_ls_mod_nat), ZMod-вспомогательные
(cb1_zmod_natCast_ne_zero / cb1_zmod_mod_natCast), NL5 (cb1_ls_base_neg + помощники).
-/

noncomputable section

open scoped BigOperators

namespace ConvS4

-- ============================================================
-- 0. МОДЕЛЬ: E, S и символ Лежандра на натуральных вычетах
-- ============================================================

/-- ls(x) := χ(x) = legendreSym p (x : ℤ) — символ Лежандра на ℕ-вычетах. -/
def s4_ls (p : ℕ) [Fact p.Prime] (x : ℕ) : ℤ := legendreSym p (x : ℤ)

/-- E = Σ_{x∈Icc 1 (p−1)} χ(x)·⌊b·x/p⌋ — свёртка (сумма Эйзенштейна); та же E,
что и s3_E в conv_s3.lean (там слагаемое записано как legendreSym p (x:ℤ)·⌊⌋ — то же). -/
def s4_E (p b : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) / p : ℕ) : ℤ)

/-- S = Σ_{x∈Icc 1 (p−1)} χ(x)·x — «сумма Дирихле» (без знака).
В x_alt_hminus.lean та же сумма записана по Finset.range p (dirichletSum);
слагаемое при x = 0 равно нулю — мост s4_S_eq_range ниже. -/
def s4_S (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (x : ℤ)

-- ============================================================
-- 1. КОПИИ ВСПОМОГАТЕЛЬНЫХ ЛЕММ (источники указаны; самодостаточность)
-- ============================================================

/-- (источник: digits_rests.lean, dr_mul_div_eq_sub_mod_int; conv_plan NL1)
p·⌊b·r/p⌋ = b·r − (b·r mod p) — точное равенство в ℤ (из Nat.div_add_mod).
ЯДРО шага S4a: позволяет заменить p·E на сумму χ(x)·(b·x − (b·x mod p)). -/
theorem s4_term_floor_mod_eq (p b r : ℕ) :
    (p : ℤ) * (((b * r) / p : ℕ) : ℤ) = ((b * r : ℕ) : ℤ) - (((b * r) % p : ℕ) : ℤ) := by
  have hnat : (b * r) % p + p * ((b * r) / p) = b * r := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using (Nat.div_add_mod (b * r) p)
  have hz : (((b * r) % p : ℕ) : ℤ) + (p : ℤ) * (((b * r) / p : ℕ) : ℤ)
      = ((b * r : ℕ) : ℤ) := by
    exact_mod_cast hnat
  omega

/-- (источник: conv_batch0.lean, cb0_legendreSym_eq_of_zmod_eq)
χ зависит только от класса по модулю p (a b : ℤ). -/
theorem s4_legendreSym_eq_of_zmod_eq (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [h]

/-- (источник: conv_batch1.lean, cb1_zmod_natCast_ne_zero)
Из Nat.Coprime b p (p простое) следует (b : ZMod p) ≠ 0. -/
theorem s4_zmod_natCast_ne_zero (p b : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (hcop : Nat.Coprime b p) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hv
  simp at hv
  have hpd : p ∣ b := Nat.dvd_of_mod_eq_zero hv
  have hpdg : p ∣ Nat.gcd b p := Nat.dvd_gcd hpd (dvd_refl p)
  have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hcop] using hpdg)
  omega

/-- (источник: conv_batch1.lean, cb1_zmod_mod_natCast)
Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p). -/
lemma s4_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- (источник: conv_batch0.lean, cb0_sum_Icc_eq_range)
Мост Icc 1 (p−1) ↔ range p при F 0 = 0: сумма по {1,…,p−1} равна сумме по {0,…,p−1}. -/
theorem s4_sum_Icc_eq_range (p : ℕ) (hp : 1 ≤ p) (F : ℕ → ℤ) (h0 : F 0 = 0) :
    (∑ r ∈ Finset.Icc 1 (p - 1), F r) = ∑ r ∈ Finset.range p, F r := by
  have hset : (Finset.range p : Finset ℕ) = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext r
    constructor
    · intro hmem
      have hrp : r < p := (Finset.mem_range.mp hmem)
      by_cases hr : r = 0
      · subst r
        simp
      · simp [hr]
        constructor
        · have hpos : 0 < r := Nat.pos_of_ne_zero hr
          omega
        · omega
    · intro hmem
      rw [Finset.mem_range]
      rcases (Finset.mem_insert.mp hmem) with h0mem | hicc
      · subst r
        omega
      · rw [Finset.mem_Icc] at hicc
        omega
  rw [hset]
  rw [Finset.sum_insert (by simp)]
  rw [h0]
  simp

-- ============================================================
-- 2. (S4a) s4_pE_decomp: (p:ℤ)·E = Σ χ(x)·(b·x − (b·x mod p))  [NL1]
-- ============================================================

theorem s4_pE_decomp (p b : ℕ) [Fact p.Prime] :
    (p : ℤ) * s4_E p b =
      ∑ x ∈ Finset.Icc 1 (p - 1),
        s4_ls p x * (((b * x : ℕ) : ℤ) - (((b * x) % p : ℕ) : ℤ)) := by
  unfold s4_E
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hd := s4_term_floor_mod_eq p b x
  calc
    (p : ℤ) * (s4_ls p x * (((b * x) / p : ℕ) : ℤ))
        = s4_ls p x * ((p : ℤ) * (((b * x) / p : ℕ) : ℤ)) := by ring
    _ = s4_ls p x * (((b * x : ℕ) : ℤ) - (((b * x) % p : ℕ) : ℤ)) := by rw [hd]

-- ============================================================
-- 3. (S4b) s4_split: Σ χ(x)·(b·x − mod) = b·Σ χ(x)·x − Σ χ(x)·(mod : ℤ)
-- ============================================================

theorem s4_split (p b : ℕ) [Fact p.Prime] :
    (∑ x ∈ Finset.Icc 1 (p - 1),
        s4_ls p x * (((b * x : ℕ) : ℤ) - (((b * x) % p : ℕ) : ℤ)))
      = (b : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (x : ℤ))
        - ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) % p : ℕ) : ℤ) := by
  calc
    (∑ x ∈ Finset.Icc 1 (p - 1),
        s4_ls p x * (((b * x : ℕ) : ℤ) - (((b * x) % p : ℕ) : ℤ)))
        = ∑ x ∈ Finset.Icc 1 (p - 1),
            (s4_ls p x * ((b * x : ℕ) : ℤ)
              - s4_ls p x * (((b * x) % p : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro x hx
          ring
    _ = (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * ((b * x : ℕ) : ℤ))
        - ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) % p : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib]
    _ = (b : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (x : ℤ))
        - ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) % p : ℕ) : ℤ) := by
          have hsum1 :
              (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * ((b * x : ℕ) : ℤ))
                = (b : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (x : ℤ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            rw [Nat.cast_mul]
            ring
          rw [hsum1]

-- ============================================================
-- 4. (S4a-первое) s4_first: Σ χ(x)·x = S; и сверка S с dirichletSum-формой
-- ============================================================

/-- Первая сумма из s4_split — это в точности S (по определению). -/
theorem s4_first (p : ℕ) [Fact p.Prime] :
    (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (x : ℤ)) = s4_S p := by
  rfl

/-- Сверка с dirichletSum (x_alt_hminus.lean): S = Σ_{a ∈ range p} χ(a)·a
(слагаемое a = 0 равно нулю: χ(0) = 0). -/
theorem s4_S_eq_range (p : ℕ) [Fact p.Prime] :
    s4_S p = ∑ a ∈ Finset.range p, s4_ls p a * (a : ℤ) := by
  have hp1 : 1 ≤ p := Nat.Prime.one_le (Fact.out : p.Prime)
  have h0 : s4_ls p 0 * (0 : ℤ) = 0 := by
    simp [s4_ls]
  calc
    s4_S p = ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (x : ℤ) := rfl
    _ = ∑ a ∈ Finset.range p, s4_ls p a * (a : ℤ) :=
          s4_sum_Icc_eq_range p hp1 (fun a => s4_ls p a * (a : ℤ)) h0

-- ============================================================
-- 5. (S4c) МУЛЬТИПЛИКАТИВНОСТЬ χ НА ВЫЧЕТАХ и распад χ(x) = χ(b)·χ((b·x)%p)
-- ============================================================

/-- χ зависит только от остатка: ls (x % p) = ls x (x : ℕ). -/
theorem s4_ls_mod (p : ℕ) [Fact p.Prime] (x : ℕ) :
    s4_ls p (x % p) = s4_ls p x := by
  unfold s4_ls
  apply s4_legendreSym_eq_of_zmod_eq (p := p)
  rw [Int.cast_natCast, Int.cast_natCast]
  rw [ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod x p

/-- ls мультипликативен на ℕ-вычетах: ls (m·n) = ls m · ls n. -/
theorem s4_ls_nat_mul (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    s4_ls p (m * n) = s4_ls p m * s4_ls p n := by
  unfold s4_ls
  rw [Nat.cast_mul]
  exact legendreSym.mul (p := p) (a := (m : ℤ)) (b := (n : ℤ))

/-- КЛЮЧЕВАЯ ТОЖДЕСТВО свёртки: для gcd(b,p)=1 при всех x
χ(x) = χ(b)·χ((b·x) mod p) (χ(b·x) = χ((b·x)%p) по классу; χ(b)² = 1). -/
theorem s4_ls_phi_eq (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (x : ℕ) :
    s4_ls p x = s4_ls p b * s4_ls p ((b * x) % p) := by
  classical
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hb0 : (b : ZMod p) ≠ 0 := s4_zmod_natCast_ne_zero p b hp2 hcop
  have hb0z : ((b : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    apply hb0
    exact_mod_cast hz
  have hsq : (s4_ls p b) ^ 2 = 1 := by
    simpa [s4_ls] using (legendreSym.sq_one (p := p) (a := (b : ℤ)) hb0z)
  calc
    s4_ls p x = (s4_ls p b) ^ 2 * s4_ls p x := by
      rw [hsq]
      ring
    _ = s4_ls p b * (s4_ls p b * s4_ls p x) := by ring
    _ = s4_ls p b * s4_ls p (b * x) := by rw [← s4_ls_nat_mul p b x]
    _ = s4_ls p b * s4_ls p ((b * x) % p) := by rw [← s4_ls_mod p (b * x)]

-- ============================================================
-- 6. БИЕКЦИЯ ВЫЧЕТОВ: φ(x) = (b·x) mod p переставляет Icc 1 (p−1)
-- ============================================================

/-- (b·x)%p ≠ 0 для 1 ≤ x ≤ p−1 при gcd(b,p)=1 (иначе p | b·x ⟹ p | b ∨ p | x). -/
theorem s4_phi_ne_zero (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) {x : ℕ}
    (hx1 : 1 ≤ x) (hxp : x ≤ p - 1) : (b * x) % p ≠ 0 := by
  classical
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hpb : ¬ p ∣ b := by
    intro hd
    have hpdg : p ∣ Nat.gcd b p := Nat.dvd_gcd hd (dvd_refl p)
    have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hcop] using hpdg)
    omega
  have hpx : ¬ p ∣ x := by
    intro hd
    have hxpos : 0 < x := by omega
    have hle : p ≤ x := Nat.le_of_dvd hxpos hd
    omega
  have hpbx : ¬ p ∣ b * x := by
    intro hd
    rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hd with hb | hx
    · exact hpb hb
    · exact hpx hx
  intro hz
  exact hpbx (Nat.dvd_of_mod_eq_zero hz)

/-- φ отображает Icc 1 (p−1) в себя. -/
theorem s4_phi_mem (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 (p - 1)) : (b * x) % p ∈ Finset.Icc 1 (p - 1) := by
  classical
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  rcases (Finset.mem_Icc.mp hx) with ⟨hx1, hx2⟩
  have hne : (b * x) % p ≠ 0 := s4_phi_ne_zero p b hcop hx1 hx2
  have hlt : (b * x) % p < p := Nat.mod_lt (b * x) hp0
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- φ инъективен на Icc 1 (p−1): (b·x₁)%p = (b·x₂)%p ⟹ x₁ = x₂
(сокращение на b ≠ 0 в поле ZMod p и восстановление x из val). -/
theorem s4_phi_inj (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) {x₁ x₂ : ℕ}
    (hx₁ : x₁ ∈ Finset.Icc 1 (p - 1)) (hx₂ : x₂ ∈ Finset.Icc 1 (p - 1))
    (h : (b * x₁) % p = (b * x₂) % p) : x₁ = x₂ := by
  classical
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hb0 : (b : ZMod p) ≠ 0 := s4_zmod_natCast_ne_zero p b hp2 hcop
  have hz0 := congrArg (fun t : ℕ => (t : ZMod p)) h
  rw [s4_zmod_mod_natCast p (b * x₁), s4_zmod_mod_natCast p (b * x₂)] at hz0
  rw [Nat.cast_mul, Nat.cast_mul] at hz0
  have hxy : (x₁ : ZMod p) = (x₂ : ZMod p) := mul_left_cancel₀ hb0 hz0
  have hv := congrArg ZMod.val hxy
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  rcases (Finset.mem_Icc.mp hx₁) with ⟨_, hx₁p⟩
  rcases (Finset.mem_Icc.mp hx₂) with ⟨_, hx₂p⟩
  have hlt₁ : x₁ < p := by omega
  have hlt₂ : x₂ < p := by omega
  rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hv
  exact hv

/-- φ сюръективен на Icc 1 (p−1): прообраз y — val((b : ZMod p)⁻¹·y). -/
theorem s4_phi_surj (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    ∀ y, y ∈ Finset.Icc 1 (p - 1) →
      ∃ x, x ∈ Finset.Icc 1 (p - 1) ∧ (b * x) % p = y := by
  classical
  intro y hy
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  rcases (Finset.mem_Icc.mp hy) with ⟨hy1, hy2⟩
  have hylt : y < p := by omega
  have hypos : 0 < y := by omega
  have hpd : ¬ p ∣ y := by
    intro hd
    have hle : p ≤ y := Nat.le_of_dvd hypos hd
    omega
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro hz
    exact hpd ((ZMod.natCast_eq_zero_iff y p).mp hz)
  have hb0 : (b : ZMod p) ≠ 0 := s4_zmod_natCast_ne_zero p b hp2 hcop
  let x0 : ZMod p := (b : ZMod p)⁻¹ * (y : ZMod p)
  have hx0 : x0 ≠ 0 := by
    dsimp [x0]
    exact mul_ne_zero (inv_ne_zero hb0) hy0
  let x : ℕ := x0.val
  refine ⟨x, ?_, ?_⟩
  · -- x ∈ Icc 1 (p−1)
    have hxv : x0.val ≠ 0 := by
      intro hv0
      apply hx0
      calc
        x0 = (x0.val : ZMod p) := (ZMod.natCast_zmod_val x0).symm
        _ = 0 := by rw [hv0]; norm_num
    have hxge1 : 1 ≤ x := by omega
    have hxlt : x < p := ZMod.val_lt x0
    exact Finset.mem_Icc.mpr ⟨hxge1, by omega⟩
  · -- (b·x) % p = y
    have hxdef : (x : ZMod p) = x0 := by
      dsimp [x]
      exact ZMod.natCast_zmod_val x0
    have hmain : (((b * x) % p : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
      calc
        (((b * x) % p : ℕ) : ZMod p) = ((b * x : ℕ) : ZMod p) :=
          s4_zmod_mod_natCast p (b * x)
        _ = (b : ZMod p) * (x : ZMod p) := by rw [Nat.cast_mul]
        _ = (b : ZMod p) * x0 := by rw [hxdef]
        _ = (b : ZMod p) * ((b : ZMod p)⁻¹ * (y : ZMod p)) := rfl
        _ = ((b : ZMod p) * (b : ZMod p)⁻¹) * (y : ZMod p) := by rw [← mul_assoc]
        _ = (y : ZMod p) := by rw [mul_inv_cancel₀ hb0, one_mul]
    have hv := congrArg ZMod.val hmain
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    have hltφ : (b * x) % p < p := Nat.mod_lt (b * x) hp0
    rw [Nat.mod_eq_of_lt hltφ, Nat.mod_eq_of_lt hylt] at hv
    exact hv

-- ============================================================
-- 7. (S4c/NL11) s4_second: Σ χ(x)·((b·x)%p : ℤ) = χ(b)·S
-- ============================================================

/-- Переиндексация: Σ_{x∈Icc} g((b·x)%p) = Σ_{y∈Icc} g y (биекция φ). -/
theorem s4_sum_bij_phi (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (∑ x ∈ Finset.Icc 1 (p - 1),
        s4_ls p ((b * x) % p) * (((b * x) % p : ℕ) : ℤ))
      = ∑ y ∈ Finset.Icc 1 (p - 1), s4_ls p y * (y : ℤ) := by
  classical
  exact Finset.sum_bij (s := Finset.Icc 1 (p - 1)) (t := Finset.Icc 1 (p - 1))
    (f := fun x : ℕ => s4_ls p ((b * x) % p) * (((b * x) % p : ℕ) : ℤ))
    (g := fun y : ℕ => s4_ls p y * (y : ℤ))
    (fun x hx => (b * x) % p)
    (by
      intro x hx
      exact s4_phi_mem p b hcop hx)
    (by
      intro x₁ hx₁ x₂ hx₂ h
      exact s4_phi_inj p b hcop hx₁ hx₂ h)
    (by
      intro y hy
      rcases s4_phi_surj p b hcop y hy with ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩)
    (by
      intro x hx
      rfl)

/-- Вторая сумма свёртки равна χ(b)·S:
Σ_{x∈Icc} χ(x)·((b·x)%p : ℤ) = χ(b)·Σ_{y∈Icc} χ(y)·(y : ℤ). -/
theorem s4_second (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) % p : ℕ) : ℤ))
      = s4_ls p b * s4_S p := by
  calc
    (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) % p : ℕ) : ℤ))
        = ∑ x ∈ Finset.Icc 1 (p - 1),
            s4_ls p b * (s4_ls p ((b * x) % p) * (((b * x) % p : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [s4_ls_phi_eq p b hcop x]
          ring
    _ = s4_ls p b * (∑ x ∈ Finset.Icc 1 (p - 1),
            s4_ls p ((b * x) % p) * (((b * x) % p : ℕ) : ℤ)) := by
          rw [Finset.mul_sum]
    _ = s4_ls p b * (∑ y ∈ Finset.Icc 1 (p - 1), s4_ls p y * (y : ℤ)) := by
          rw [s4_sum_bij_phi p b hcop]
    _ = s4_ls p b * s4_S p := by
          rw [s4_first p]

-- ============================================================
-- 8. (S4e/NL5) χ(b) = −1 для примитивного корня (копия cb1_ls_base_neg)
-- ============================================================

/-- (источник: conv_batch1.lean, cb1_p_lt_two_mul_pred) при p ≥ 7: p < 2·(p−1). -/
theorem s4_p_lt_two_mul_pred (p : ℕ) (hp : 7 ≤ p) : p < 2 * (p - 1) := by
  omega

/-- (источник: conv_batch1.lean, cb1_pred_not_dvd_half) при p ≥ 7 число p−1
не делит p/2. -/
theorem s4_pred_not_dvd_half (p : ℕ) (hp : 7 ≤ p) : ¬(p - 1) ∣ p / 2 := by
  intro hd
  have hpos : 0 < p / 2 := Nat.div_pos (le_trans (by norm_num : 2 ≤ 7) hp) (by norm_num)
  have hle : p - 1 ≤ p / 2 := Nat.le_of_dvd hpos hd
  have hle2 : 2 * (p - 1) ≤ 2 * (p / 2) := Nat.mul_le_mul_left 2 hle
  have hdiv : 2 * (p / 2) ≤ p := by
    have h : 2 * (p / 2) ≤ 2 * (p / 2) + p % 2 := Nat.le_add_right _ _
    simpa [Nat.div_add_mod p 2] using h
  have hle3 : 2 * (p - 1) ≤ p := le_trans hle2 hdiv
  exact (not_lt_of_ge hle3) (s4_p_lt_two_mul_pred p hp)

/-- (источник: conv_batch1.lean, cb1_ls_base_neg) NL5: символ Лежандра от
примитивного корня b (orderOf (b : ZMod p) = p−1) равен −1
(если бы ls b = 1, то по критерию Эйлера b^{(p−1)/2} = 1 и порядок делил бы
(p−1)/2 < p−1 — противоречие). Условие p ≡ 3 (mod 4) не требуется. -/
theorem s4_ls_base_neg (p b : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    legendreSym p (b : ℤ) = -1 := by
  have hb0 : (b : ZMod p) ≠ 0 := s4_zmod_natCast_ne_zero p b (by omega) hcop
  have hb0z : ((b : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    apply hb0
    exact_mod_cast hz
  have hone_or : legendreSym p (b : ℤ) = 1 ∨ legendreSym p (b : ℤ) = -1 :=
    legendreSym.eq_one_or_neg_one (p := p) (a := (b : ℤ)) hb0z
  cases hone_or
  · rename_i h
    exfalso
    have hc := legendreSym.eq_pow (p := p) (a := (b : ℤ))
    rw [h] at hc
    have hpow1 : (b : ZMod p) ^ (p / 2) = 1 := by
      simpa using hc.symm
    have hdvd : (p - 1) ∣ p / 2 := by
      rw [← hord]
      exact (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr hpow1
    exact s4_pred_not_dvd_half p hp hdvd
  · rename_i hneg
    exact hneg

-- ============================================================
-- 9. (S4f/NL12) s4_main: p·E = (b+1)·S при χ(b) = −1
-- ============================================================

/-- ГЛАВНАЯ ТЕОРЕМА ШАГА S4 (свёртка Эйзенштейна–Лерха, NL12):
(p : ℤ)·E = (b+1)·S при [Fact p.Prime], gcd(b,p)=1 и χ(b) = −1.
Цепочка: s4_pE_decomp → s4_split → s4_first → s4_second → χ(b) = −1 → ring. -/
theorem s4_main (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hχb : legendreSym p (b : ℤ) = -1) :
    (p : ℤ) * s4_E p b = ((b + 1 : ℕ) : ℤ) * s4_S p := by
  have hs4ls : s4_ls p b = -1 := by
    simpa [s4_ls] using hχb
  have hbc : (((b + 1 : ℕ) : ℤ)) = (b : ℤ) + 1 := by
    rw [Nat.cast_add]
    norm_num
  calc
    (p : ℤ) * s4_E p b
        = ∑ x ∈ Finset.Icc 1 (p - 1),
            s4_ls p x * (((b * x : ℕ) : ℤ) - (((b * x) % p : ℕ) : ℤ)) :=
          s4_pE_decomp p b
    _ = (b : ℤ) * (∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (x : ℤ))
        - ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) % p : ℕ) : ℤ) :=
          s4_split p b
    _ = (b : ℤ) * s4_S p
        - ∑ x ∈ Finset.Icc 1 (p - 1), s4_ls p x * (((b * x) % p : ℕ) : ℤ) := by
          rw [s4_first p]
    _ = (b : ℤ) * s4_S p - s4_ls p b * s4_S p := by
          rw [s4_second p b hcop]
    _ = (b : ℤ) * s4_S p - (-1 : ℤ) * s4_S p := by
          rw [hs4ls]
    _ = ((b + 1 : ℕ) : ℤ) * s4_S p := by
          rw [hbc]
          ring

/-- Версия s4_main с «порядковой» гипотезой hord (b — первообразный корень):
χ(b) = −1 выводится из cb1_ls_base_neg (копия NL5); нужен запас p ≥ 7. -/
theorem s4_main_of_order (p b : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    (p : ℤ) * s4_E p b = ((b + 1 : ℕ) : ℤ) * s4_S p := by
  exact s4_main p b hcop (s4_ls_base_neg p b hp7 hcop hord)

end ConvS4