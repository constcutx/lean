import Mathlib

/-!
conv_batch1.lean — волна 2 (res-e2), батч 1 свёртки Эйзенштейна–Лерха
(conv_plan.md, §2: NL2, NL5, NL8).

* NL2 (мост range ↔ Icc): переиндексация сумм между Finset.range n и
  Finset.Icc 1 n биекцией i ↦ i+1 (обе стороны), плюс ls 0 = 0 и сумма
  по Finset.range p с обнулённым нулевым слагаемым;
* NL5 (ls b = −1): символ Лежандра от примитивного корня b по модулю p
  (orderOf (b : ZMod p) = p−1) равен −1; условие p ≡ 3 (mod 4) не нужно
  (ZMod-версия через b^(p/2) = −1 приведена отдельно);
* NL8: умножение на ненулевой элемент ZMod p — биекция конечного типа
  (перестановка суммы по univ), инъективность степеней примитивного корня
  на [0, p−1) и InjOn вычетов r i = b^i mod p на range (p−1).

Файл самодостаточен: import только Mathlib, namespace ConvBatch1, префиксы cb1_.
-/

noncomputable section

namespace ConvBatch1

-- ============================================================
-- NL2: ls 0 = 0 и мосты range ↔ Icc
-- ============================================================

/-- ls (x : ℕ) : ℤ — символ Лежандра на натуральных вычетах. -/
def cb1_ls (p : ℕ) [Fact p.Prime] (x : ℕ) : ℤ := legendreSym p (x : ℤ)

/-- NL2: ls 0 = 0 (χ(0) = 0). -/
theorem cb1_ls_zero (p : ℕ) [Fact p.Prime] : cb1_ls p 0 = 0 := by
  simp [cb1_ls]

/-- NL2 (мост range → Icc): Σ_{i ∈ range n} f i = Σ_{r ∈ Icc 1 n} f (r−1)
(биекция i ↦ i+1, обратная r ↦ r−1). -/
theorem cb1_sum_range_eq_sum_Icc (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, f i) = ∑ r ∈ Finset.Icc 1 n, f (r - 1) := by
  classical
  refine Finset.sum_bij (fun a ha ↦ a + 1) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Icc]
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    refine ⟨b - 1, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro a ha
    exact (congrArg f (Nat.add_sub_cancel a 1)).symm

/-- NL2 (мост Icc → range): Σ_{r ∈ Icc 1 n} f r = Σ_{i ∈ range n} f (i+1). -/
theorem cb1_sum_Icc_eq_sum_range (n : ℕ) (f : ℕ → ℤ) :
    (∑ r ∈ Finset.Icc 1 n, f r) = ∑ i ∈ Finset.range n, f (i + 1) := by
  classical
  refine Finset.sum_bij (fun b hb ↦ b - 1) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_Icc] at hb
    rw [Finset.mem_range]
    omega
  · intro b₁ hb₁ b₂ hb₂ h
    rw [Finset.mem_Icc] at hb₁ hb₂
    omega
  · intro a ha
    rw [Finset.mem_range] at ha
    refine ⟨a + 1, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · exact Nat.add_sub_cancel a 1
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact (congrArg f (Nat.sub_add_cancel hb.1)).symm

/-- NL2: сумма по Finset.range p с обнулённым нулевым слагаемым совпадает
с суммой по Finset.Icc 1 (p−1) (нужно при переходах через range p). -/
theorem cb1_sum_range_of_zero_eq_sum_Icc (p : ℕ) (hp : 0 < p) (F : ℕ → ℤ) :
    (∑ r ∈ Finset.range p, if r = 0 then 0 else F r)
      = ∑ r ∈ Finset.Icc 1 (p - 1), F r := by
  classical
  have hif (r : ℕ) : (if r = 0 then 0 else F r) = if r ≠ 0 then F r else 0 := by
    by_cases h : r = 0
    · simp [h]
    · simp [h]
  calc
    (∑ r ∈ Finset.range p, if r = 0 then 0 else F r)
        = ∑ r ∈ Finset.range p, if r ≠ 0 then F r else 0 := by
            apply Finset.sum_congr rfl
            intro r hr
            exact hif r
    _ = (∑ r ∈ (Finset.range p).filter (fun r ↦ r ≠ 0), F r) := by
            rw [Finset.sum_filter]
    _ = ∑ r ∈ Finset.Icc 1 (p - 1), F r := by
            have hset : (Finset.range p).filter (fun r ↦ r ≠ 0) = Finset.Icc 1 (p - 1) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
              rw [← Nat.pos_iff_ne_zero]
              omega
            rw [hset]

-- ============================================================
-- NL5: символ Лежандра от примитивного корня: ls b = −1
-- ============================================================

/-- Из Nat.Coprime b p следует (b : ZMod p) ≠ 0. -/
theorem cb1_zmod_natCast_ne_zero (p b : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (hcop : Nat.Coprime b p) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hv
  simp at hv
  have hpd : p ∣ b := Nat.dvd_of_mod_eq_zero hv
  have hpdg : p ∣ Nat.gcd b p := Nat.dvd_gcd hpd (dvd_refl p)
  have hp1 : p = 1 := Nat.dvd_one.mp (by simpa [hcop] using hpdg)
  omega

/-- Арифметика для NL5: при p ≥ 7 выполнено p < 2·(p−1). -/
theorem cb1_p_lt_two_mul_pred (p : ℕ) (hp : 7 ≤ p) : p < 2 * (p - 1) := by
  omega

/-- Арифметика для NL5: при p ≥ 7 число p−1 не делит p/2. -/
theorem cb1_pred_not_dvd_half (p : ℕ) (hp : 7 ≤ p) : ¬(p - 1) ∣ p / 2 := by
  intro hd
  have hpos : 0 < p / 2 := Nat.div_pos (le_trans (by norm_num : 2 ≤ 7) hp) (by norm_num)
  have hle : p - 1 ≤ p / 2 := Nat.le_of_dvd hpos hd
  have hle2 : 2 * (p - 1) ≤ 2 * (p / 2) := Nat.mul_le_mul_left 2 hle
  have hdiv : 2 * (p / 2) ≤ p := by
    have h : 2 * (p / 2) ≤ 2 * (p / 2) + p % 2 := Nat.le_add_right _ _
    simpa [Nat.div_add_mod p 2] using h
  have hle3 : 2 * (p - 1) ≤ p := le_trans hle2 hdiv
  exact (not_lt_of_ge hle3) (cb1_p_lt_two_mul_pred p hp)

/-- p % 4 = 3 влечёт p = 2·(p/2) + 1 (p нечётно). -/
theorem cb1_odd_pow_half (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : p = 2 * (p / 2) + 1 := by
  have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
  rw [Nat.odd_of_mod_four_eq_three hp4] at hdm
  exact hdm.symm

/-- Для примитивного корня b mod p (порядок p−1), p ≡ 3 (mod 4):
b^{p/2} = b^{(p−1)/2} = −1 (единственный элемент порядка 2). -/
theorem cb1_pow_half_eq_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) : b ^ (p / 2) = -1 := by
  have hpdef : p = 2 * (p / 2) + 1 := cb1_odd_pow_half p hp4
  have htwo : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm : p - 1 = 2 * (p / 2) := by omega
  have hpm' : (p / 2) * 2 = p - 1 := by
    have h := hpm
    rw [mul_comm 2 (p / 2)] at h
    exact h.symm
  have hmpos : 0 < p / 2 := by
    by_contra h
    have hp0 : p / 2 = 0 := Nat.eq_zero_of_not_pos h
    omega
  have hpow1 : b ^ (p - 1) = 1 := by
    simpa [hb] using (pow_orderOf_eq_one (x := b))
  have hy2 : (b ^ (p / 2)) ^ 2 = 1 := by
    calc
      (b ^ (p / 2)) ^ 2 = b ^ ((p / 2) * 2) := (pow_mul b (p / 2) 2).symm
      _ = b ^ (p - 1) := congrArg (fun e : ℕ ↦ b ^ e) hpm'
      _ = 1 := hpow1
  have hyne1 : b ^ (p / 2) ≠ 1 := by
    intro h1
    have hd : (p - 1) ∣ p / 2 := by
      rw [← hb]
      exact (orderOf_dvd_iff_pow_eq_one (x := b)).mpr h1
    have hle : p - 1 ≤ p / 2 := Nat.le_of_dvd hmpos hd
    omega
  have hfac : (b ^ (p / 2) - 1) * (b ^ (p / 2) + 1) = 0 := by
    calc
      (b ^ (p / 2) - 1) * (b ^ (p / 2) + 1) = (b ^ (p / 2)) ^ 2 - 1 := by ring
      _ = 0 := by
        rw [hy2]
        norm_num
  have hmz := mul_eq_zero.mp hfac
  cases hmz
  · rename_i h1
    exact (hyne1 (sub_eq_zero.mp h1)).elim
  · rename_i h2
    simpa using (eq_neg_of_add_eq_zero_left h2)

/-- NL5 (ZMod-версия): при p ≡ 3 (mod 4) и orderOf b = p−1 выполнено
(legendreSym p (b : ℤ) : ZMod p) = −1 (критерий Эйлера + b^(p/2) = −1). -/
theorem cb1_ls_base_neg_zmod (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (legendreSym p (b : ℤ) : ZMod p) = -1 := by
  rw [legendreSym.eq_pow (p := p) (a := (b : ℤ))]
  have h := cb1_pow_half_eq_neg_one p hp4 (b := (b : ZMod p)) hord
  simpa using h

/-- NL5: символ Лежандра от примитивного корня b (orderOf (b : ZMod p) = p−1)
равен −1; условие p ≡ 3 (mod 4) не требуется: если бы ls b = 1, то по
критерию Эйлера b^{(p−1)/2} = 1 и порядок делил бы (p−1)/2 < p−1. -/
theorem cb1_ls_base_neg (p b : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    legendreSym p (b : ℤ) = -1 := by
  have hb0 : (b : ZMod p) ≠ 0 := cb1_zmod_natCast_ne_zero p b (by omega) hcop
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
    exact cb1_pred_not_dvd_half p hp hdvd
  · rename_i hneg
    exact hneg

/-- NL5 в терминах cb1_ls: ls b = −1 для примитивного корня. -/
theorem cb1_ls_base_neg_ls (p b : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    cb1_ls p b = -1 := by
  simpa [cb1_ls] using cb1_ls_base_neg p b hp hcop hord

-- ============================================================
-- NL8: умножение на b ≠ 0 биективно; степени примитивного корня инъективны
-- ============================================================

/-- NL8: умножение на ненулевой элемент поля ZMod p биективно
(перестановка univ). -/
theorem cb1_mul_left_bijective {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0) :
    Function.Bijective (fun x : ZMod p ↦ b * x) := by
  exact mulLeft_bijective₀ b hb

/-- NL8: умножение на ненулевой элемент инъективно. -/
theorem cb1_mul_left_injective {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0) :
    Function.Injective (fun x : ZMod p ↦ b * x) := by
  exact (cb1_mul_left_bijective hb).1

/-- NL8: перестановка суммы по univ умножением на b ≠ 0:
Σ_{x : ZMod p} f (b·x) = Σ_{x : ZMod p} f x. -/
theorem cb1_sum_univ_mul_left (p : ℕ) [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0)
    (f : ZMod p → ℤ) : (∑ x : ZMod p, f (b * x)) = ∑ x : ZMod p, f x := by
  exact Fintype.sum_bijective (fun x : ZMod p ↦ b * x) (cb1_mul_left_bijective hb)
    (fun x : ZMod p ↦ f (b * x)) f (fun x ↦ rfl)

/-- Каст остатка: ((a % p : ℕ) : ZMod p) = (a : ZMod p). -/
lemma cb1_zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- NL8 (формулировка на степенях): для примитивного корня b mod p степени
b^i различны при i < p−1: из b^i = b^j и i, j < p−1 следует i = j. -/
theorem cb1_zmod_pow_inj (p b : ℕ) [Fact p.Prime] (_hp : 7 ≤ p)
    (hord : orderOf (b : ZMod p) = p - 1) {i j : ℕ} (hi : i < p - 1) (hj : j < p - 1)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    omega
  have hcong : i ≡ j [MOD p - 1] := by
    simpa [hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- NL8 (формулировка на вычетах): r i = b^i mod p инъективна на
Finset.range (p−1) (последовательность остатков примитивного корня не
повторяется до исчерпания периода). -/
theorem cb1_residue_injOn (p b : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    Set.InjOn (fun i : ℕ ↦ b ^ i % p) (Finset.range (p - 1) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < p - 1 := by simpa using hi
  have hj' : j < p - 1 := by simpa using hj
  refine cb1_zmod_pow_inj p b hp hord hi' hj' ?_
  have hz0 := congrArg (fun x : ℕ ↦ (x : ZMod p)) h
  rw [cb1_zmod_mod_natCast p (b ^ i), cb1_zmod_mod_natCast p (b ^ j)] at hz0
  simpa using hz0

end ConvBatch1
