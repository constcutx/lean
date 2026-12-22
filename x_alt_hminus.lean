import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

-- ============================================================
-- x_alt_hminus.lean — ФАЗЫ 1–2 формализации X_{T/2} = −(b+1)·h₋(p)
-- (арифметическая «сумма Дирихле» h₋ и символ Лежандра в периоде).
--
-- (1) h₋(p) := −(1/p)·Σ_{a=1}^{p−1} (a/p)·a — сумма Дирихле (целое число по
--     формуле Дирихле, h₋(p) = h(−p) — число классов ℚ(√−p));
-- (2) Лемма 13z: для примитивного корня b mod p (orderOf b = p−1), p ≡ 3 (mod 4):
--     (−1)^i = (r_i/p), где r_i = b^i mod p (i = 0..T−1, T = p−1).
--     Доказательство: критерий Эйлера (legendreSym.eq_pow /
--     quadraticChar_eq_pow_of_char_ne_two') + b^{p/2} = −1 (единственный
--     элемент порядка 2 в подгруппе ⟨b⟩) + p ≡ 3 (mod 4) ⟹ p нечётно.
--
-- Фаза 3 (свёртка) и фаза 4 (свидетели norm_num) — в других файлах.
-- ============================================================

noncomputable section

namespace XAltHminus

-- ============================================================
-- ФАЗА 1: определения
-- ============================================================

/-- Знаковая сумма Дирихле S(p) := Σ_{a=0}^{p−1} (a/p)·a.
Слагаемое a = 0 равно нулю (legendreSym.at_zero), поэтому эта сумма совпадает с
Σ_{a=1}^{p−1} (a/p)·a. -/
def dirichletSum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ a ∈ Finset.range p, legendreSym p (a : ℤ) * (a : ℤ)

/-- «Сумма Дирихле» h₋(p) := −(1/p)·Σ_{a=1}^{p−1} (a/p)·a — целое число
(в ℤ-записи: целая часть точного частного; для p ≡ 3 (mod 4), p ≥ 7 это целое
равно числу классов мнимого квадратичного поля ℚ(√−p) по формуле Дирихле). -/
def hminus (p : ℕ) [Fact p.Prime] : ℤ :=
  -dirichletSum p / (p : ℤ)

-- ============================================================
-- ФАЗА 2: свойства символа Лежандра при p ≡ 3 (mod 4)
-- ============================================================

/-- χ(−1) = −1 для p ≡ 3 (mod 4) (дополнительный закон: χ₄ p = −1). -/
theorem legendreSym_neg_one_eq_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  rw [legendreSym.at_neg_one (p := p) (by rintro rfl; norm_num at hp4)]
  exact ZMod.χ₄_nat_three_mod_four hp4

/-- χ(−a) = −χ(a) при p ≡ 3 (mod 4): χ(−1) = −1 и мультипликативность. -/
theorem legendreSym_neg_eq_neg (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (a : ℤ) :
    legendreSym p (-a) = -legendreSym p a := by
  rw [legendreSym.at_neg (p := p) (by rintro rfl; norm_num at hp4) a,
    ZMod.χ₄_nat_three_mod_four hp4]
  ring

/-- Символ Лежандра зависит только от класса a по модулю p. -/
theorem legendreSym_eq_of_zmod_eq (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [h]

-- ============================================================
-- ФАЗА 2: Лемма 13z
-- ============================================================

/-- p % 4 = 3 → p = 2·(p/2) + 1 (p нечётно). -/
theorem odd_pow_half (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : p = 2 * (p / 2) + 1 := by
  have hdm : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
  rw [Nat.odd_of_mod_four_eq_three hp4] at hdm
  exact hdm.symm

/-- Для примитивного корня b по модулю p (порядок b равен p−1) и p ≡ 3 (mod 4):
b^{p/2} = b^{(p−1)/2} = −1 (единственный элемент порядка 2 — это −1). -/
theorem pow_half_eq_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) : b ^ (p / 2) = -1 := by
  have hpdef : p = 2 * (p / 2) + 1 := odd_pow_half p hp4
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
  -- y := b^(p/2): y² = 1, y ≠ 1 ⟹ y = −1
  have hy2 : (b ^ (p / 2)) ^ 2 = 1 := by
    calc
      (b ^ (p / 2)) ^ 2 = b ^ ((p / 2) * 2) := (pow_mul b (p / 2) 2).symm
      _ = b ^ (p - 1) := congrArg (fun e : ℕ => b ^ e) hpm'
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
      _ = 0 := by rw [hy2]; norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact (hyne1 (sub_eq_zero.mp h1)).elim
  · simpa using (eq_neg_of_add_eq_zero_left h2)

/-- 13z (ZMod-форма): пусть b : ZMod p — примитивный корень (порядок p−1),
p ≡ 3 (mod 4). Тогда для всех i : ℕ квадратичный характер степени b^i
равен (−1)^i. -/
theorem z13_quadraticChar (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) :
    ((-1 : ZMod p) ^ i) = (quadraticChar (ZMod p) (b ^ i) : ZMod p) := by
  have hy := pow_half_eq_neg_one p hp4 hb
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three hp4
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    rintro rfl
    norm_num at hpodd
  calc
    (-1 : ZMod p) ^ i = (b ^ (p / 2)) ^ i := by rw [← hy]
    _ = b ^ ((p / 2) * i) := by rw [pow_mul b (p / 2) i]
    _ = b ^ (i * (p / 2)) := by exact congrArg (fun e : ℕ => b ^ e) (mul_comm (p / 2) i)
    _ = (b ^ i) ^ (p / 2) := by rw [← pow_mul b i (p / 2)]
    _ = (quadraticChar (ZMod p) (b ^ i) : ZMod p) := by
      simpa [ZMod.card] using (quadraticChar_eq_pow_of_char_ne_two' hF (b ^ i)).symm

/-- 13z (форма с символом Лежандра): пусть r : ℤ — подъём остатка r_i = b^i mod p,
т.е. (r : ZMod p) = b^i. Тогда (r/p) = (−1)^i (в ZMod p). -/
theorem z13 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) {r : ℤ} (hr : (r : ZMod p) = b ^ i) :
    ((-1 : ZMod p) ^ i) = (legendreSym p r : ZMod p) := by
  unfold legendreSym
  rw [hr]
  exact z13_quadraticChar p hp4 hb i

/-- 13z (ZMod-форма, без подъёма): та же формула, «слева» — символ Лежандра. -/
theorem z13_quadraticChar' (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {b : ZMod p}
    (hb : orderOf b = p - 1) (i : ℕ) :
    (quadraticChar (ZMod p) (b ^ i) : ZMod p) = ((-1 : ZMod p) ^ i) :=
  (z13_quadraticChar p hp4 hb i).symm

-- ============================================================
-- ФАЗА 5 (a1): целостность  p ∣ S(p) = Σ_{a=0}^{p-1} (a/p)·a
-- ============================================================

/-- Мост: сумма по a ∈ range p от функции класса вычетов равна сумме
по всем элементам ZMod p (биекция a ↦ (a : ZMod p), обратная — val). -/
lemma a1_sum_range_zmod {p : Nat} [NeZero p] {M : Type*} [AddCommMonoid M]
    (G : ZMod p → M) :
    (∑ a ∈ Finset.range p, G (a : ZMod p)) = ∑ x : ZMod p, G x := by
  classical
  refine Finset.sum_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_ ?_
  · intro a ha
    simp
  · intro a₁ ha₁ a₂ ha₂ h
    have h₁ : a₁ < p := Finset.mem_range.mp ha₁
    have h₂ : a₂ < p := Finset.mem_range.mp ha₂
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using hv
  · intro x _
    refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro a _
    rfl

/-- Σ_{x∈F_p} χ(x)·x = 0 для p ≥ 5 (перенумерация x ↦ 4x: χ(4)=1, 4 ≠ 1, p ≠ 3). -/
theorem a1_char_sum_mul_zero (p : Nat) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ x : ZMod p, ((quadraticChar (ZMod p) x : Int) : ZMod p) * x) = 0 := by
  let psi : ZMod p → ZMod p := fun x => ((quadraticChar (ZMod p) x : Int) : ZMod p)
  change (∑ x : ZMod p, psi x * x) = 0
  let S : ZMod p := ∑ x : ZMod p, psi x * x
  change S = 0
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have h4ne0 : (4 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp hz
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    omega
  have h3ne0 : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hpsi4 : psi (4 : ZMod p) = 1 := by
    dsimp [psi]
    have h4sq : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
    rw [h4sq]
    rw [quadraticChar_sq_one' (F := ZMod p) (a := 2) h2ne0]
    norm_num
  have hpsi_mul (a b : ZMod p) : psi (a * b) = psi a * psi b := by
    dsimp [psi]
    rw [map_mul]
    rw [Int.cast_mul]
  have hreindex :
      (∑ y : ZMod p, psi ((4 : ZMod p) * y) * ((4 : ZMod p) * y)) =
        ∑ x : ZMod p, psi x * x := by
    refine Finset.sum_bij (fun y _ => (4 : ZMod p) * y) ?_ ?_ ?_ ?_
    · intro y hy
      simp
    · intro y₁ _ y₂ _ h
      exact mul_left_cancel₀ h4ne0 h
    · intro x _
      refine ⟨(4 : ZMod p)⁻¹ * x, Finset.mem_univ _, ?_⟩
      calc
        (4 : ZMod p) * ((4 : ZMod p)⁻¹ * x) = ((4 : ZMod p) * (4 : ZMod p)⁻¹) * x := by
          rw [← mul_assoc]
        _ = x := by rw [mul_inv_cancel₀ h4ne0, one_mul]
    · intro y _
      rfl
  have hmain : S = (4 : ZMod p) * S := by
    calc
      S = ∑ y : ZMod p, psi ((4 : ZMod p) * y) * ((4 : ZMod p) * y) := by
        dsimp [S]
        exact hreindex.symm
      _ = ∑ y : ZMod p, (psi (4 : ZMod p) * psi y) * ((4 : ZMod p) * y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [hpsi_mul (4 : ZMod p) y]
      _ = ∑ y : ZMod p, (4 : ZMod p) * (psi y * y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [hpsi4, one_mul]
        ring
      _ = (4 : ZMod p) * (∑ y : ZMod p, psi y * y) := by
        simp [Finset.mul_sum]
      _ = (4 : ZMod p) * S := by
        simp [S]
  have h3S : (3 : ZMod p) * S = 0 := by
    have hsub : (4 : ZMod p) * S - S = 0 := by
      rw [← hmain]
      ring
    have hcalc : (3 : ZMod p) * S = (4 : ZMod p) * S - S := by ring
    rw [hcalc, hsub]
  exact (mul_eq_zero.mp h3S).resolve_left h3ne0

/-- Ортогональность: Σ_{a=0}^{p-1} (a/p) = 0 для p ≠ 2
(сумма значений нетривиального квадратичного характера). -/
theorem a1_sum_char_zero (p : Nat) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ a ∈ Finset.range p, legendreSym p (a : Int)) = 0 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    intro h
    rw [ZMod.ringChar_zmod_n] at h
    exact hp2 h
  have hχ : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one (F := ZMod p) hrc
  have horth : (∑ x : ZMod p, quadraticChar (ZMod p) x) = 0 :=
    MulChar.sum_eq_zero_of_ne_one hχ
  calc
    (∑ a ∈ Finset.range p, legendreSym p (a : Int))
        = ∑ a ∈ Finset.range p, quadraticChar (ZMod p) (a : ZMod p) := by
          apply Finset.sum_congr rfl
          intro a _
          unfold legendreSym
          rw [Int.cast_natCast]
    _ = ∑ x : ZMod p, quadraticChar (ZMod p) x := by
          exact a1_sum_range_zmod (p := p) (G := fun x : ZMod p => quadraticChar (ZMod p) x)
    _ = 0 := horth

/-- Каст S(p) в ZMod p равен нулю при p ≥ 5. -/
theorem a1_dirichletSum_zmod_zero (p : Nat) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (dirichletSum p : ZMod p) = 0 := by
  classical
  let psi : ZMod p → ZMod p := fun x => ((quadraticChar (ZMod p) x : Int) : ZMod p)
  have hzero : (∑ x : ZMod p, psi x * x) = 0 := by
    simpa [psi] using (a1_char_sum_mul_zero p hp5)
  rw [← hzero]
  unfold dirichletSum
  have hc : ((∑ a ∈ Finset.range p, (legendreSym p (a : Int) * (a : Int)) : Int) : ZMod p)
      = ∑ a ∈ Finset.range p, ((legendreSym p (a : Int) : Int) : ZMod p) * ((a : Int) : ZMod p) := by
    simp [Int.cast_mul]
  rw [hc]
  have hsummand (a : Nat) :
      ((legendreSym p (a : Int) : Int) : ZMod p) * ((a : Int) : ZMod p) =
        psi (a : ZMod p) * (a : ZMod p) := by
    dsimp [psi]
    unfold legendreSym
    rw [Int.cast_natCast]
  calc
    (∑ a ∈ Finset.range p, ((legendreSym p (a : Int) : Int) : ZMod p) * ((a : Int) : ZMod p))
        = ∑ a ∈ Finset.range p, psi (a : ZMod p) * (a : ZMod p) := by
          exact Finset.sum_congr rfl (by intro a _; exact hsummand a)
    _ = ∑ x : ZMod p, psi x * x := by
          exact a1_sum_range_zmod (p := p) (G := fun x : ZMod p => psi x * x)

/-- Целостность: p ∣ S(p) для p ≥ 5 (S(p) = Σ_{a=0}^{p-1} (a/p)·a). -/
theorem a1_divisibility (p : Nat) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p : Int) ∣ dirichletSum p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd (dirichletSum p) p]
  exact a1_dirichletSum_zmod_zero p hp5

/-- h₋(p) — «честное» целое: точное деление: dirichletSum p = -(p : ℤ) · h₋(p). -/
theorem a1_hminus_int (p : Nat) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ h : Int, hminus p = h ∧ dirichletSum p = -(p : Int) * h := by
  rcases a1_divisibility p hp5 with ⟨k, hk⟩
  refine ⟨-k, ?_, ?_⟩
  · unfold hminus
    rw [hk]
    apply Int.ediv_eq_of_eq_mul_left
    · exact_mod_cast (ne_of_gt (Nat.Prime.pos (Fact.out : p.Prime)))
    · ring
  · rw [hk]
    ring

-- ============================================================
-- ДОПОЛНЕНИЕ (чат in_math_we_trust, 07.09 ~22:50): ℤ-форма 13z
-- с условием b^{(p−1)/2} ≡ −1 (mod p) (вместо orderOf) + вспомогательные
-- леммы. Используется x_alt_reduce.lean (связка с midy_reduce_k1).
-- ============================================================

/-- (p−1)/2 > 0 для простого p ≥ 3. -/
lemma half_pos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : 0 < (p - 1) / 2 := by
  have h2le : 2 ≤ p - 1 := by
    have hp3 : 3 ≤ p := by
      have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    omega
  have hq : 1 ≤ (p - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    norm_num
    exact h2le
  exact lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hq

/-- Если b^{(p−1)/2} ≡ −1 (mod p), то b ≢ 0 (mod p). -/
lemma zmod_ne_zero_of_half_eq_neg_one {p b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hb : (b : ZMod p) ^ ((p - 1) / 2) = -1) : (b : ZMod p) ≠ 0 := by
  intro hz
  rw [hz] at hb
  rw [zero_pow (ne_of_gt (half_pos hp2))] at hb
  norm_num at hb

/-- (b/p) = −1, если b^{(p−1)/2} ≡ −1 (mod p) (Эйлер + ±1). -/
lemma legendreSym_eq_neg_one {p b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hb : (b : ZMod p) ^ ((p - 1) / 2) = -1) : legendreSym p (b : ℤ) = -1 := by
  have hb_ne0 : (b : ZMod p) ≠ 0 := zmod_ne_zero_of_half_eq_neg_one hp2 hb
  -- (b/p) ≡ b^{(p−1)/2} (mod p) = −1
  have hleg : (legendreSym p (b : ℤ) : ZMod p) = -1 := by
    -- p / 2 = (p − 1) / 2 для нечётного p
    have hpdiv : p / 2 = (p - 1) / 2 := by
      have hpmod : p % 2 = 1 := by
        rcases (Fact.out : p.Prime).eq_two_or_odd with h | h1
        · exact False.elim (hp2 h)
        · exact h1
      have hpmul : p = 2 * (p / 2) + p % 2 := (Nat.div_add_mod p 2).symm
      rw [hpmod] at hpmul
      have hsub : p - 1 = 2 * (p / 2) := by omega
      rw [hsub]
      exact (Nat.mul_div_right (p / 2) (by norm_num : 0 < 2)).symm
    have hleg0 : (legendreSym p (b : ℤ) : ZMod p) = (b : ZMod p) ^ (p / 2) := by
      simpa using (legendreSym.eq_pow p (b : ℤ))
    rw [hleg0]
    rw [hpdiv]
    exact hb
  -- подъём из ZMod в ℤ: значение ±1, −1 ≠ 1 при p ≠ 2
  have hb_ne0' : ((b : ℤ) : ZMod p) ≠ 0 := by
    simpa using hb_ne0
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := (b : ℤ)) hb_ne0' with h1 | hneg1
  · exfalso
    have hz2 : (2 : ZMod p) = 0 := by
      have hleg1 : (1 : ZMod p) = -1 := by simpa [h1] using hleg
      linear_combination hleg1
    have hdvd_int : (p : ℤ) ∣ (2 : ℤ) := by
      -- (2 : ZMod p) = 0 ⟺ p ∣ 2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 : ℤ) p).mp (by simpa using hz2)
    have hdvd : p ∣ 2 := by
      exact_mod_cast hdvd_int
    have hpeq : p = 2 := by
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
      have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    exact hp2 hpeq
  · exact hneg1

/-- (b^i / p) = (b/p)^i (мультипликативность символа). -/
lemma legendreSym_pow {p : ℕ} [Fact p.Prime] (b i : ℕ) :
    legendreSym p ((b : ℤ) ^ i) = (legendreSym p (b : ℤ)) ^ i := by
  -- legendreSym p — гомоморфизм ℤ →*₀ ℤ
  change (legendreSym.hom p) ((b : ℤ) ^ i) = (legendreSym.hom p (b : ℤ)) ^ i
  exact map_pow (legendreSym.hom p) (b : ℤ) i

/-- **13z**: (b^i / p) = (−1)^i, если b^{(p−1)/2} ≡ −1 (mod p), p ≠ 2. -/
theorem legendre_eq_sgn {p b i : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hb : (b : ZMod p) ^ ((p - 1) / 2) = -1) :
    legendreSym p ((b : ℤ) ^ i) = (-1 : ℤ) ^ i := by
  calc
    legendreSym p ((b : ℤ) ^ i) = (legendreSym p (b : ℤ)) ^ i := legendreSym_pow b i
    _ = (-1 : ℤ) ^ i := by rw [legendreSym_eq_neg_one hp2 hb]

-- ЗАМЕТКА: версия с остатком r_i = b^i mod p выводится из legendre_eq_sgn через
-- legendreSym.mod (символ зависит только от класса mod p) — применим на фазе 2
-- при сборке X_{T/2} = Σ (r_i/p)·(2d_i−(b−1)).


end XAltHminus