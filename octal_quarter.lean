import giri_survey2
import x_alt_hminus
import f2_mod8
import octal_close

/-!
# octal_quarter.lean — DELTA-TRY: полупериодная классика Дирихле для γ

**Новое (0 sorry/axiom/admit):** для простого `p ≡ 3 (mod 4)`, `p ≥ 7`

* `gamma_half_classNumber`:  `γ_{p/2} := Σ_{r≤p/2} χ_p(r) = (2 − χ_p(2))·h(−p)`
  где `h(−p) = classNumber ℚ(√−p)`;
* `gamma_half_h1` — та же формула с `OctalClose.h1`;
* `gamma_ten_five_3mod8` / `gamma_ten_five_7mod8`:
  `γ_{10,5} = γ_{p/2} = 3·h(−p)` (p ≡ 3 mod 8) / `= h(−p)` (p ≡ 7 mod 8);
  то же для `γ_{8,4}` (строки `gamma_eight_four_*`).

Это закрывает «S1/13l»-сегмент разведки OCT-DELTA (`octal_delta_recon.md` §4):
полупериодная классика Дирихле `Σ_{r≤(p−1)/2} χ = (2−χ(2))h(−p)` в Lean
отсутствовала. Путь доказательства НЕ использует интервальных сумм Берндта:

1. уже доказанное следствие (12) `giri_survey.giri_q2_deviation` при b = 2:
   `S_QR = (p−1)/4 + (2 − χ₂(2))·B_χ/2`, где `S_QR = |{QR y : p ≤ 2y}|`;
2. `B_χ = −h(−p)` — мост `Bchi_chi2_eq_neg_classNumber` (целость суммы Дирихле
   `XAltHminus.a1_hminus_int` + 🏆 `ParamFullClose.main_theorem`; для готовой
   `ℤ`-копии `giri_Bchi` мост был в `giri_linked`, здесь сшит с `GiriSurvey.Bchi`
   через поточечную связку `chi2 = (χ : ℂ)`);
3. элементарный подсчёт: `γ_{p/2} = 2·|{QR y < p/2}| − (p−1)/2 = (p−1)/2 − 2·S_QR`.

Сборка (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . octal_quarter.lean
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

namespace OctalQuarter

open GiriFreq

-- ============================================================
-- §0. ТЕХНИЧЕСКИЕ МОСТЫ (копии из octal_ultimate §0)
-- ============================================================

/-- range p = {0} ∪ [1, p−1] (p > 0). -/
lemma range_eq_insert_Icc (p : ℕ) (hp : 0 < p) :
    Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
  ext a
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

/-- Сумма по [1,p−1] равна сумме по range p, если f 0 = 0. -/
lemma sum_Icc_eq_sum_range_of_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (p : ℕ) (hp : 0 < p) (hf : f 0 = 0) :
    (∑ r ∈ Finset.Icc 1 (p - 1), f r) = ∑ r ∈ Finset.range p, f r := by
  conv_rhs => rw [range_eq_insert_Icc p hp]
  rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hf, zero_add]

/-- **Мост BchiSum ↔ dirichletSum**: `Σ_{r∈[1,p−1]} χ(r)·r = S(p)` (ℤ-форма). -/
lemma BchiSum_eq_dirichletSum (p : ℕ) [Fact p.Prime] :
    GiriFreq.BchiSum p = XAltHminus.dirichletSum p := by
  unfold GiriFreq.BchiSum XAltHminus.dirichletSum GiriFreq.chi
  rw [sum_Icc_eq_sum_range_of_zero (fun a => legendreSym p (a : ℤ) * (a : ℤ)) p
    (Fact.out : p.Prime).pos (by simp)]

-- ============================================================
-- §1. ПОТОЧЕЧНЫЙ МОСТ χ₂ (ℂ) ↔ χ (ℤ) И СУММА ДИРИХЛЕ
-- ============================================================

/-- Значение `χ₂` на натуральном числе: `χ₂(k) = ((k/p) : ℤ) : ℂ`. -/
lemma chi2_eq_chi_intCast (p : ℕ) [Fact p.Prime] (k : ℕ) :
    GiriSurvey.chi2 p (k : ZMod p) = ((GiriFreq.chi p k : ℤ) : ℂ) := by
  rw [GiriSurvey.chi2_apply, GiriFreq.chi]
  have h : (k : ZMod p) = ((k : ℤ) : ZMod p) := by simp
  rw [h]
  rfl

/-- **Сумма Дирихле в форме `Ssum`**: `Σ_{k=1}^{p−1} χ₂(k)·k = S(p)` (ℂ). -/
lemma Ssum_chi2_eq_dirichletSum (p : ℕ) [Fact p.Prime] :
    GiriSurvey.Ssum p (GiriSurvey.chi2 p) = (XAltHminus.dirichletSum p : ℂ) := by
  have h1 : GiriSurvey.Ssum p (GiriSurvey.chi2 p) = ((GiriFreq.BchiSum p : ℤ) : ℂ) := by
    unfold GiriSurvey.Ssum GiriFreq.BchiSum
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [chi2_eq_chi_intCast p k]
    push_cast
    ring
  rw [h1, BchiSum_eq_dirichletSum]

/-- **Мост `B_χ = −h(−p)`**: обобщённое число Бернулли `B_χ = (1/p)Σ χ(k)k`
равно `−classNumber ℚ(√−p)` при `p ≡ 3 (mod 4)`, `p ≥ 7`. -/
theorem Bchi_chi2_eq_neg_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    GiriSurvey.Bchi p (GiriSurvey.chi2 p) =
      -(NumberField.classNumber (ParamGround.KP p) : ℂ) := by
  have hp5 : 5 ≤ p := by omega
  obtain ⟨h, hh, hS⟩ := XAltHminus.a1_hminus_int p hp5
  have hhm : ParamFinal.hMinus p = XAltHminus.hminus p := rfl
  have hclass : (NumberField.classNumber (ParamGround.KP p) : ℤ) = h := by
    have hmt : (NumberField.classNumber (ParamGround.KP p) : ℤ) = ParamFinal.hMinus p :=
      ParamFullClose.main_theorem p hp7
    rw [hmt, hhm, hh]
  calc GiriSurvey.Bchi p (GiriSurvey.chi2 p)
      = (GiriSurvey.Ssum p (GiriSurvey.chi2 p)) / (p : ℂ) := by
        unfold GiriSurvey.Bchi
        rw [div_eq_inv_mul, mul_comm]
    _ = (XAltHminus.dirichletSum p : ℂ) / (p : ℂ) := by
        rw [Ssum_chi2_eq_dirichletSum]
    _ = -(h : ℂ) := by
        rw [hS]
        push_cast
        have hp0 : (p : ℂ) ≠ 0 := by
          exact_mod_cast (Fact.out : p.Prime).ne_zero
        field_simp
    _ = -(NumberField.classNumber (ParamGround.KP p) : ℂ) := by
        rw [← hclass]
        push_cast
        ring

-- ============================================================
-- §2. ПОЛУПЕРИОДНАЯ КЛАССИКА ДИРИХЛЕ: γ_{p/2} = (2−χ(2))·h(−p)
-- ============================================================

/-- Вспомогательное: приведение суммы χ = ±1 к разности счётчиков. -/
lemma sum_chi_filter (p : ℕ) [Fact p.Prime] (s : Finset ℕ)
    (hs : ∀ r ∈ s, chi p r = 1 ∨ chi p r = -1) :
    (∑ r ∈ s, chi p r)
      = ((s.filter (fun r => chi p r = 1)).card : ℤ)
        - ((s.filter (fun r => chi p r = -1)).card : ℤ) := by
  have h1 : (∑ r ∈ s, (if chi p r = 1 then (1 : ℤ) else 0))
      = ((s.filter (fun r => chi p r = 1)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const]
  have h2 : (∑ r ∈ s, (if chi p r = -1 then (-1 : ℤ) else 0))
      = -((s.filter (fun r => chi p r = -1)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const]
  calc (∑ r ∈ s, chi p r)
      = ∑ r ∈ s, ((if chi p r = 1 then (1 : ℤ) else 0)
          + (if chi p r = -1 then (-1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rcases hs r hr with h | h <;> simp [h]
    _ = (∑ r ∈ s, (if chi p r = 1 then (1 : ℤ) else 0))
          + ∑ r ∈ s, (if chi p r = -1 then (-1 : ℤ) else 0) := Finset.sum_add_distrib
    _ = ((s.filter (fun r => chi p r = 1)).card : ℤ)
          - ((s.filter (fun r => chi p r = -1)).card : ℤ) := by
        rw [h1, h2]; ring

/-- **🎯 ПОЛУПЕРИОДНАЯ КЛАССИКА ДИРИХЛЕ** (ℂ, `classNumber`):
`γ_{p/2} = Σ_{r≤p/2} χ_p(r) = (2 − χ_p(2))·h(−p)`. -/
theorem gamma_half_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 2 1 : ℂ) =
      (2 - ((GiriFreq.chi p 2 : ℤ) : ℂ)) *
        (NumberField.classNumber (ParamGround.KP p) : ℂ) := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three (Fact.out : p % 4 = 3)
  -- множества
  set s : Finset ℕ := Finset.Icc 1 ((p - 1) / 2) with hs
  have hs_card : s.card = (p - 1) / 2 := by
    rw [hs, GiriSurvey2.card_Icc_one]
  set QRh : Finset ℕ := s.filter (fun r => GiriSurvey.chi2 p (r : ZMod p) = 1) with hQRh
  set QRf : Finset ℕ :=
    (Finset.Icc 1 (p - 1)).filter (fun y => GiriSurvey.chi2 p (y : ZMod p) = 1) with hQRf
  set A : Finset ℕ := QRf.filter (fun y => 2 * y < p) with hA
  set B : Finset ℕ := QRf.filter (fun y => p ≤ 2 * y) with hB
  -- (1) A = QRh
  have hAeq : A = QRh := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_filter.mp hr with ⟨hrQR, hr2⟩
      rcases Finset.mem_filter.mp hrQR with ⟨hrIcc, hrchi⟩
      rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hrchi⟩
    · intro hr
      rcases Finset.mem_filter.mp hr with ⟨hrs, hrchi⟩
      rcases Finset.mem_Icc.mp hrs with ⟨hr1, hr2'⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hrchi⟩,
          by omega⟩
  -- (2) A.card + B.card = s.card
  have hAB : A.card + B.card = s.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := QRf)
      (p := fun y => 2 * y < p)
    have hnotB : QRf.filter (fun y => ¬ 2 * y < p) = B := by
      rw [hB]
      apply Finset.filter_congr
      intro y _
      exact not_lt
    rw [hnotB] at hsplit
    rw [hA, hsplit, hQRf, GiriSurvey2.card_qr p (Fact.out : p % 4 = 3), ← hs_card]
  -- (3) B.card = Sqr p 2
  have hBcard : B.card = GiriSurvey.Sqr p 2 := by
    rw [GiriSurvey2.Sqr_two_eq_card p]
  -- (4) A.card + Sqr = s.card, и это в ℂ
  have hsumAB : A.card + GiriSurvey.Sqr p 2 = s.card := by
    rw [← hBcard]
    exact hAB
  have hSqr_le : GiriSurvey.Sqr p 2 ≤ s.card := by
    rw [← hsumAB]
    first
      | exact Nat.le_add_left _ _
      | exact Nat.le_add_right _ _
      | exact le_add_of_nonneg_right (Nat.zero_le _)
      | (rw [Nat.add_comm A.card]; exact Nat.le_add_right _ _)
  have hC : (A.card : ℂ) = (s.card : ℂ) - (GiriSurvey.Sqr p 2 : ℂ) := by
    have hz : (A.card : ℤ) = (s.card : ℤ) - (GiriSurvey.Sqr p 2 : ℤ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast hsumAB
    have hc := congrArg (fun z : ℤ => (z : ℂ)) hz
    push_cast at hc
    exact hc
  -- (5) γ = 2·A.card − s.card
  have hgamma : (GiriFreq.gamma p 2 1 : ℂ) =
      2 * (A.card : ℂ) - (s.card : ℂ) := by
    have h1 : GiriFreq.gamma p 2 1 = ∑ r ∈ s, GiriFreq.chi p r := by
      unfold GiriFreq.gamma
      rw [hs]
      have hk : 1 * p / 2 = (p - 1) / 2 := by
        rw [one_mul]
        exact F2Mod8.div_two_eq_half (p := p) hp2
      rw [hk]
    have h1C : (GiriFreq.gamma p 2 1 : ℂ) = ∑ r ∈ s, (GiriFreq.chi p r : ℂ) := by
      rw [h1, Int.cast_sum]
    have hsub : s ⊆ Finset.Icc 1 (p - 1) := by
      intro r hr
      rw [hs] at hr
      rcases Finset.mem_Icc.mp hr with ⟨h1', h2'⟩
      exact Finset.mem_Icc.mpr ⟨h1', by omega⟩
    have hdich : ∀ r ∈ s, GiriFreq.chi p r = 1 ∨ GiriFreq.chi p r = -1 :=
      chi_dichotomy_mem p hsub
    set QRi : Finset ℕ := s.filter (fun r => GiriFreq.chi p r = 1) with hQRi
    set QNi : Finset ℕ := s.filter (fun r => GiriFreq.chi p r = -1) with hQNi
    have hQRi_eq : QRi = QRh := by
      rw [hQRi, hQRh]
      apply Finset.filter_congr
      intro r hr
      constructor
      · intro h1'
        rw [chi2_eq_chi_intCast p r, h1']
        norm_num
      · intro h2'
        have hc : ((GiriFreq.chi p r : ℤ) : ℂ) = 1 := by
          rw [← chi2_eq_chi_intCast p r]
          exact h2'
        rcases hdich r hr with h1' | h1'
        · exact h1'
        · rw [h1'] at hc
          norm_num at hc
    have hsplitQR : QRh.card + QNi.card = s.card := by
      have hcompl : QNi = s.filter (fun r => ¬ GiriFreq.chi p r = 1) := by
        rw [hQNi]
        apply Finset.filter_congr
        intro r hr
        constructor
        · intro h1' h2'
          rw [h2'] at h1'
          norm_num at h1'
        · intro hne
          rcases hdich r hr with h1' | h1'
          · exact absurd h1' hne
          · exact h1'
      have hsplit := Finset.card_filter_add_card_filter_not (s := s)
        (p := fun r => GiriFreq.chi p r = 1)
      rw [← hcompl, ← hQRi, hQRi_eq] at hsplit
      exact hsplit
    have hQNi' : QNi.card = s.card - QRh.card := by
      have hle : QRh.card ≤ s.card := by
        rw [← hsplitQR]
        omega
      have hkey : QRh.card + (s.card - QRh.card) = s.card := Nat.add_sub_cancel' hle
      exact Nat.add_left_cancel (by rw [hsplitQR, hkey])
    have hle_qrh : QRh.card ≤ s.card := by
      rw [← hsplitQR]
      omega
    have hsumZ := sum_chi_filter p s hdich
    rw [← hQRi, ← hQNi] at hsumZ
    have hsumC : (∑ r ∈ s, (GiriFreq.chi p r : ℂ))
        = (QRi.card : ℂ) - (QNi.card : ℂ) := by
      have hc := congrArg (fun z : ℤ => (z : ℂ)) hsumZ
      rw [Int.cast_sum] at hc
      push_cast at hc
      exact hc
    have hQRi_card : QRi.card = QRh.card := by rw [hQRi_eq]
    rw [h1C, hsumC, hQNi', hQRi_card, Nat.cast_sub hle_qrh, ← hAeq]
    ring
  -- (6) отклонение S_QR (12) при b = 2 + мост Bchi
  have hpbd : ¬ p ∣ 2 := by
    intro hd
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hdev := GiriSurvey.giri_q2_deviation p 2 hpbd
  rw [Bchi_chi2_eq_neg_classNumber p hp7] at hdev
  have hchi2two : GiriSurvey.chi2 p ((2 : ℕ) : ZMod p) = ((GiriFreq.chi p 2 : ℤ) : ℂ) :=
    chi2_eq_chi_intCast p 2
  rw [hchi2two] at hdev
  -- (7) нормализация s.card ↔ (p−1)/2 в ℂ
  have hNcast : (((p - 1) / 2 : ℕ) : ℂ) = ((p : ℂ) - 1) / 2 := by
    have h2 := F2Mod8.two_mul_half (p := p) hp2
    have hc := congrArg (fun n : ℕ => (n : ℂ)) h2
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)] at hc
    push_cast at hc
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    rw [mul_comm]
    exact hc
  have hsC : (s.card : ℂ) = ((p : ℂ) - 1) / 2 := by
    rw [hs_card]
    exact hNcast
  -- (8) финальная сборка
  calc (GiriFreq.gamma p 2 1 : ℂ)
      = 2 * (A.card : ℂ) - (s.card : ℂ) := hgamma
    _ = 2 * ((s.card : ℂ) - (GiriSurvey.Sqr p 2 : ℂ)) - (s.card : ℂ) := by
        rw [hC]
    _ = (s.card : ℂ) - 2 * (GiriSurvey.Sqr p 2 : ℂ) := by ring
    _ = (2 - ((GiriFreq.chi p 2 : ℤ) : ℂ)) *
          (NumberField.classNumber (ParamGround.KP p) : ℂ) := by
        have h := hdev
        push_cast at h
        rw [sub_eq_iff_eq_add] at h
        rw [h, hsC]
        ring

/-- **🎯 КЛАССИКА ДИРИХЛЕ (ℚ, `OctalClose.h1`)**:
`γ_{p/2} = (2 − χ_p(2))·h(−p)`. -/
theorem gamma_half_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 2 1 : ℚ) =
      (2 - (GiriFreq.chi p 2 : ℚ)) * OctalClose.h1 p := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [gamma_half_classNumber p hp7]
  unfold OctalClose.h1
  push_cast
  ring

-- ============================================================
-- §3. ОБЕ БАЗЫ: γ_{10,5} = γ_{8,4} = γ_{p/2}
-- ============================================================

lemma gamma_ten_five_eq (p : ℕ) [Fact p.Prime] :
    GiriFreq.gamma p 10 5 = GiriFreq.gamma p 2 1 := by
  unfold GiriFreq.gamma
  have h : 5 * p / 10 = 1 * p / 2 := by
    rw [show (10 : ℕ) = 5 * 2 by norm_num, one_mul]
    exact Nat.mul_div_mul_left p 2 (by norm_num)
  rw [h]

lemma gamma_eight_four_eq (p : ℕ) [Fact p.Prime] :
    GiriFreq.gamma p 8 4 = GiriFreq.gamma p 2 1 := by
  unfold GiriFreq.gamma
  have h : 4 * p / 8 = 1 * p / 2 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, one_mul]
    exact Nat.mul_div_mul_left p 2 (by norm_num)
  rw [h]

-- ============================================================
-- §4. χ(2) ЧЕРЕЗ p mod 8
-- ============================================================

/-- `(2/p) = −1` при `p ≡ 3 (mod 8)`. -/
lemma chi_two_eq_neg_one_of_mod8_three (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 3) :
    GiriFreq.chi p 2 = -1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  rw [GiriFreq.chi]
  exact (F2Mod8.legendre_two_eq_neg_one_iff_mod8 (p := p) hp2).mpr (Or.inl hp8)

/-- `(2/p) = +1` при `p ≡ 7 (mod 8)`. -/
lemma chi_two_eq_one_of_mod8_seven (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) :
    GiriFreq.chi p 2 = 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hz : ((2 : ℤ) : ZMod p) ≠ 0 := by
    simpa using F2Mod8.two_ne_zero_zmod (p := p) hp2
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := (2 : ℤ)) hz with h | h
  · simpa [GiriFreq.chi] using h
  · exfalso
    have hbad := (F2Mod8.legendre_two_eq_neg_one_iff_mod8 (p := p) hp2).mp h
    omega

-- ============================================================
-- §5. ВЕТВИ: γ_{10,5} и γ_{8,4} = 3h / h
-- ============================================================

/-- `γ_{10,5} = 3·h(−p)` при `p ≡ 3 (mod 8)`. -/
theorem gamma_ten_five_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 10 5 : ℚ) = 3 * OctalClose.h1 p := by
  rw [gamma_ten_five_eq, gamma_half_h1 p hp7, chi_two_eq_neg_one_of_mod8_three p hp8]
  ring

/-- `γ_{10,5} = h(−p)` при `p ≡ 7 (mod 8)`. -/
theorem gamma_ten_five_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 10 5 : ℚ) = OctalClose.h1 p := by
  rw [gamma_ten_five_eq, gamma_half_h1 p hp7, chi_two_eq_one_of_mod8_seven p hp8]
  ring

/-- `γ_{8,4} = 3·h(−p)` при `p ≡ 3 (mod 8)`. -/
theorem gamma_eight_four_3mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 8 4 : ℚ) = 3 * OctalClose.h1 p := by
  rw [gamma_eight_four_eq, gamma_half_h1 p hp7, chi_two_eq_neg_one_of_mod8_three p hp8]
  ring

/-- **Следствие Th.3**: `γ_{8,4} = h(−p)` при `p ≡ 7 (mod 8)` (ord_p(8) = (p−1)/2). -/
theorem gamma_eight_four_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 8 4 : ℚ) = OctalClose.h1 p := by
  rw [gamma_eight_four_eq, gamma_half_h1 p hp7, chi_two_eq_one_of_mod8_seven p hp8]
  ring

end OctalQuarter
