import berndt_pilot5

/-!
# berndt_pilot7.lean — BERNDT-LEAN-7: кирпич №7 — СБОРКА блока (B1) и условное замыкание Th 7.1/8.1

Седьмой Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22** (1976),
261–304; интервалы k/8 — гл. 7, h/10 — гл. 8). Продолжение `berndt_pilot5.lean`.

⚠️ ВХОДНАЯ ОГОВОРКА (честно). Задача кирпича №7 — сборка: (B1) + лифты (B3) + мосты кирпича 4
+ `B_χ = −h₁` ⇒ `BerndtTh71_b8` / `BerndtTh81_b10` как теоремы. Кирпич №6 (E-блок (B1),
research-grade: character analogues of Poisson summation + Washington/Hasse) в дереве
ОТСУТСТВУЕТ (файлы `berndt_pilot6.lean` и `berndt_lean6_report.md` не найдены). Поэтому
E-блок здесь выписан ТОЧНО и ИЗОЛИРОВАННО как гипотеза-предикат (`EblockB1_b5/b8/b10` —
тождество SUZ'95 Eq. (6) в форме (B1), по двум значениям k на базу), а сборка доказывает:

* **БЕЗУСЛОВНО (новое в этом файле):**
  - `Bchi_eq_neg_h1`  : `B_χ = −h(−p)` в ℂ-форме (мост, заявленный в §4.3 отчёта BERNDT-5 как
    недостающий для сборки; композиция `OctalQuarter.Bchi_chi2_eq_neg_classNumber` + каст);
  - `BchiPsi5_zero_eq` : лифт (B3) для b = 5, тривиальный ψ₀: `B_{χψ₀^{(5)}} = (1−χ(5))·B_χ`
    (последний недостающий лифт для базы 5 — ср. три лифта берндт-5 для баз 8 и 10);
* **УСЛОВНО (только на E-блок):**
  - `BerndtTh71_b8_of_Eblock  : EblockB1_b8 ⇒ BerndtPilot2.BerndtTh71_b8`;
  - `BerndtTh81_b10_of_Eblock : EblockB1_b5 ⇒ EblockB1_b10 ⇒ BerndtPilot3.BerndtTh81_b10`;
  всё остальное в сборке безусловно: лифты (кирпич 5 + этот файл), класс-числовые мосты
  (кирпич 4), P1/P2 (`OctalQuarter`, `OctalQuarter2`), редукции (B4) (кирпич 3).
* **ВИТРИНЫ:** E-блок-инстансы для p = 7 и p = 67 доказаны численно (как инстансы входа —
  тем же приёмом, что `berndt_b8_*`/`berndt_b10_*` в кирпичах 2–3), и через полный конвейер
  из них заново получены `BerndtTh71_b8 7/67` и `BerndtTh81_b10 7/67`.

0 sorry / axiom / admit / native_decide / unsafe. Численные значения — ядро Lean (`decide`)
для γ/δ и числовые мосты предыдущих кирпичей.

Сборка (cwd = ath/lean):
  python3 m2_compile.py berndt_pilot7.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace BerndtPilot7

open GiriFreq

-- ============================================================
-- §0. ТЕХНИЧЕСКИЕ МОСТЫ ЗНАЧЕНИЙ ХАРАКТЕРОВ
-- ============================================================

/-- `χ_p(a)` в ZMod-точке = ℤ-значение `chi p a`, поднятое в ℂ. -/
lemma chiP_eq_chi_cast (p : ℕ) [Fact p.Prime] (a : ℕ) :
    OctalSpike.chiP p ((a : ℕ) : ZMod p) = ((chi p a : ℤ) : ℂ) := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  rfl

/-- `χ_p(8) = χ_p(2)` (8 = 2³, χ² = 1). -/
lemma chi_eight_eq_chi_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : chi p 8 = chi p 2 := by
  have h4 : chi p 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, OctalQuarter2.chi_mul,
      OctalQuarter2.chi_two_mul_self p hp2]
  rw [show (8 : ℕ) = 2 * 4 by norm_num, OctalQuarter2.chi_mul, h4, mul_one]

/-- Взаимность для пары (5, p): `χ_p(5) = χ_5(p)` (5 ≡ 1 mod 4). -/
lemma chi_five_swap (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((chi p 5 : ℤ) : ℂ) = ((chi 5 p : ℤ) : ℂ) := by
  unfold chi
  exact_mod_cast (OctalSpike.legendreSym_five_swap (p := p) hp2).symm

/-- `χ(10) = χ(2)·χ(5)` в ℂ. -/
lemma chi_ten_eq_mul_C (p : ℕ) [Fact p.Prime] :
    ((chi p 10 : ℤ) : ℂ) = ((chi p 2 : ℤ) : ℂ) * ((chi p 5 : ℤ) : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) (BerndtPilot3.chi_ten_eq_mul p)
  push_cast at h
  exact h

/-- `χ_p(2)² = 1` (p ≠ 2) в ℂ. -/
lemma chi_two_sq_C (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((chi p 2 : ℤ) : ℂ) ^ 2 = 1 := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) (OctalQuarter2.chi_two_mul_self p hp2)
  push_cast at h
  simpa [pow_two] using h

/-- `χ_p(5)² = 1` (p ≠ 5) в ℂ. -/
lemma chi_five_sq_C (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) :
    ((chi p 5 : ℤ) : ℂ) ^ 2 = 1 := by
  have hz : (((5 : ℤ)) : ZMod p) ≠ 0 := by
    intro hzero
    have hd : (p : ℤ) ∣ (5 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (5 : ℤ) p).mp hzero
    have hdn : p ∣ 5 := Int.natCast_dvd_natCast.mp hd
    exact hp5 ((Nat.Prime.dvd_iff_eq (p := 5) (a := p) (by norm_num : Nat.Prime 5)
      (Fact.out : p.Prime).ne_one).mp hdn).symm
  have h := legendreSym.sq_one (p := p) (a := ((5 : ℕ) : ℤ)) (by simpa using hz)
  have hc := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at hc
  simpa [chi, pow_two] using hc

/-- Из `z² = 1` в ℂ: `z = 1 ∨ z = −1`. -/
lemma eq_one_or_neg_one_of_sq_one {z : ℂ} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have hfac : (z - 1) * (z + 1) = 0 := by
    calc (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
      _ = 0 := by rw [h]; ring
  rcases mul_eq_zero.mp hfac with hh | hh
  · exact Or.inl (sub_eq_zero.mp hh)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hh)

/-- Значения χ₈ (ℂ-форма): χ₈(3) = −1. -/
lemma chi8C_three : K2pFinal.chi8C ((3 : ℕ) : ZMod 8) = -1 := by
  have hh : ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 := by decide
  show ((ZMod.χ₈ ((3 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
  rw [hh]
  norm_num

/-- Значения χ₈ (ℂ-форма): χ₈(7) = 1. -/
lemma chi8C_seven : K2pFinal.chi8C ((7 : ℕ) : ZMod 8) = 1 := by
  have hh : ZMod.χ₈ ((7 : ℕ) : ZMod 8) = 1 := by decide
  show ((ZMod.χ₈ ((7 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
  rw [hh]
  norm_num

/-- χ₈(p) = −1 при p ≡ 3 (mod 8). -/
lemma chi8C_natCast_of_mod8_three (p : ℕ) (hp8 : p % 8 = 3) :
    K2pFinal.chi8C ((p : ℕ) : ZMod 8) = -1 := by
  have h : ((p : ℕ) : ZMod 8) = ((3 : ℕ) : ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff p 3 8).mpr (by show p % 8 = 3 % 8; rw [hp8])
  rw [h, chi8C_three]

/-- χ₈(p) = 1 при p ≡ 7 (mod 8). -/
lemma chi8C_natCast_of_mod8_seven (p : ℕ) (hp8 : p % 8 = 7) :
    K2pFinal.chi8C ((p : ℕ) : ZMod 8) = 1 := by
  have h : ((p : ℕ) : ZMod 8) = ((7 : ℕ) : ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff p 7 8).mpr (by show p % 8 = 7 % 8; rw [hp8])
  rw [h, chi8C_seven]

/-- χ₅(3) = −1. -/
lemma chiP_five_three : OctalSpike.chiP 5 ((3 : ℕ) : ZMod 5) = -1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

-- ============================================================
-- §1. ГЛАВНЫЙ БЕЗУСЛОВНЫЙ МОСТ ЭТОГО КИРПИЧА: B_χ = −h(−p)
-- ============================================================

/-- **МОСТ `B_χ = −h(−p)` (ℂ-форма)** — заявлен в §4.3 отчёта BERNDT-5 как недостающий
для сборки. Композиция `GiriSurvey.Bchi`-моста (`Bchi_eq_neg_classNumber`, кирпич-предок
`octal_quarter`) и поточечной связки `VarianceTh2.Bchi ↔ GiriSurvey.Bchi` через
`chiP ↔ chi2`. Домен: p ≡ 3 (mod 4), p ≥ 7 (безусловно, `ParamFullClose.main_theorem`). -/
theorem Bchi_eq_neg_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    VarianceTh2.Bchi p (OctalSpike.chiP p) = -((OctalClose.h1 p : ℚ) : ℂ) := by
  have hpoint : ∀ k : ℕ, OctalSpike.chiP p ((k : ℕ) : ZMod p) =
      GiriSurvey.chi2 p ((k : ℕ) : ZMod p) := by
    intro k
    rw [OctalSpike.chiP_natCast_eq_legendreSym, OctalQuarter.chi2_eq_chi_intCast]
    unfold GiriFreq.chi
    rfl
  have hsum : (∑ k ∈ (Finset.Icc 1 (p - 1) : Finset ℕ),
        (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
      = ∑ k ∈ (Finset.Icc 1 (p - 1) : Finset ℕ),
        (k : ℂ) * GiriSurvey.chi2 p (k : ZMod p) :=
    Finset.sum_congr rfl (fun k _ => by rw [hpoint k])
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p)
      = GiriSurvey.Bchi p (GiriSurvey.chi2 p) := by
    unfold VarianceTh2.Bchi GiriSurvey.Bchi GiriSurvey.Ssum
    rw [hsum]
  rw [hB, OctalQuarter.Bchi_chi2_eq_neg_classNumber p hp7]
  unfold OctalClose.h1
  push_cast
  ring

-- ============================================================
-- §2. ПОСЛЕДНИЙ ЛИФТ (B3): b = 5, ТРИВИАЛЬНЫЙ ψ₀
-- ============================================================

/-- `B_{χψ₀}` для b = 5: обобщённое число Бернулли пары χ_p и тривиального характера mod 5
(`(1/(5p))·Σ_{k<5p} k·χ_p(k)·ψ₀(k)`; ψ₀ = 0 на кратных 5). -/
abbrev BchiPsi5_zero (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 5 (OctalSpike.chiP p) (1 : MulChar (ZMod 5) ℂ)

/-- Обратимость в ZMod 5 ⟺ неделимость на 5. -/
lemma isUnit_zmod_five_iff (k : ℕ) : IsUnit ((k : ℕ) : ZMod 5) ↔ ¬ (5 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime]
  show Nat.Coprime k 5 ↔ ¬ (5 ∣ k)
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]

/-- **Значение ψ₀^{(5)}**: 1 на классах, взаимно простых с 5, и 0 иначе. -/
lemma e5c_natCast (k : ℕ) : (1 : MulChar (ZMod 5) ℂ) ((k : ℕ) : ZMod 5) =
    (if ¬ (5 ∣ k) then (1 : ℂ) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 5)
  · rw [MulChar.one_apply h, if_pos ((isUnit_zmod_five_iff k).mp h)]
  · rw [MulChar.map_nonunit _ h, if_neg (fun hc => h ((isUnit_zmod_five_iff k).mpr hc))]

/-- Нечётность: `p ≡ 3 (mod 4)` ⟹ `¬ 2 ∣ p`. -/
lemma not_two_dvd_of_mod_four (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : ¬ (2 ∣ p) := by
  intro hd
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp4
  exact hp2 ((Nat.Prime.dvd_iff_eq (p := p) (a := 2) (Fact.out : p.Prime)
    (by norm_num : (2 : ℕ) ≠ 1)).mp hd)

/-- `p ≠ 5` ⟹ `¬ 5 ∣ p`. -/
lemma not_five_dvd_of_ne_five (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) : ¬ (5 ∣ p) := by
  intro hd
  exact hp5 ((Nat.Prime.dvd_iff_eq (p := p) (a := 5) (Fact.out : p.Prime)
    (by norm_num : (5 : ℕ) ≠ 1)).mp hd)

/-- Единичный характер mod 5 в ℕ-точке (1 при 5 ∤ k). -/
lemma e5c_eq_one {k : ℕ} (hk : ¬ 5 ∣ k) :
    (1 : MulChar (ZMod 5) ℂ) ((k : ℕ) : ZMod 5) = 1 := by
  rw [e5c_natCast, if_pos hk]

/-- Единичный характер mod 8 в ℕ-точке (1 при 2 ∤ k). -/
lemma e8c_eq_one {k : ℕ} (hk : ¬ 2 ∣ k) :
    (1 : MulChar (ZMod 8) ℂ) ((k : ℕ) : ZMod 8) = 1 := by
  rw [BerndtPilot5.e8c_natCast, if_pos hk]

/-- Единичный характер mod 10 в ℕ-точке (1 при (k,10) = 1). -/
lemma e10c_eq_one {k : ℕ} (h2 : ¬ 2 ∣ k) (h5 : ¬ 5 ∣ k) :
    (1 : MulChar (ZMod 10) ℂ) ((k : ℕ) : ZMod 10) = 1 := by
  rw [BerndtPilot5.e10c_natCast, if_pos ⟨h2, h5⟩]

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N` (копия из berndt_pilot4/5). -/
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

/-- Мост `range` ↔ `Icc 1 (N−1)` для функций с нулевым членом. -/
private lemma sum_range_eq_sum_Icc {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℂ) (h0 : f 0 = 0) :
    (∑ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.Icc 1 (N - 1), f k := by
  rw [range_eq_insert_Icc hN, Finset.sum_insert (by simp [Finset.mem_Icc]), h0, zero_add]

/-- **ЛИФТ (B3), b = 5, тривиальный ψ₀:** `B_{χψ₀^{(5)}} = (1 − χ_p(5))·B_χ`.

Механизм (тот же, что у трёх лифтов кирпича 5): `ψ₀ = [5 ∤ k]`, значит
`(1/(5p))(Σ_{k<5p} kχ(k) − Σ_{m<p} 5m·χ(5m))`, а `Σ_{m<p} 5m·χ(5m) = 5χ(5)·Sslot p p`
и `Σ_{k<5p} kχ(k) = 5·Sslot p p` (весовой период `Sslot_period`). -/
theorem BchiPsi5_zero_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi5_zero p
      = (1 - OctalSpike.chiP p ((5 : ℕ) : ZMod p))
        * VarianceTh2.Bchi p (OctalSpike.chiP p) := by
  classical
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hp0 : (p : ℂ) ≠ 0 := by
    have h := (Fact.out : p.Prime).ne_zero
    exact_mod_cast h
  have h5p : 1 ≤ 5 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  -- (A) мост: BchiPsi5_zero = (5p)⁻¹ · range-сумма
  have hA : BchiPsi5_zero p = ((5 * p : ℕ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range (5 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5))) := by
    unfold BchiPsi5_zero VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 5]
    congr 1
    exact (sum_range_eq_sum_Icc h5p _ (by simp)).symm
  -- (B) почленно: значение ψ₀ → разность «все − кратные 5»
  have hterm : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5))
        = (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0) := by
    intro k
    rw [e5c_natCast k]
    by_cases h : 5 ∣ k <;> simp [h]
  -- (C) переиндексация кратных 5: k = 5m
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
    exact BerndtPilot5.sum_range_filter_dvd 5 p (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
  -- (D) значение сумм кратных: Σ_{m<p} 5m·χ(5m) = 5χ(5)·Sslot p p
  have hMult :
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
  -- (E) главная сумма
  have hmain :
      (∑ k ∈ Finset.range (5 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5)))
        = 5 * (1 - OctalSpike.chiP p ((5 : ℕ) : ZMod p)) * BerndtPilot5.Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (5 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * (1 : MulChar (ZMod 5) ℂ) (k : ZMod 5)))
        = ∑ k ∈ Finset.range (5 * p),
            ((k : ℂ) * OctalSpike.chiP p (k : ZMod p)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [h1, Finset.sum_sub_distrib, hsplit, hMult]
    rw [show (∑ x ∈ Finset.range (5 * p), (x : ℂ) * OctalSpike.chiP p (x : ZMod p))
        = BerndtPilot5.Sslot p (5 * p) from rfl, BerndtPilot5.Sslot_period p 5 hp3]
    ring
  -- (F) мост к Bchi
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) = (p : ℂ)⁻¹ * BerndtPilot5.Sslot p p := by
    unfold VarianceTh2.Bchi
    congr 1
    exact (sum_range_eq_sum_Icc hp1 _ (by simp)).symm
  rw [hA, hmain, hB]
  have h5 : ((5 * p : ℕ) : ℂ) = 5 * (p : ℂ) := by push_cast; ring
  rw [h5]
  field_simp
  try ring

-- ============================================================
-- §3. E-БЛОК (B1): ТОЧНЫЕ ГИПОТЕЗЫ RESEARCH-КИРПИЧА 6
-- ============================================================

/-- **E-блок (B1), база 5** — тождество SUZ'95 Eq. (6):
`γ_{5,k} = −B_χ + (χ(5)/φ(5))·Σ_{ψ∈X₅⁺} ψ̄(kp)·B_{χψ}`, X₅⁺ = {ψ₀, ψ₅}, для (5,k) = 1 (k = 1, 2).
B-числа: `B_{χψ₀^{(5)}}` (лифт — этот файл), `B_{χψ₅}` (кирпич 4); ψ̄(kp) — значения характеров
в точке kp (для квадратичных ψ здесь ψ̄ = ψ). Гипотеза research-кирпича 6. -/
def EblockB1_b5 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (gamma p 5 1 : ℂ) =
      - VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 5 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 5) ℂ) ((1 * p : ℕ) : ZMod 5) * BchiPsi5_zero p
              + OctalSpike.chiP 5 ((1 * p : ℕ) : ZMod 5) * BerndtPilot4.BchiPsi5 p) ∧
    (gamma p 5 2 : ℂ) =
      - VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 5 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 5) ℂ) ((2 * p : ℕ) : ZMod 5) * BchiPsi5_zero p
              + OctalSpike.chiP 5 ((2 * p : ℕ) : ZMod 5) * BerndtPilot4.BchiPsi5 p)

/-- **E-блок (B1), база 8** — та же формула (SUZ'95 Eq. (6)) для b = 8,
X₈⁺ = {ψ₀, ψ₈}, φ(8) = 4, (8,k) = 1 (k = 1, 3). B-числа: `B_{χψ₀^{(8)}}` (кирпич 5),
`B_{χψ₈}` = `BerndtPilot4.BchiPsi8` (кирпич 4); ψ̄₈(kp) = `chi8C` в точке kp. -/
def EblockB1_b8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (gamma p 8 1 : ℂ) =
      - VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 8 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 8) ℂ) ((1 * p : ℕ) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
              + K2pFinal.chi8C ((1 * p : ℕ) : ZMod 8) * BerndtPilot4.BchiPsi8 p) ∧
    (gamma p 8 3 : ℂ) =
      - VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 8 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 8) ℂ) ((3 * p : ℕ) : ZMod 8) * BerndtPilot5.BchiPsi8_zero p
              + K2pFinal.chi8C ((3 * p : ℕ) : ZMod 8) * BerndtPilot4.BchiPsi8 p)

/-- **E-блок (B1), база 10** — та же формула для b = 10, X₁₀⁺ = {ψ₀, ψ₅^{(10)}}, φ(10) = 4,
(10,k) = 1 (k = 1, 3). B-числа: `B_{χψ₀^{(10)}}`, `B_{χψ₅^{(10)}}` (кирпич 5); ψ̄₅^{(10)}(kp) =
`chi5lift10` в точке kp. -/
def EblockB1_b10 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  (gamma p 10 1 : ℂ) =
      - VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 10 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 10) ℂ) ((1 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_zero p
              + BerndtPilot5.chi5lift10 ((1 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_five p) ∧
    (gamma p 10 3 : ℂ) =
      - VarianceTh2.Bchi p (OctalSpike.chiP p)
        + (((chi p 10 : ℤ) : ℂ) / 4)
          * ((1 : MulChar (ZMod 10) ℂ) ((3 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_zero p
              + BerndtPilot5.chi5lift10 ((3 * p : ℕ) : ZMod 10)
                * BerndtPilot5.BchiPsi10_five p)

-- ============================================================
-- §4. СБОРКА: γ-КОМПОНЕНТЫ ИЗ (B1)
-- (все переписывания безусловны; гипотеза — только E-блок)
-- ============================================================

/-- `γ_{5,1} = ((5−χ(5))·h₁ − h₅)/4` из E-блока (b = 5). -/
theorem gamma_five_one_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b5 p) :
    (gamma p 5 1 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp7
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BchiPsi5_zero_eq p (Fact.out : p % 4 = 3)
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    chiP_eq_chi_cast p 5
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * p : ℕ) : ZMod 5) = 1 := by
    rw [one_mul]
    exact e5c_eq_one (not_five_dvd_of_ne_five p hp5)
  have hpsi5 : OctalSpike.chiP 5 ((1 * p : ℕ) : ZMod 5) = ((chi p 5 : ℤ) : ℂ) := by
    rw [one_mul, chiP_eq_chi_cast 5 p, ← chi_five_swap p hp2]
  have hA2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := chi_five_sq_C p hp5
  have hC : (gamma p 5 1 : ℂ) =
      ((((5 - (chi p 5 : ℚ)) * OctalClose.h1 p - OctalClose.h2 p) / 4 : ℚ) : ℂ) := by
    have hh := h.1
    rw [hB0, hB5, hBchi, hchi5, hpsi0, hpsi5] at hh
    rcases eq_one_or_neg_one_of_sq_one hA2 with hA1 | hA1
    · rw [hA1] at hh
      rw [hh]
      push_cast
      rw [hA1]
      ring
    · rw [hA1] at hh
      rw [hh]
      push_cast
      rw [hA1]
      ring
  exact_mod_cast hC

/-- `γ_{5,2} = ((5−χ(5))·h₁ + h₅)/4` из E-блока (b = 5). -/
theorem gamma_five_two_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b5 p) :
    (gamma p 5 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp7
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BchiPsi5_zero_eq p (Fact.out : p % 4 = 3)
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    chiP_eq_chi_cast p 5
  have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * p : ℕ) : ZMod 5) = 1 := by
    refine e5c_eq_one ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h2 | hp
    · norm_num at h2
    · exact not_five_dvd_of_ne_five p hp5 hp
  have hpsi5 : OctalSpike.chiP 5 ((2 * p : ℕ) : ZMod 5) = -(((chi p 5 : ℤ) : ℂ)) := by
    have hcast : ((2 * p : ℕ) : ZMod 5)
        = ((2 : ℕ) : ZMod 5) * ((p : ℕ) : ZMod 5) := by push_cast; ring
    rw [hcast, map_mul, BerndtPilot5.chiP_five_two, chiP_eq_chi_cast 5 p,
      ← chi_five_swap p hp2]
    ring
  have hA2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := chi_five_sq_C p hp5
  have hC : (gamma p 5 2 : ℂ) =
      ((((5 - (chi p 5 : ℚ)) * OctalClose.h1 p + OctalClose.h2 p) / 4 : ℚ) : ℂ) := by
    have hh := h.2
    rw [hB0, hB5, hBchi, hchi5, hpsi0, hpsi5] at hh
    rcases eq_one_or_neg_one_of_sq_one hA2 with hA1 | hA1
    · rw [hA1] at hh
      rw [hh]
      push_cast
      rw [hA1]
      ring
    · rw [hA1] at hh
      rw [hh]
      push_cast
      rw [hA1]
      ring
  exact_mod_cast hC

/-- `γ_{8,1}` (ветвь 3 mod 8) из E-блока (b = 8). -/
theorem gamma_eight_one_3mod8_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b8 p) (hp8 : p % 8 = 3) :
    (gamma p 8 1 : ℚ) = (6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3)
  have hB8 := BerndtPilot4.BchiPsi_eight_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = -1 := by
    rw [chiP_eq_chi_cast p 2, OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hchi8 : ((chi p 8 : ℤ) : ℂ) = -1 := by
    rw [chi_eight_eq_chi_two p hp2, OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hpsi0 : (1 : MulChar (ZMod 8) ℂ) ((1 * p : ℕ) : ZMod 8) = 1 := by
    rw [one_mul]
    exact e8c_eq_one (not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3))
  have hchi8C : K2pFinal.chi8C ((1 * p : ℕ) : ZMod 8) = -1 := by
    rw [one_mul]
    exact chi8C_natCast_of_mod8_three p hp8
  have hC : (gamma p 8 1 : ℂ) =
      ((((6 * OctalClose.h1 p - BerndtPilot2.h2 p) / 4 : ℚ)) : ℂ) := by
    have hh := h.1
    rw [hB0, hB8, hBchi, hchi2, hchi8, hpsi0, hchi8C] at hh
    rw [hh]
    push_cast
    ring
  exact_mod_cast hC

/-- `γ_{8,3}` (ветвь 3 mod 8) из E-блока (b = 8). -/
theorem gamma_eight_three_3mod8_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b8 p) (hp8 : p % 8 = 3) :
    (gamma p 8 3 : ℚ) = (6 * OctalClose.h1 p + BerndtPilot2.h2 p) / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3)
  have hB8 := BerndtPilot4.BchiPsi_eight_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = -1 := by
    rw [chiP_eq_chi_cast p 2, OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hchi8 : ((chi p 8 : ℤ) : ℂ) = -1 := by
    rw [chi_eight_eq_chi_two p hp2, OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8]
    norm_num
  have hpsi0 : (1 : MulChar (ZMod 8) ℂ) ((3 * p : ℕ) : ZMod 8) = 1 := by
    refine e8c_eq_one ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
    · norm_num at h3
    · exact not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3) hp
  have hchi8C : K2pFinal.chi8C ((3 * p : ℕ) : ZMod 8) = 1 := by
    have hcast : ((3 * p : ℕ) : ZMod 8)
        = ((3 : ℕ) : ZMod 8) * ((p : ℕ) : ZMod 8) := by push_cast; ring
    rw [hcast, map_mul, chi8C_three, chi8C_natCast_of_mod8_three p hp8]
    norm_num
  have hC : (gamma p 8 3 : ℂ) =
      ((((6 * OctalClose.h1 p + BerndtPilot2.h2 p) / 4 : ℚ)) : ℂ) := by
    have hh := h.2
    rw [hB0, hB8, hBchi, hchi2, hchi8, hpsi0, hchi8C] at hh
    rw [hh]
    push_cast
    ring
  exact_mod_cast hC

/-- `γ_{8,1}` (ветвь 7 mod 8) из E-блока (b = 8). -/
theorem gamma_eight_one_7mod8_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b8 p) (hp8 : p % 8 = 7) :
    (gamma p 8 1 : ℚ) = OctalClose.h1 p - BerndtPilot2.h2 p / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3)
  have hB8 := BerndtPilot4.BchiPsi_eight_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = 1 := by
    rw [chiP_eq_chi_cast p 2, OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hchi8 : ((chi p 8 : ℤ) : ℂ) = 1 := by
    rw [chi_eight_eq_chi_two p hp2, OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hpsi0 : (1 : MulChar (ZMod 8) ℂ) ((1 * p : ℕ) : ZMod 8) = 1 := by
    rw [one_mul]
    exact e8c_eq_one (not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3))
  have hchi8C : K2pFinal.chi8C ((1 * p : ℕ) : ZMod 8) = 1 := by
    rw [one_mul]
    exact chi8C_natCast_of_mod8_seven p hp8
  have hC : (gamma p 8 1 : ℂ) =
      (((OctalClose.h1 p - BerndtPilot2.h2 p / 4 : ℚ)) : ℂ) := by
    have hh := h.1
    rw [hB0, hB8, hBchi, hchi2, hchi8, hpsi0, hchi8C] at hh
    rw [hh]
    push_cast
    ring
  exact_mod_cast hC

/-- `γ_{8,3}` (ветвь 7 mod 8) из E-блока (b = 8). -/
theorem gamma_eight_three_7mod8_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b8 p) (hp8 : p % 8 = 7) :
    (gamma p 8 3 : ℚ) = OctalClose.h1 p + BerndtPilot2.h2 p / 4 := by
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi8_zero_eq p (Fact.out : p % 4 = 3)
  have hB8 := BerndtPilot4.BchiPsi_eight_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = 1 := by
    rw [chiP_eq_chi_cast p 2, OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hchi8 : ((chi p 8 : ℤ) : ℂ) = 1 := by
    rw [chi_eight_eq_chi_two p hp2, OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hpsi0 : (1 : MulChar (ZMod 8) ℂ) ((3 * p : ℕ) : ZMod 8) = 1 := by
    refine e8c_eq_one ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
    · norm_num at h3
    · exact not_two_dvd_of_mod_four p (Fact.out : p % 4 = 3) hp
  have hchi8C : K2pFinal.chi8C ((3 * p : ℕ) : ZMod 8) = -1 := by
    have hcast : ((3 * p : ℕ) : ZMod 8)
        = ((3 : ℕ) : ZMod 8) * ((p : ℕ) : ZMod 8) := by push_cast; ring
    rw [hcast, map_mul, chi8C_three, chi8C_natCast_of_mod8_seven p hp8]
    norm_num
  have hC : (gamma p 8 3 : ℂ) =
      (((OctalClose.h1 p + BerndtPilot2.h2 p / 4 : ℚ)) : ℂ) := by
    have hh := h.2
    rw [hB0, hB8, hBchi, hchi2, hchi8, hpsi0, hchi8C] at hh
    rw [hh]
    push_cast
    ring
  exact_mod_cast hC

/-- `γ_{10,1}` из E-блока (b = 10). -/
theorem gamma_ten_one_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b10 p) :
    (gamma p 10 1 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 := by
  have hp4 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp4
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp4
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi10_zero_eq p hp4
  have hB510 := BerndtPilot5.BchiPsi10_five_eq p hp4
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = ((chi p 2 : ℤ) : ℂ) :=
    chiP_eq_chi_cast p 2
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    chiP_eq_chi_cast p 5
  have hchi10 : ((chi p 10 : ℤ) : ℂ) = ((chi p 2 : ℤ) : ℂ) * ((chi p 5 : ℤ) : ℂ) :=
    chi_ten_eq_mul_C p
  have he10 : (1 : MulChar (ZMod 10) ℂ) ((1 * p : ℕ) : ZMod 10) = 1 := by
    rw [one_mul]
    exact e10c_eq_one (not_two_dvd_of_mod_four p hp4) (not_five_dvd_of_ne_five p hp5)
  have hpsi : BerndtPilot5.chi5lift10 ((1 * p : ℕ) : ZMod 10)
      = ((chi p 5 : ℤ) : ℂ) := by
    rw [one_mul]
    have hu : IsUnit (((p : ℕ)) : ZMod 10) :=
      (BerndtPilot5.isUnit_zmod_ten_iff p).mpr
        ⟨not_two_dvd_of_mod_four p hp4, not_five_dvd_of_ne_five p hp5⟩
    rw [BerndtPilot5.chi5lift10_apply hu, chiP_eq_chi_cast 5 p, ← chi_five_swap p hp2]
  have hA2 : (((chi p 2 : ℤ) : ℂ)) ^ 2 = 1 := chi_two_sq_C p hp2
  have hB2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := chi_five_sq_C p hp5
  have hC : (gamma p 10 1 : ℂ) =
      ((((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        - (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 : ℚ) : ℂ) := by
    have hh := h.1
    rw [hB0, hB510, hB5, hBchi, hchi2, hchi5, hchi10, BerndtPilot5.chiP_five_two,
      he10, hpsi] at hh
    rcases eq_one_or_neg_one_of_sq_one hA2 with hA1 | hA1 <;>
      rcases eq_one_or_neg_one_of_sq_one hB2 with hB1 | hB1
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
  exact_mod_cast hC

/-- `γ_{10,3}` из E-блока (b = 10). -/
theorem gamma_ten_three_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (h : EblockB1_b10 p) :
    (gamma p 10 3 : ℚ) =
      ((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        + (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 := by
  have hp4 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp4
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp4
  have hBchi := Bchi_eq_neg_h1 p hp7
  have hB0 := BerndtPilot5.BchiPsi10_zero_eq p hp4
  have hB510 := BerndtPilot5.BchiPsi10_five_eq p hp4
  have hB5 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
  have hchi2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = ((chi p 2 : ℤ) : ℂ) :=
    chiP_eq_chi_cast p 2
  have hchi5 : OctalSpike.chiP p ((5 : ℕ) : ZMod p) = ((chi p 5 : ℤ) : ℂ) :=
    chiP_eq_chi_cast p 5
  have hchi10 : ((chi p 10 : ℤ) : ℂ) = ((chi p 2 : ℤ) : ℂ) * ((chi p 5 : ℤ) : ℂ) :=
    chi_ten_eq_mul_C p
  have he10 : (1 : MulChar (ZMod 10) ℂ) ((3 * p : ℕ) : ZMod 10) = 1 := by
    refine e10c_eq_one ?_ ?_
    · intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
      · norm_num at h3
      · exact not_two_dvd_of_mod_four p hp4 hp
    · intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h3 | hp
      · norm_num at h3
      · exact not_five_dvd_of_ne_five p hp5 hp
  have hpsi : BerndtPilot5.chi5lift10 ((3 * p : ℕ) : ZMod 10)
      = -(((chi p 5 : ℤ) : ℂ)) := by
    have hu : IsUnit (((3 * p : ℕ)) : ZMod 10) := by
      rw [BerndtPilot5.isUnit_zmod_ten_iff]
      constructor
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
        · norm_num at h3
        · exact not_two_dvd_of_mod_four p hp4 hp
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h3 | hp
        · norm_num at h3
        · exact not_five_dvd_of_ne_five p hp5 hp
    rw [BerndtPilot5.chi5lift10_apply hu]
    have hcast : ((3 * p : ℕ) : ZMod 5)
        = ((3 : ℕ) : ZMod 5) * ((p : ℕ) : ZMod 5) := by push_cast; ring
    rw [hcast, map_mul, chiP_five_three, chiP_eq_chi_cast 5 p, ← chi_five_swap p hp2]
    ring
  have hA2 : (((chi p 2 : ℤ) : ℂ)) ^ 2 = 1 := chi_two_sq_C p hp2
  have hB2 : (((chi p 5 : ℤ) : ℂ)) ^ 2 = 1 := chi_five_sq_C p hp5
  have hC : (gamma p 10 3 : ℂ) =
      ((((3 + (chi p 2 : ℚ) + (chi p 5 : ℚ) - (chi p 10 : ℚ)) * OctalClose.h1 p
        + (1 + (chi p 2 : ℚ)) * OctalClose.h2 p) / 4 : ℚ) : ℂ) := by
    have hh := h.2
    rw [hB0, hB510, hB5, hBchi, hchi2, hchi5, hchi10, BerndtPilot5.chiP_five_two,
      he10, hpsi] at hh
    rcases eq_one_or_neg_one_of_sq_one hA2 with hA1 | hA1 <;>
      rcases eq_one_or_neg_one_of_sq_one hB2 with hB1 | hB1
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
    · rw [hA1, hB1] at hh
      rw [hh]
      push_cast
      rw [hchi10, hA1, hB1]
      ring
  exact_mod_cast hC

-- ============================================================
-- §5. ГЛАВНЫЕ ТЕОРЕМЫ СБОРКИ (условные только на E-блок)
-- ============================================================

/-- **СБОРКА b = 10:** E-блок (b = 5, 10) + лифты + мосты ⇒ вход `BerndtTh81_b10`
(Th 8.1 Берндта в форме Lemma 2 Гирстмайра). Безусловны: γ_{10,2}, γ_{10,4} — редукции (B4)
(кирпич 3) + E-блок базы 5; γ_{10,5} — P1 (Дирихле/`OctalQuarter`); γ_{10,1}, γ_{10,3} — E-блок
базы 10. -/
theorem BerndtTh81_b10_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h5 : EblockB1_b5 p) (h10 : EblockB1_b10 p) :
    BerndtPilot3.BerndtTh81_b10 p := by
  have h2 : (gamma p 10 2 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p
      - OctalClose.h2 p) / 4 := by
    rw [BerndtPilot3.gamma_ten_two_reduce p]
    exact gamma_five_one_of_Eblock p hp7 h5
  have h4 : (gamma p 10 4 : ℚ) = ((5 - (chi p 5 : ℚ)) * OctalClose.h1 p
      + OctalClose.h2 p) / 4 := by
    rw [BerndtPilot3.gamma_ten_four_reduce p]
    exact gamma_five_two_of_Eblock p hp7 h5
  exact ⟨gamma_ten_one_of_Eblock p hp7 h10, h2, gamma_ten_three_of_Eblock p hp7 h10, h4,
    BerndtPilot3.gamma_ten_five_p1 p hp7⟩

/-- **СБОРКА b = 8:** E-блок (b = 8) + лифты + мосты ⇒ вход `BerndtTh71_b8`
(Th 7.1 Берндта; обе ветви p mod 8). Безусловны: γ_{8,2} (P2 `OctalQuarter2`),
γ_{8,4} (P1 `OctalQuarter`); γ_{8,1}, γ_{8,3} — E-блок базы 8. -/
theorem BerndtTh71_b8_of_Eblock (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (h : EblockB1_b8 p) :
    BerndtPilot2.BerndtTh71_b8 p := by
  refine ⟨?_, ?_⟩
  · intro hp8
    exact ⟨gamma_eight_one_3mod8_of_Eblock p hp7 h hp8,
      (by exact_mod_cast OctalQuarter2.gamma_eight_two_3mod8 p hp8),
      gamma_eight_three_3mod8_of_Eblock p hp7 h hp8,
      OctalQuarter.gamma_eight_four_3mod8 p hp8 hp7⟩
  · intro hp8
    have hp7' : 7 ≤ p := by omega
    exact ⟨gamma_eight_one_7mod8_of_Eblock p hp7 h hp8,
      OctalQuarter2.gamma_eight_two_7mod8 p hp8 hp7',
      gamma_eight_three_7mod8_of_Eblock p hp7 h hp8,
      OctalQuarter.gamma_eight_four_7mod8 p hp8 hp7'⟩

-- ============================================================
-- §6. ВИТРИНЫ: E-БЛОК-ИНСТАНСЫ p = 7, 67 И ПОЛНЫЙ КОНВЕЙЕР
-- (числовые инстансы E-блока доказываются ядром — как инстансы
--  входов в кирпичах 2–3; затем из них собираются Th 7.1/8.1)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

-- ------ E-блок базы 5 -------------------------------------------------------

/-- ВИТРИНА p = 7: E-блок (B1) базы 5 выполнен (инстанс проверен ядром). -/
theorem EblockB1_b5_seven : EblockB1_b5 7 := by
  have hc5 : ((chi 7 5 : ℤ) : ℂ) = -1 := by
    rw [show chi 7 5 = -1 by decide]; norm_num
  have hB0 : BchiPsi5_zero 7 = -2 := by
    rw [BchiPsi5_zero_eq 7 (by norm_num), Bchi_eq_neg_h1 7 (by norm_num),
      OctalClose.h1_seven, chiP_eq_chi_cast 7 5, hc5]
    norm_num
  constructor
  · have hg : (gamma 7 5 1 : ℂ) = 1 := by
      exact_mod_cast (show gamma 7 5 1 = 1 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 7 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact e5c_eq_one (by decide : ¬ 5 ∣ 7)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 7 : ℕ) : ZMod 5) = -1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, Bchi_eq_neg_h1 7 (by norm_num), OctalClose.h1_seven, hB0,
      BerndtPilot4.BchiPsi5_seven, hc5, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 7 5 2 : ℂ) = 2 := by
      exact_mod_cast (show gamma 7 5 2 = 2 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 7 : ℕ) : ZMod 5) = 1 := by
      exact e5c_eq_one (by decide : ¬ 5 ∣ 14)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 7 : ℕ) : ZMod 5) = 1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, Bchi_eq_neg_h1 7 (by norm_num), OctalClose.h1_seven, hB0,
      BerndtPilot4.BchiPsi5_seven, hc5, hpsi0, hpsi5]
    norm_num

/-- ВИТРИНА p = 67: E-блок (B1) базы 5 выполнен (инстанс проверен ядром). -/
theorem EblockB1_b5_sixtyseven : EblockB1_b5 67 := by
  have hc5 : ((chi 67 5 : ℤ) : ℂ) = -1 := by
    rw [show chi 67 5 = -1 by decide]; norm_num
  have hB0 : BchiPsi5_zero 67 = -2 := by
    rw [BchiPsi5_zero_eq 67 (by norm_num), Bchi_eq_neg_h1 67 (by norm_num),
      OctalUltimate.h1_sixtyseven, chiP_eq_chi_cast 67 5, hc5]
    norm_num
  constructor
  · have hg : (gamma 67 5 1 : ℂ) = -3 := by
      exact_mod_cast (show gamma 67 5 1 = -3 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((1 * 67 : ℕ) : ZMod 5) = 1 := by
      rw [one_mul]; exact e5c_eq_one (by decide : ¬ 5 ∣ 67)
    have hpsi5 : OctalSpike.chiP 5 ((1 * 67 : ℕ) : ZMod 5) = -1 := by
      rw [one_mul, OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, Bchi_eq_neg_h1 67 (by norm_num), OctalUltimate.h1_sixtyseven, hB0,
      BerndtPilot4.BchiPsi5_sixtyseven, hc5, hpsi0, hpsi5]
    norm_num
  · have hg : (gamma 67 5 2 : ℂ) = 6 := by
      exact_mod_cast (show gamma 67 5 2 = 6 by decide)
    have hpsi0 : (1 : MulChar (ZMod 5) ℂ) ((2 * 67 : ℕ) : ZMod 5) = 1 := by
      exact e5c_eq_one (by decide : ¬ 5 ∣ 134)
    have hpsi5 : OctalSpike.chiP 5 ((2 * 67 : ℕ) : ZMod 5) = 1 := by
      rw [OctalSpike.chiP_natCast_eq_legendreSym]; norm_num
    rw [hg, Bchi_eq_neg_h1 67 (by norm_num), OctalUltimate.h1_sixtyseven, hB0,
      BerndtPilot4.BchiPsi5_sixtyseven, hc5, hpsi0, hpsi5]
    norm_num

-- ------ E-блок базы 8 -------------------------------------------------------

/-- ВИТРИНА p = 7: E-блок (B1) базы 8 выполнен (инстанс проверен ядром). -/
theorem EblockB1_b8_seven : EblockB1_b8 7 := by
  have hc8 : ((chi 7 8 : ℤ) : ℂ) = 1 := by
    rw [show chi 7 8 = 1 by decide]; norm_num
  have hB0 : BerndtPilot5.BchiPsi8_zero 7 = 0 := by
    rw [BerndtPilot5.BchiPsi8_zero_eq 7 (by norm_num), Bchi_eq_neg_h1 7 (by norm_num),
      OctalClose.h1_seven, chiP_eq_chi_cast 7 2,
      (show ((chi 7 2 : ℤ) : ℂ) = 1 by rw [show chi 7 2 = 1 by decide]; norm_num)]
    norm_num
  constructor
  · have hg : (gamma 7 8 1 : ℂ) = 0 := by
      exact_mod_cast (show gamma 7 8 1 = 0 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 7 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact e8c_eq_one (by decide : ¬ 2 ∣ 7)
    have h8 : K2pFinal.chi8C ((1 * 7 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact chi8C_seven
    rw [hg, Bchi_eq_neg_h1 7 (by norm_num), OctalClose.h1_seven, hB0,
      BerndtPilot4.BchiPsi8_seven, hc8, he, h8]
    norm_num
  · have hg : (gamma 7 8 3 : ℂ) = 2 := by
      exact_mod_cast (show gamma 7 8 3 = 2 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 7 : ℕ) : ZMod 8) = 1 := by
      refine e8c_eq_one ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
      · norm_num at h3
      · exact not_two_dvd_of_mod_four 7 (by norm_num) hp
    have h8 : K2pFinal.chi8C ((3 * 7 : ℕ) : ZMod 8) = -1 := by
      have hh : ZMod.χ₈ ((21 : ℕ) : ZMod 8) = -1 := by decide
      show ((ZMod.χ₈ ((21 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
      rw [hh]; norm_num
    rw [hg, Bchi_eq_neg_h1 7 (by norm_num), OctalClose.h1_seven, hB0,
      BerndtPilot4.BchiPsi8_seven, hc8, he, h8]
    norm_num

/-- ВИТРИНА p = 67: E-блок (B1) базы 8 выполнен (инстанс проверен ядром). -/
theorem EblockB1_b8_sixtyseven : EblockB1_b8 67 := by
  have hc8 : ((chi 67 8 : ℤ) : ℂ) = -1 := by
    rw [show chi 67 8 = -1 by decide]; norm_num
  have hc2 : OctalSpike.chiP 67 ((2 : ℕ) : ZMod 67) = -1 := by
    rw [chiP_eq_chi_cast 67 2, show chi 67 2 = -1 by decide]; norm_num
  have hB0 : BerndtPilot5.BchiPsi8_zero 67 = -2 := by
    rw [BerndtPilot5.BchiPsi8_zero_eq 67 (by norm_num), Bchi_eq_neg_h1 67 (by norm_num),
      OctalUltimate.h1_sixtyseven, hc2]
    norm_num
  constructor
  · have hg : (gamma 67 8 1 : ℂ) = -2 := by
      exact_mod_cast (show gamma 67 8 1 = -2 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((1 * 67 : ℕ) : ZMod 8) = 1 := by
      rw [one_mul]; exact e8c_eq_one (by decide : ¬ 2 ∣ 67)
    have h8 : K2pFinal.chi8C ((1 * 67 : ℕ) : ZMod 8) = -1 := by
      rw [one_mul]; exact chi8C_natCast_of_mod8_three 67 (by norm_num)
    rw [hg, Bchi_eq_neg_h1 67 (by norm_num), OctalUltimate.h1_sixtyseven, hB0,
      BerndtPilot4.BchiPsi8_sixtyseven, hc8, he, h8]
    norm_num
  · have hg : (gamma 67 8 3 : ℂ) = 5 := by
      exact_mod_cast (show gamma 67 8 3 = 5 by decide)
    have he : (1 : MulChar (ZMod 8) ℂ) ((3 * 67 : ℕ) : ZMod 8) = 1 := by
      refine e8c_eq_one ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
      · norm_num at h3
      · exact not_two_dvd_of_mod_four 67 (by norm_num) hp
    have h8 : K2pFinal.chi8C ((3 * 67 : ℕ) : ZMod 8) = 1 := by
      have hh : ZMod.χ₈ ((201 : ℕ) : ZMod 8) = 1 := by decide
      show ((ZMod.χ₈ ((201 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
      rw [hh]; norm_num
    rw [hg, Bchi_eq_neg_h1 67 (by norm_num), OctalUltimate.h1_sixtyseven, hB0,
      BerndtPilot4.BchiPsi8_sixtyseven, hc8, he, h8]
    norm_num

-- ------ E-блок базы 10 ------------------------------------------------------

/-- ВИТРИНА p = 7: E-блок (B1) базы 10 выполнен (инстанс проверен ядром). -/
theorem EblockB1_b10_seven : EblockB1_b10 7 := by
  have hc10 : ((chi 7 10 : ℤ) : ℂ) = -1 := by
    rw [show chi 7 10 = -1 by decide]; norm_num
  constructor
  · have hg : (gamma 7 10 1 : ℂ) = 0 := by
      exact_mod_cast (show gamma 7 10 1 = 0 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 7 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]; exact e10c_eq_one (by decide : ¬ 2 ∣ 7) (by decide : ¬ 5 ∣ 7)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 7 : ℕ) : ZMod 10) = -1 := by
      rw [one_mul]
      have hu : IsUnit ((7 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 7).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, Bchi_eq_neg_h1 7 (by norm_num), OctalClose.h1_seven,
      BerndtPilot5.BchiPsi10_zero_seven, BerndtPilot5.BchiPsi10_five_seven,
      hc10, he, hpsi]
    norm_num
  · have hg : (gamma 7 10 3 : ℂ) = 2 := by
      exact_mod_cast (show gamma 7 10 3 = 2 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 7 : ℕ) : ZMod 10) = 1 := by
      refine e10c_eq_one ?_ ?_
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
        · norm_num at h3
        · exact not_two_dvd_of_mod_four 7 (by norm_num) hp
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h3 | hp
        · norm_num at h3
        · exact not_five_dvd_of_ne_five 7 (by norm_num) hp
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 7 : ℕ) : ZMod 10) = 1 := by
      have hu : IsUnit ((21 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 21).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((21 : ℕ) : ZMod 10) = 1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, Bchi_eq_neg_h1 7 (by norm_num), OctalClose.h1_seven,
      BerndtPilot5.BchiPsi10_zero_seven, BerndtPilot5.BchiPsi10_five_seven,
      hc10, he, hpsi]
    norm_num

/-- ВИТРИНА p = 67: E-блок (B1) базы 10 выполнен (инстанс проверен ядром). -/
theorem EblockB1_b10_sixtyseven : EblockB1_b10 67 := by
  have hc10 : ((chi 67 10 : ℤ) : ℂ) = 1 := by
    rw [show chi 67 10 = 1 by decide]; norm_num
  have hB0 : BerndtPilot5.BchiPsi10_zero 67 = -4 := by
    rw [BerndtPilot5.BchiPsi10_zero_eq 67 (by norm_num), Bchi_eq_neg_h1 67 (by norm_num),
      OctalUltimate.h1_sixtyseven, chiP_eq_chi_cast 67 2, chiP_eq_chi_cast 67 5,
      (show ((chi 67 2 : ℤ) : ℂ) = -1 by rw [show chi 67 2 = -1 by decide]; norm_num),
      (show ((chi 67 5 : ℤ) : ℂ) = -1 by rw [show chi 67 5 = -1 by decide]; norm_num)]
    norm_num
  constructor
  · have hg : (gamma 67 10 1 : ℂ) = 0 := by
      exact_mod_cast (show gamma 67 10 1 = 0 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((1 * 67 : ℕ) : ZMod 10) = 1 := by
      rw [one_mul]; exact e10c_eq_one (by decide : ¬ 2 ∣ 67) (by decide : ¬ 5 ∣ 67)
    have hpsi : BerndtPilot5.chi5lift10 ((1 * 67 : ℕ) : ZMod 10) = -1 := by
      rw [one_mul]
      have hu : IsUnit ((67 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 67).mpr ⟨by decide, by decide⟩
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, Bchi_eq_neg_h1 67 (by norm_num), OctalUltimate.h1_sixtyseven,
      hB0, BerndtPilot5.BchiPsi10_five_sixtyseven,
      hc10, he, hpsi]
    norm_num
  · have hg : (gamma 67 10 3 : ℂ) = 0 := by
      exact_mod_cast (show gamma 67 10 3 = 0 by decide)
    have he : (1 : MulChar (ZMod 10) ℂ) ((3 * 67 : ℕ) : ZMod 10) = 1 := by
      refine e10c_eq_one ?_ ?_
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hd with h3 | hp
        · norm_num at h3
        · exact not_two_dvd_of_mod_four 67 (by norm_num) hp
      · intro hd
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp hd with h3 | hp
        · norm_num at h3
        · exact not_five_dvd_of_ne_five 67 (by norm_num) hp
    have hpsi : BerndtPilot5.chi5lift10 ((3 * 67 : ℕ) : ZMod 10) = 1 := by
      have hu : IsUnit ((201 : ℕ) : ZMod 10) :=
        (BerndtPilot5.isUnit_zmod_ten_iff 201).mpr ⟨by decide, by decide⟩
      show BerndtPilot5.chi5lift10 ((201 : ℕ) : ZMod 10) = 1
      rw [BerndtPilot5.chi5lift10_apply hu, OctalSpike.chiP_natCast_eq_legendreSym]
      norm_num
    rw [hg, Bchi_eq_neg_h1 67 (by norm_num), OctalUltimate.h1_sixtyseven,
      hB0, BerndtPilot5.BchiPsi10_five_sixtyseven,
      hc10, he, hpsi]
    norm_num

-- ------ полный конвейер: E-блок ⇒ Th 7.1 / Th 8.1 (витрины) ----------------

/-- ВИТРИНА p = 7: полный конвейер E-блок ⇒ `BerndtTh71_b8` (ветвь Th.3, 7 mod 8). -/
theorem BerndtTh71_b8_via_Eblock_seven : BerndtPilot2.BerndtTh71_b8 7 :=
  BerndtTh71_b8_of_Eblock 7 (by norm_num) EblockB1_b8_seven

/-- ВИТРИНА p = 67: полный конвейер E-блок ⇒ `BerndtTh71_b8` (ветвь H8, 3 mod 8). -/
theorem BerndtTh71_b8_via_Eblock_sixtyseven : BerndtPilot2.BerndtTh71_b8 67 :=
  BerndtTh71_b8_of_Eblock 67 (by norm_num) EblockB1_b8_sixtyseven

/-- ВИТРИНА p = 7: полный конвейер E-блок (базы 5, 10) ⇒ `BerndtTh81_b10`. -/
theorem BerndtTh81_b10_via_Eblock_seven : BerndtPilot3.BerndtTh81_b10 7 :=
  BerndtTh81_b10_of_Eblock 7 (by norm_num) EblockB1_b5_seven EblockB1_b10_seven

/-- ВИТРИНА p = 67: полный конвейер E-блок (базы 5, 10) ⇒ `BerndtTh81_b10`. -/
theorem BerndtTh81_b10_via_Eblock_sixtyseven : BerndtPilot3.BerndtTh81_b10 67 :=
  BerndtTh81_b10_of_Eblock 67 (by norm_num) EblockB1_b5_sixtyseven EblockB1_b10_sixtyseven

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms BerndtPilot7.Bchi_eq_neg_h1
#print axioms BerndtPilot7.BchiPsi5_zero_eq
#print axioms BerndtPilot7.BerndtTh71_b8_of_Eblock
#print axioms BerndtPilot7.BerndtTh81_b10_of_Eblock
#print axioms BerndtPilot7.EblockB1_b5_sixtyseven
#print axioms BerndtPilot7.BerndtTh81_b10_via_Eblock_sixtyseven

end BerndtPilot7
