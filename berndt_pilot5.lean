import berndt_pilot4
import k5p_final

/-!
# berndt_pilot5.lean — BERNDT-LEAN-5: кирпич №5 — лифты (B3), тривиальный ψ₀ и ψ₅^{(10)}

Пятый Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22** (1976),
261–304: интервалы k/8 — гл. 7, h/10 — гл. 8). Продолжение `berndt_pilot4.lean`.

Это КИРПИЧ 5 плана отчёта `berndt_lean4_report.md` §6: «энумерация X₈⁺/X₁₀⁺ и лифты (B3)» —
правила подъёма B-чисел `B_{χψ}` для импримитивных ψ (SUZ'95 Eq. (10)):

    B_{χψ} = Π_{q|b, q∤f}(1 − χψ_f(q))·B_{χψ_f},   ψ_f примитивен mod f = cond ψ.  (B3)

Формализованы три безусловных тождества-лифта, закрывающие вклад тривиального ψ₀ в (B1)
для баз 8 и 10 и вклад лифта ψ₅ с mod 5 на mod 10:

* `BchiPsi8_zero_eq`  : `B_{χψ₀^{(8)}}  = (1 − χ_p(2))·B_χ`;
* `BchiPsi10_zero_eq` : `B_{χψ₀^{(10)}} = (1 − χ_p(2))(1 − χ_p(5))·B_χ`;
* `BchiPsi10_five_eq` : `B_{χψ₅^{(10)}} = (1 − χ_p(2)·ψ₅(2))·B_{χψ₅}` (= `(1 + χ_p(2))·B_{χψ₅}`
  при ψ₅(2) = −1), где `B_{χψ₅} = BerndtPilot4.BchiPsi5` (мост = −h(−5p) — кирпич 4).

## Механизм (все три — композиция элементарных суммовых фактов)

1. **Весовой период**: `Sslot p (L·p) = L·Sslot p p`, где `Sslot p N = Σ_{k<N} k·χ_p(k)` —
   индукция по L с использованием `Σ_{k<p} χ_p(k) = 0` (полный период, `chiP_period_zero`;
   доказано через `K5pFinal.sum_period_chi_zero_M` со свидетелем b = −1, т.к. p ≡ 3 mod 4).
2. **Переиндексация делителей**: `Σ_{k<dM, d|k} f k = Σ_{m<M} f(dm)` (+ дополнение),
   что даёт разложение по чётности/делимости на 5 и 10.
3. **Нулевая сумма произведения** `Σ_{k<5p} χ_p(k)χ_5(k) = 0` — через MulChar
   `GlueM.chi5pM` (`K5pFinal.chi5pC_eq_chi5pM` + `K5pFinal.sum_period_chi_zero_M`).

Итог: (B1)-блок для b = 8 и b = 10 теперь полностью «вычислим» покомпонентно:
нужны только значения χ(b), ψ̄(kp) (E-блок — research-кирпич 6) и мосты кирпича 4.

## Честные оговорки

* Домен всех трёх теорем: p простое, p ≡ 3 (mod 4) — класс-числовой случай; вне этого
  домена тождества тоже верны численно, но здесь доказаны в этой форме (используется
  нечётность: свидетеля −1 для нулевой суммы периода).
* Сам E-блок (B1) — тождество `γ_{b,k} = −B_χ + (χ(b)/φ(b))Σ ψ̄(kp)B_{χψ}` —
  остаётся research-кирпичом 6; данный файл его не формализует.
* Комплексные (невещественные) ψ не рассматривались; ψ₅ здесь всегда квадратичный (·/5).

0 sorry / axiom / admit / native_decide / unsafe. Витрины: p = 7, 19, 31, 67.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open scoped BigOperators

namespace BerndtPilot5

-- ============================================================
-- §0. ПРЕДМЕТ: ТРИВИАЛЬНЫЕ ψ И ЛИФТ ψ₅ С mod 5 НА mod 10
-- ============================================================

/-- Тривиальный (главный) характер mod 8 (MulChar-версия: 1 на нечётных, 0 на чётных). -/
abbrev e8c : MulChar (ZMod 8) ℂ := 1

/-- Тривиальный (главный) характер mod 10 (1 на классах, взаимно простых с 10). -/
abbrev e10c : MulChar (ZMod 10) ℂ := 1

/-- **Лифт ψ₅**: квадратичный характер `(·/5)` с mod 5 поднят на mod 10
(по необратимым классам mod 10 — ноль). Реализован как `MulChar.ofUnitHom`
композиции приведения `(ZMod 10)ˣ → (ZMod 5)ˣ` с `(chiP 5).toUnitHom`. -/
noncomputable def chi5lift10 : MulChar (ZMod 10) ℂ :=
  MulChar.ofUnitHom ((OctalSpike.chiP 5).toUnitHom.comp
    (Units.map (ZMod.castHom (by norm_num : 5 ∣ 10) (ZMod 5)).toMonoidHom))

/-- `B_{χψ₀}` для b = 8: обобщённое число Бернулли пары χ_p и тривиального характера mod 8
(`(1/(8p))·Σ_{k<8p} k·χ_p(k)·ψ₀(k)`; ψ₀ = 0 на чётных). -/
abbrev BchiPsi8_zero (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 8 (OctalSpike.chiP p) e8c

/-- `B_{χψ₀}` для b = 10 (тривиальный характер mod 10). -/
abbrev BchiPsi10_zero (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 10 (OctalSpike.chiP p) e10c

/-- `B_{χψ₅^{(10)}}` для b = 10 (лифт ψ₅ с mod 5). -/
abbrev BchiPsi10_five (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 10 (OctalSpike.chiP p) chi5lift10

-- ============================================================
-- §1. ЗНАЧЕНИЯ: ЕДИНИЦЫ ZMod 8/10 И ТРИВИАЛЬНЫЕ/ЛИФТОВЫЕ ХАРАКТЕРЫ
-- ============================================================

/-- `k % 2 = 1 ↔ ¬ 2 ∣ k`. -/
lemma odd_iff_not_dvd_two (k : ℕ) : k % 2 = 1 ↔ ¬ (2 ∣ k) := by omega

/-- `k % 5 ≠ 0 ↔ ¬ 5 ∣ k`. -/
lemma not_dvd_five_iff (k : ℕ) : k % 5 ≠ 0 ↔ ¬ (5 ∣ k) := by
  rw [Nat.dvd_iff_mod_eq_zero]

/-- Обратимость в ZMod 8 ⟺ нечётность: `IsUnit (k : ZMod 8) ↔ ¬ 2 ∣ k`. -/
lemma isUnit_zmod_eight_iff (k : ℕ) : IsUnit ((k : ℕ) : ZMod 8) ↔ ¬ (2 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime]
  show Nat.Coprime k 8 ↔ ¬ (2 ∣ k)
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.coprime_pow_right_iff (by norm_num : 0 < 3),
    Nat.coprime_two_right, Nat.odd_iff]
  exact odd_iff_not_dvd_two k

/-- Обратимость в ZMod 10: `IsUnit (k : ZMod 10) ↔ ¬ 2 ∣ k ∧ ¬ 5 ∣ k`. -/
lemma isUnit_zmod_ten_iff (k : ℕ) :
    IsUnit ((k : ℕ) : ZMod 10) ↔ ¬ (2 ∣ k) ∧ ¬ (5 ∣ k) := by
  rw [ZMod.isUnit_iff_coprime]
  show Nat.Coprime k 10 ↔ ¬ (2 ∣ k) ∧ ¬ (5 ∣ k)
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.coprime_mul_iff_right]
  rw [Nat.coprime_two_right, Nat.odd_iff]
  constructor
  · rintro ⟨h, h5⟩
    exact ⟨(odd_iff_not_dvd_two k).mp h, by
      rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)] at h5⟩
  · rintro ⟨h2, h5⟩
    exact ⟨(odd_iff_not_dvd_two k).mpr h2, by
      rwa [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]⟩

/-- **Значение e8c**: `ψ₀^{(8)}(k) = 1`, если k нечётно, и 0 в противном случае. -/
lemma e8c_natCast (k : ℕ) : e8c ((k : ℕ) : ZMod 8) = (if ¬ (2 ∣ k) then (1 : ℂ) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 8)
  · rw [MulChar.one_apply h, if_pos ((isUnit_zmod_eight_iff k).mp h)]
  · rw [MulChar.map_nonunit _ h, if_neg (fun hc => h ((isUnit_zmod_eight_iff k).mpr hc))]

/-- **Значение e10c**: `ψ₀^{(10)}(k) = 1`, если `(k,10) = 1`, и 0 иначе. -/
lemma e10c_natCast (k : ℕ) : e10c ((k : ℕ) : ZMod 10) =
    (if ¬ (2 ∣ k) ∧ ¬ (5 ∣ k) then (1 : ℂ) else 0) := by
  by_cases h : IsUnit ((k : ℕ) : ZMod 10)
  · rw [MulChar.one_apply h, if_pos ((isUnit_zmod_ten_iff k).mp h)]
  · rw [MulChar.map_nonunit _ h, if_neg (fun hc => h ((isUnit_zmod_ten_iff k).mpr hc))]

/-- **Значение лифта на обратимых**: `chi5lift10 k = (k/5)` при `(k,10)=1`. -/
lemma chi5lift10_apply {k : ℕ} (h : IsUnit ((k : ℕ) : ZMod 10)) :
    chi5lift10 ((k : ℕ) : ZMod 10) = OctalSpike.chiP 5 ((k : ℕ) : ZMod 5) := by
  rw [chi5lift10, ← h.unit_spec, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MulChar.coe_toUnitHom, Units.coe_map]
  change OctalSpike.chiP 5 ((ZMod.castHom (by norm_num : 5 ∣ 10) (ZMod 5)) (↑h.unit))
    = OctalSpike.chiP 5 ((k : ℕ) : ZMod 5)
  rw [ZMod.castHom_apply, h.unit_spec, ZMod.cast_natCast (by norm_num : 5 ∣ 10) k]

/-- **Значение лифта на необратимых**: ноль. -/
lemma chi5lift10_apply_not {k : ℕ} (h : ¬ IsUnit ((k : ℕ) : ZMod 10)) :
    chi5lift10 ((k : ℕ) : ZMod 10) = 0 :=
  MulChar.apply_eq_zero_iff.mpr h

-- ============================================================
-- §2. СУММОВЫЕ ФАКТЫ: ПЕРИОД, ПЕРЕИНДЕКСАЦИЯ, НУЛЬ ПРОИЗВЕДЕНИЯ
-- ============================================================

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N` (нулевой член сумм ниже равен нулю). -/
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

/-- **Дополнение к d-кратным**: `Σ_{k<dM, d∤k} f k = Σ_{k<dM} f k − Σ_{m<M} f(d·m)`. -/
lemma sum_range_filter_not_dvd (d M : ℕ) (hd : 0 < d) (f : ℕ → ℂ) :
    (∑ k ∈ (Finset.range (d * M)).filter (fun k => ¬ (d ∣ k)), f k)
      = (∑ k ∈ Finset.range (d * M), f k) - ∑ m ∈ Finset.range M, f (d * m) := by
  have h := Finset.sum_filter_add_sum_filter_not (s := Finset.range (d * M))
    (p := fun k => d ∣ k) (f := f)
  rw [sum_range_filter_dvd d M hd f] at h
  rw [← h]
  ring

/-- **Нулевая сумма χ_p по полному периоду** (p ≡ 3 mod 4; свидетель нетривиальности b = −1). -/
lemma chiP_period_zero (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (∑ k ∈ Finset.range p, OctalSpike.chiP p (k : ZMod p)) = 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine K5pFinal.sum_period_chi_zero_M p ⟨-1, ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩, ?_⟩
  show OctalSpike.chiP p (-1 : ZMod p) ≠ 1
  rw [show OctalSpike.chiP p (-1 : ZMod p) = (-1 : ℂ) from AnalyticL.chi_p_neg_one p hp3]
  norm_num

/-- Усечённая взвешенная сумма `Σ_{k<N} k·χ_p(k)`. -/
def Sslot (p : ℕ) [Fact p.Prime] (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, (k : ℂ) * OctalSpike.chiP p (k : ZMod p)

/-- **Весовой период**: `Σ_{k<Lp} k·χ_p(k) = L·Σ_{k<p} k·χ_p(k)`
(индукция по L; в блоке сдвига работает `Σ_{j<p} χ_p(j) = 0`). -/
lemma Sslot_period (p L : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    Sslot p (L * p) = (L : ℂ) * Sslot p p := by
  induction L with
  | zero => simp [Sslot]
  | succ L ih =>
    have hstep :
        (∑ k ∈ Finset.range ((L + 1) * p), (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
          = (∑ k ∈ Finset.range (L * p), (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
            + ((L : ℂ) * (p : ℂ)) * (∑ j ∈ Finset.range p, OctalSpike.chiP p (j : ZMod p))
            + (∑ j ∈ Finset.range p, (j : ℂ) * OctalSpike.chiP p (j : ZMod p)) := by
      rw [Nat.succ_mul, Finset.sum_range_add]
      have hblock : (∑ j ∈ Finset.range p,
          ((L * p + j : ℕ) : ℂ) * OctalSpike.chiP p (((L * p + j : ℕ)) : ZMod p))
          = ((L : ℂ) * (p : ℂ)) * (∑ j ∈ Finset.range p, OctalSpike.chiP p (j : ZMod p))
            + (∑ j ∈ Finset.range p, (j : ℂ) * OctalSpike.chiP p (j : ZMod p)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hcast : (((L * p + j : ℕ)) : ZMod p) = ((j : ℕ) : ZMod p) := by
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, zero_add]
        rw [hcast]
        push_cast
        ring
      rw [hblock]
      ring
    rw [show Sslot p ((L + 1) * p)
        = (∑ k ∈ Finset.range ((L + 1) * p), (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
        from rfl, hstep,
      show (∑ k ∈ Finset.range (L * p), (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
        = Sslot p (L * p) from rfl,
      show (∑ j ∈ Finset.range p, (j : ℂ) * OctalSpike.chiP p (j : ZMod p))
        = Sslot p p from rfl,
      ih, chiP_period_zero p hp3]
    push_cast
    ring

/-- Взвешенная сумма ψ₅-пары: `Σ_{k<5p} k·χ_p(k)·ψ₅(k)`. -/
def H5 (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ k ∈ Finset.range (5 * p),
    (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))

/-- Невесовая сумма ψ₅-пары: `Σ_{k<5p} χ_p(k)·ψ₅(k)` (= 0, произведение нетривиальных). -/
def H5chi (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ k ∈ Finset.range (5 * p),
    OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5)

/-- **Нуль произведения**: `Σ_{k<5p} χ_p(k)·ψ₅(k) = 0` — значения равны
`GlueM.chi5pM p hp5 (k : ZMod (5p))`, а сумма нетривиального MulChar по периоду — 0. -/
lemma H5chi_eq_zero (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) : H5chi p = 0 := by
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3
  haveI : NeZero (5 * p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have hpoint : ∀ k : ℕ,
      OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5)
        = GlueM.chi5pM p hp5 ((k : ℕ) : ZMod (5 * p)) := by
    intro k
    rw [← K5pFinal.chi5pC_eq_chi5pM p hp5 k]
    unfold K5pIdentity.chi5pC K5pGround.chi5p
    rw [show OctalSpike.chiP 5 ((k : ℕ) : ZMod 5) = (legendreSym 5 (k : ℤ) : ℂ) from
        OctalSpike.chiP_natCast_eq_legendreSym 5 k,
      show OctalSpike.chiP p ((k : ℕ) : ZMod p) = (legendreSym p (k : ℤ) : ℂ) from
        OctalSpike.chiP_natCast_eq_legendreSym p k]
    push_cast
    ring
  calc H5chi p
      = ∑ k ∈ Finset.range (5 * p), GlueM.chi5pM p hp5 ((k : ℕ) : ZMod (5 * p)) :=
        Finset.sum_congr rfl (fun k _ => hpoint k)
    _ = 0 := K5pFinal.sum_period_chi_zero_M (5 * p) (K5pFinal.chi5pM_nontrivial p hp3 hp5)

-- ============================================================
-- §3. ТРИ ГЛАВНЫХ ЛИФТА (B3)
-- ============================================================

/-- **ЛИФТ (B3), b = 8, тривиальный ψ₀:** `B_{χψ₀^{(8)}} = (1 − χ_p(2))·B_χ`.

Механизм: `B_{χψ₀} = (1/8p)(Σ_{k<8p} kχ(k) − Σ_{m<4p} 2mχ(2m))`
= `(1/8p)(8·Sp − 2χ(2)·4·Sp)` = `(1−χ(2))·Sp/p = (1−χ(2))·B_χ`. -/
theorem BchiPsi8_zero_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi8_zero p
      = (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)) * VarianceTh2.Bchi p (OctalSpike.chiP p) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hp0 : (p : ℂ) ≠ 0 := by
    have h := (Fact.out : p.Prime).ne_zero
    exact_mod_cast h
  have h8p : 1 ≤ 8 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  -- (A) мост: BchiPsi8_zero = (8p)⁻¹ · range-сумма
  have hA : BchiPsi8_zero p = ((8 * p : ℕ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range (8 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e8c (k : ZMod 8))) := by
    unfold BchiPsi8_zero VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 8]
    congr 1
    exact (sum_range_eq_sum_Icc h8p _ (by simp)).symm
  -- (B) почленно: значение e8c → разность «все − чётные»
  have hterm : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e8c (k : ZMod 8))
        = (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0) := by
    intro k
    rw [e8c_natCast k]
    by_cases h : 2 ∣ k <;> simp [h]
  -- (C) переиндексация чётной части: k = 2m
  have hsplit :
      (∑ k ∈ Finset.range (8 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ m ∈ Finset.range (4 * p),
            (((2 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p) := by
    rw [show (8 : ℕ) * p = 2 * (4 * p) by ring]
    have h1 : (∑ k ∈ Finset.range (2 * (4 * p)),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (2 * (4 * p)),
            (if 2 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 2 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter]
    exact sum_range_filter_dvd 2 (4 * p) (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))
  -- (D) значение чётной суммы: Σ_{m<4p} 2m·χ(2m) = 2χ(2)·Sslot p (4p)
  have hEven :
      (∑ m ∈ Finset.range (4 * p),
          (((2 * m : ℕ)) : ℂ) * OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p))
        = 2 * OctalSpike.chiP p ((2 : ℕ) : ZMod p) * Sslot p (4 * p) := by
    rw [Sslot, Finset.mul_sum]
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
  -- (E) главная сумма
  have hmain :
      (∑ k ∈ Finset.range (8 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e8c (k : ZMod 8)))
        = 8 * (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)) * Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (8 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e8c (k : ZMod 8)))
        = ∑ k ∈ Finset.range (8 * p),
            ((k : ℂ) * OctalSpike.chiP p (k : ZMod p)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [h1, Finset.sum_sub_distrib, hsplit, hEven]
    rw [show (∑ x ∈ Finset.range (8 * p), (x : ℂ) * OctalSpike.chiP p (x : ZMod p))
        = Sslot p (8 * p) from rfl, Sslot_period p 8 hp3, Sslot_period p 4 hp3]
    ring
  -- (F) мост к Bchi
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) = (p : ℂ)⁻¹ * Sslot p p := by
    unfold VarianceTh2.Bchi
    congr 1
    exact (sum_range_eq_sum_Icc hp1 _ (by simp)).symm
  rw [hA, hmain, hB]
  have h8 : ((8 * p : ℕ) : ℂ) = 8 * (p : ℂ) := by push_cast; ring
  rw [h8]
  field_simp
  try ring

/-- **ЛИФТ (B3), b = 10, тривиальный ψ₀:** `B_{χψ₀^{(10)}} = (1−χ(2))(1−χ(5))·B_χ`.

Механизм: включение–исключение по `[2∤k]·[5∤k] = 1 − [2|k] − [5|k] + [10|k]`
и три переиндексации (k = 2m, 5m, 10m) с весовым периодом. -/
theorem BchiPsi10_zero_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi10_zero p
      = (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p))
        * (1 - OctalSpike.chiP p ((5 : ℕ) : ZMod p))
        * VarianceTh2.Bchi p (OctalSpike.chiP p) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hp0 : (p : ℂ) ≠ 0 := by
    have h := (Fact.out : p.Prime).ne_zero
    exact_mod_cast h
  have h10p : 1 ≤ 10 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  -- (A) мост
  have hA : BchiPsi10_zero p = ((10 * p : ℕ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e10c (k : ZMod 10))) := by
    unfold BchiPsi10_zero VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 10]
    congr 1
    exact (sum_range_eq_sum_Icc h10p _ (by simp)).symm
  -- (B) включение–исключение индикатора
  have hE2 : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e10c (k : ZMod 10))
        = (k : ℂ) * OctalSpike.chiP p (k : ZMod p)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0)
          - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0)
          + (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 10 ∣ k then (1 : ℂ) else 0) := by
    intro k
    have h10 : 10 ∣ k ↔ 2 ∣ k ∧ 5 ∣ k := by
      constructor
      · intro h; exact ⟨dvd_trans (by norm_num : 2 ∣ 10) h, dvd_trans (by norm_num : 5 ∣ 10) h⟩
      · rintro ⟨h2, h5⟩
        exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
    have hind : (if ¬ (2 ∣ k) ∧ ¬ (5 ∣ k) then (1 : ℂ) else 0)
        = 1 - (if 2 ∣ k then (1 : ℂ) else 0) - (if 5 ∣ k then (1 : ℂ) else 0)
          + (if 10 ∣ k then (1 : ℂ) else 0) := by
      by_cases h2 : 2 ∣ k <;> by_cases h5 : 5 ∣ k <;> simp [h2, h5, h10]
    rw [e10c_natCast k, hind]
    ring
  -- (C) три переиндексации
  have hI2 : (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
      = 2 * OctalSpike.chiP p ((2 : ℕ) : ZMod p) * Sslot p (5 * p) := by
    have h1 : (∑ k ∈ Finset.range (10 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (10 * p),
            (if 2 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 2 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (10 : ℕ) * p = 2 * (5 * p) by ring]
    rw [sum_range_filter_dvd 2 (5 * p) (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))]
    rw [Sslot, Finset.mul_sum]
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
  have hI5 : (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0))
      = 5 * OctalSpike.chiP p ((5 : ℕ) : ZMod p) * Sslot p (2 * p) := by
    have h1 : (∑ k ∈ Finset.range (10 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (10 * p),
            (if 5 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 5 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (10 : ℕ) * p = 5 * (2 * p) by ring]
    rw [sum_range_filter_dvd 5 (2 * p) (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))]
    rw [Sslot, Finset.mul_sum]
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
  have hI10 : (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 10 ∣ k then (1 : ℂ) else 0))
      = 10 * (OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((5 : ℕ) : ZMod p))
        * Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (10 * p),
          (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 10 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (10 * p),
            (if 10 ∣ k then (k : ℂ) * OctalSpike.chiP p (k : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 10 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (10 : ℕ) * p = 10 * p by ring]
    rw [sum_range_filter_dvd 10 p (by norm_num)
      (fun k => (k : ℂ) * OctalSpike.chiP p (k : ZMod p))]
    rw [Sslot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hc10 : OctalSpike.chiP p ((10 : ℕ) : ZMod p)
        = OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((5 : ℕ) : ZMod p) := by
      have hcast : (((10 : ℕ)) : ZMod p)
          = (((2 : ℕ)) : ZMod p) * (((5 : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul]
    have hmul : OctalSpike.chiP p (((10 * m : ℕ)) : ZMod p)
        = (OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((5 : ℕ) : ZMod p))
          * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hcast : (((10 * m : ℕ)) : ZMod p)
          = (((10 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul, hc10]
    rw [hmul]
    push_cast
    ring
  -- (D) главная сумма
  have hmain :
      (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e10c (k : ZMod 10)))
        = 10 * (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p))
          * (1 - OctalSpike.chiP p ((5 : ℕ) : ZMod p)) * Sslot p p := by
    have h1 : (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * e10c (k : ZMod 10)))
        = ∑ k ∈ Finset.range (10 * p),
            ((k : ℂ) * OctalSpike.chiP p (k : ZMod p)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 2 ∣ k then (1 : ℂ) else 0)
              - (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 5 ∣ k then (1 : ℂ) else 0)
              + (k : ℂ) * OctalSpike.chiP p (k : ZMod p) * (if 10 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hE2 k)
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hI2, hI5, hI10]
    rw [show (∑ x ∈ Finset.range (10 * p), (x : ℂ) * OctalSpike.chiP p (x : ZMod p))
        = Sslot p (10 * p) from rfl,
      Sslot_period p 10 hp3, Sslot_period p 5 hp3, Sslot_period p 2 hp3]
    ring
  -- (E) мост к Bchi
  have hB : VarianceTh2.Bchi p (OctalSpike.chiP p) = (p : ℂ)⁻¹ * Sslot p p := by
    unfold VarianceTh2.Bchi
    congr 1
    exact (sum_range_eq_sum_Icc hp1 _ (by simp)).symm
  rw [hA, hmain, hB]
  have h10 : ((10 * p : ℕ) : ℂ) = 10 * (p : ℂ) := by push_cast; ring
  rw [h10]
  field_simp
  try ring

/-- **ЛИФТ (B3), b = 10, ψ₅ с mod 5 на mod 10:**
`B_{χψ₅^{(10)}} = (1 − χ_p(2)·ψ₅(2))·B_{χψ₅}` (в `BchiPsi5` кирпича 4).

Механизм: `Σ_{k<10p}[2∤k]·F₅(k) = Σ_{k<10p}F₅(k) − Σ_{m<5p}F₅(2m)`, где полная сумма
по блокам `(r, r+5p)` даёт `2Σ_{r<5p}F₅(r) + 5p·Σχ_pχ₅`, а `Σχ_pχ₅ = 0` (§2). -/
theorem BchiPsi10_five_eq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi10_five p
      = (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5))
        * BerndtPilot4.BchiPsi5 p := by
  classical
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hp0 : (p : ℂ) ≠ 0 := by
    have h := (Fact.out : p.Prime).ne_zero
    exact_mod_cast h
  have h10p : 1 ≤ 10 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  have h5p : 1 ≤ 5 * p := by
    have := (Fact.out : p.Prime).two_le; omega
  -- (A) мост
  have hA : BchiPsi10_five p = ((10 * p : ℕ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * chi5lift10 (k : ZMod 10))) := by
    unfold BchiPsi10_five VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 10]
    congr 1
    exact (sum_range_eq_sum_Icc h10p _ (by simp)).symm
  -- (B) почленно: лифт = ψ₅ · [2∤k]
  have hterm : ∀ k : ℕ,
      (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * chi5lift10 (k : ZMod 10))
        = (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
          - (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
            * (if 2 ∣ k then (1 : ℂ) else 0) := by
    intro k
    by_cases h2 : 2 ∣ k
    · have hnu : ¬ IsUnit ((k : ℕ) : ZMod 10) :=
        fun hu => ((isUnit_zmod_ten_iff k).mp hu).1 h2
      rw [chi5lift10_apply_not hnu, if_pos h2]
      ring
    · by_cases h5 : 5 ∣ k
      · have hnu : ¬ IsUnit ((k : ℕ) : ZMod 10) :=
          fun hu => ((isUnit_zmod_ten_iff k).mp hu).2 h5
        have hz : OctalSpike.chiP 5 ((k : ℕ) : ZMod 5) = 0 := by
          apply MulChar.map_nonunit
          intro hu
          have hc : Nat.Coprime k 5 := (ZMod.isUnit_iff_coprime k 5).mp hu
          have hc' : Nat.Coprime 5 k := Nat.coprime_comm.mp hc
          exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mp hc') h5
        rw [chi5lift10_apply_not hnu, hz, if_neg h2]
        ring
      · have hu : IsUnit ((k : ℕ) : ZMod 10) := (isUnit_zmod_ten_iff k).mpr ⟨h2, h5⟩
        rw [chi5lift10_apply hu, if_neg h2]
        ring
  -- (C) чётная переиндексация
  have hsplit :
      (∑ k ∈ Finset.range (10 * p),
          (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
            * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ m ∈ Finset.range (5 * p),
            (((2 * m : ℕ)) : ℂ) * (OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p)
              * OctalSpike.chiP 5 (((2 * m : ℕ)) : ZMod 5)) := by
    have h1 : (∑ k ∈ Finset.range (10 * p),
          (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
            * (if 2 ∣ k then (1 : ℂ) else 0))
        = ∑ k ∈ Finset.range (10 * p),
            (if 2 ∣ k then
              (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
              else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 2 ∣ k <;> simp [h]
    rw [h1, ← Finset.sum_filter, show (10 : ℕ) * p = 2 * (5 * p) by ring]
    exact sum_range_filter_dvd 2 (5 * p) (by norm_num)
      (fun k => (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5)))
  -- (D) полная сумма по блокам (r, r + 5p)
  have hblocks :
      (∑ k ∈ Finset.range (10 * p),
          (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5)))
        = 2 * H5 p + ((5 * p : ℕ) : ℂ) * H5chi p := by
    rw [show (10 : ℕ) * p = 5 * p + 5 * p by ring, Finset.sum_range_add]
    have hfirst : (∑ k ∈ Finset.range (5 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))) = H5 p := rfl
    have hsecond : (∑ j ∈ Finset.range (5 * p),
        ((5 * p + j : ℕ) : ℂ)
          * (OctalSpike.chiP p (((5 * p + j : ℕ)) : ZMod p)
            * OctalSpike.chiP 5 (((5 * p + j : ℕ)) : ZMod 5)))
        = H5 p + ((5 * p : ℕ) : ℂ) * H5chi p := by
      rw [H5, H5chi, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hcastp : (((5 * p + j : ℕ)) : ZMod p) = ((j : ℕ) : ZMod p) := by
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, zero_add]
      have hcast5 : (((5 * p + j : ℕ)) : ZMod 5) = ((j : ℕ) : ZMod 5) := by
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, zero_add]
      rw [hcastp, hcast5]
      push_cast
      ring
    rw [hfirst, hsecond]
    ring
  -- (E) чётная сумма: Σ_{m<5p} F₅(2m) = 2·χ(2)ψ₅(2)·H5
  have hEven :
      (∑ m ∈ Finset.range (5 * p),
          (((2 * m : ℕ)) : ℂ) * (OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p)
            * OctalSpike.chiP 5 (((2 * m : ℕ)) : ZMod 5)))
        = 2 * (OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5))
          * H5 p := by
    rw [H5, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hmulp : OctalSpike.chiP p (((2 * m : ℕ)) : ZMod p)
        = OctalSpike.chiP p ((2 : ℕ) : ZMod p) * OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
      have hcast : (((2 * m : ℕ)) : ZMod p)
          = (((2 : ℕ)) : ZMod p) * (((m : ℕ)) : ZMod p) := by push_cast; ring
      rw [hcast, map_mul]
    have hmul5 : OctalSpike.chiP 5 (((2 * m : ℕ)) : ZMod 5)
        = OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5) * OctalSpike.chiP 5 ((m : ℕ) : ZMod 5) := by
      have hcast : (((2 * m : ℕ)) : ZMod 5)
          = (((2 : ℕ)) : ZMod 5) * (((m : ℕ)) : ZMod 5) := by push_cast; ring
      rw [hcast, map_mul]
    rw [hmulp, hmul5]
    push_cast
    ring
  -- (F) главная сумма
  have hmain :
      (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * chi5lift10 (k : ZMod 10)))
        = 2 * (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)
            * OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5)) * H5 p := by
    have h1 : (∑ k ∈ Finset.range (10 * p),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * chi5lift10 (k : ZMod 10)))
        = ∑ k ∈ Finset.range (10 * p),
            ((k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
              - (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
                * (if 2 ∣ k then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [h1, Finset.sum_sub_distrib, hblocks, hsplit, hEven, H5chi_eq_zero p hp3]
    ring
  -- (G) мост к BchiPsi5 кирпича 4
  have hB5 : BerndtPilot4.BchiPsi5 p = ((5 * p : ℕ) : ℂ)⁻¹ * H5 p := by
    unfold BerndtPilot4.BchiPsi5 VarianceTh2.BchiPsi
    rw [Nat.mul_comm p 5]
    congr 1
    exact (sum_range_eq_sum_Icc h5p _ (by simp)).symm
  rw [hA, hmain, hB5]
  have h10 : ((10 * p : ℕ) : ℂ) = 10 * (p : ℂ) := by push_cast; ring
  have h5c : ((5 * p : ℕ) : ℂ) = 5 * (p : ℂ) := by push_cast; ring
  rw [h10, h5c]
  field_simp
  push_cast
  try ring

-- ============================================================
-- §4. ВИТРИНЫ: p = 7, 19, 31, 67
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

/-- χ₇(2) = 1 (7 ≡ 7 mod 8). -/
theorem chiP_seven_two : OctalSpike.chiP 7 ((2 : ℕ) : ZMod 7) = 1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

/-- χ₁₉(2) = −1 (19 ≡ 3 mod 8). -/
theorem chiP_nineteen_two : OctalSpike.chiP 19 ((2 : ℕ) : ZMod 19) = -1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

/-- χ₃₁(2) = 1 (31 ≡ 7 mod 8). -/
theorem chiP_thirtyone_two : OctalSpike.chiP 31 ((2 : ℕ) : ZMod 31) = 1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

/-- χ₆₇(2) = −1 (67 ≡ 3 mod 8). -/
theorem chiP_sixtyseven_two : OctalSpike.chiP 67 ((2 : ℕ) : ZMod 67) = -1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

/-- ψ₅(2) = (2/5) = −1. -/
theorem chiP_five_two : OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5) = -1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

/-- χ₁₉(5) = 1. -/
theorem chiP_nineteen_five : OctalSpike.chiP 19 ((5 : ℕ) : ZMod 19) = 1 := by
  rw [OctalSpike.chiP_natCast_eq_legendreSym]
  norm_num

-- BchiPsi8_zero -----------------------------------------------------------

/-- ВИТРИНА p = 7 (7 mod 8): `B_{χψ₀} = (1−χ(2))B_χ = 0`. -/
theorem BchiPsi8_zero_seven : BchiPsi8_zero 7 = 0 := by
  rw [BchiPsi8_zero_eq 7 (by norm_num), chiP_seven_two]
  ring

/-- ВИТРИНА p = 31 (7 mod 8): `B_{χψ₀} = 0`. -/
theorem BchiPsi8_zero_thirtyone : BchiPsi8_zero 31 = 0 := by
  rw [BchiPsi8_zero_eq 31 (by norm_num), chiP_thirtyone_two]
  ring

-- BchiPsi10_zero ----------------------------------------------------------

/-- ВИТРИНА p = 7: `B_{χψ₀^{(10)}} = 0` (χ(2) = 1). -/
theorem BchiPsi10_zero_seven : BchiPsi10_zero 7 = 0 := by
  rw [BchiPsi10_zero_eq 7 (by norm_num), chiP_seven_two]
  ring

/-- ВИТРИНА p = 19: `B_{χψ₀^{(10)}} = 0` (χ(5) = 1). -/
theorem BchiPsi10_zero_nineteen : BchiPsi10_zero 19 = 0 := by
  rw [BchiPsi10_zero_eq 19 (by norm_num), chiP_nineteen_five]
  ring

-- BchiPsi10_five ----------------------------------------------------------

/-- ВИТРИНА p = 7: `B_{χψ₅^{(10)}} = (1+χ(2))·(−h₅) = 2·(−2) = −4`. -/
theorem BchiPsi10_five_seven : BchiPsi10_five 7 = -4 := by
  rw [BchiPsi10_five_eq 7 (by norm_num), BerndtPilot4.BchiPsi5_seven, chiP_seven_two,
    chiP_five_two]
  norm_num

/-- ВИТРИНА p = 19: `B_{χψ₅^{(10)}} = 0` (χ(2) = −1, множитель 1 + χ(2) = 0). -/
theorem BchiPsi10_five_nineteen : BchiPsi10_five 19 = 0 := by
  rw [BchiPsi10_five_eq 19 (by norm_num), BerndtPilot4.BchiPsi5_nineteen, chiP_nineteen_two,
    chiP_five_two]
  norm_num

/-- ВИТРИНА p = 31: `B_{χψ₅^{(10)}} = (1+χ(2))·(−4) = 2·(−4) = −8`. -/
theorem BchiPsi10_five_thirtyone : BchiPsi10_five 31 = -8 := by
  rw [BchiPsi10_five_eq 31 (by norm_num), BerndtPilot4.BchiPsi5_thirtyone, chiP_thirtyone_two,
    chiP_five_two]
  norm_num

/-- ВИТРИНА p = 67: `B_{χψ₅^{(10)}} = 0` (χ(2) = −1). -/
theorem BchiPsi10_five_sixtyseven : BchiPsi10_five 67 = 0 := by
  rw [BchiPsi10_five_eq 67 (by norm_num), BerndtPilot4.BchiPsi5_sixtyseven, chiP_sixtyseven_two,
    chiP_five_two]
  norm_num

end Showcases

-- ============================================================
-- §5. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms BerndtPilot5.BchiPsi8_zero_eq
#print axioms BerndtPilot5.BchiPsi10_zero_eq
#print axioms BerndtPilot5.BchiPsi10_five_eq
#print axioms BerndtPilot5.BchiPsi10_five_seven

end BerndtPilot5
