import eb8_attack

/-!
# eb8_crt.lean — ЭЛЕМЕНТАРНЫЙ CRT-ВЫВОД ключевой идентичности EB8-1 (см. eb8_attack_report.md §3)

Цель: для p ≡ 7 (mod 8) доказать БЕЗУСЛОВНО

    `Eb8Attack.S2int p = 16 * (p : ℤ) * (γ_{8,1} − γ_{8,3})`,

откуда (мост `BchiPsi8_eq_S2int` и кирпич 4) сразу следуют `EB8 1 p` и `Th3Remainder p` (№52).

Схема (элементарная, без аналитики):
* SHIFT-C / SHIFT-W — сдвиг-леммы о суммах χ по полному периоду (периодичность + границы);
* KEY — `Σ_{t<p} χ(8t+a)(8t+a) = 8·χ(8)·(BchiSum + p·Γ(m_a))` при `8·m_a = a(p+1)`;
* разложение `S2int` по `a = i mod 8` (χ₈ чётный убивает чётные a);
* гашение `BchiSum` (Σ_{a odd} χ₈(a) = 0) ⇒ `S2int = 8pχ(8)(Γ(m₁)−Γ(m₃)−Γ(m₅)+Γ(m₇))`;
* при p ≡ 7 (mod 8): `Γ(m_a) = γ_{8,a}` (границы восьмушек) и отражения `γ₅=γ₃, γ₇=γ₁`.

0 sorry / 0 axiom / 0 native_decide.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace Eb8Crt

-- ============================================================
-- §0. СЛУЖЕБНОЕ: Γ, разложение range, χ₈
-- ============================================================

/-- `Γ(m) = Σ_{0 ≤ r < m} χ_p(r)` — префиксная сумма характера. -/
def Gamma (p : ℕ) [Fact p.Prime] (m : ℕ) : ℤ :=
  ∑ r ∈ Finset.range m, GiriFreq.chi p r

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N`. -/
lemma range_eq_insert_Icc (N : ℕ) (hN : 1 ≤ N) :
    Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
  ext r
  constructor
  · intro h
    rw [Finset.mem_range] at h
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst r; simp
    · rw [Finset.mem_insert, Finset.mem_Icc]
      right
      omega
  · intro h
    rcases Finset.mem_insert.mp h with h0 | hicc
    · subst r
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_Icc] at hicc
      rw [Finset.mem_range]
      omega

/-- `χ_p(0) = 0`. -/
lemma chi_zero (p : ℕ) [Fact p.Prime] : GiriFreq.chi p 0 = 0 := by
  rw [GiriFreq.chi]
  simpa using legendreSym.at_zero p

/-- Периодичность: `χ_p(p + x) = χ_p(x)`. -/
lemma chi_period (p : ℕ) [Fact p.Prime] (x : ℕ) :
    GiriFreq.chi p (p + x) = GiriFreq.chi p x := by
  unfold GiriFreq.chi
  rw [legendreSym.mod p ((p + x : ℕ) : ℤ), legendreSym.mod p ((x : ℕ) : ℤ)]
  congr 1
  rw [← Int.natCast_emod (p + x) p, ← Int.natCast_emod x p]
  congr 1
  rw [Nat.add_comm p x]
  simpa using Nat.add_mul_mod_self_left x p 1

/-- `Σ_{r<p} χ_p(r) = 0` (полный период). -/
lemma chi_sum_range_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ r ∈ Finset.range p, GiriFreq.chi p r) = 0 := by
  rw [range_eq_insert_Icc p (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)]
  rw [Finset.sum_insert (by simp)]
  rw [chi_zero p, zero_add, GiriFreq.chi_sum_Icc_zero p hp2]

/-- `Σ_{r<p} χ_p(r)·r = BchiSum p` (range-форма; χ(0)·0 = 0). -/
lemma sum_range_mul_eq_BchiSum (p : ℕ) [Fact p.Prime] :
    (∑ r ∈ Finset.range p, GiriFreq.chi p r * ((r : ℕ) : ℤ)) = GiriFreq.BchiSum p := by
  rw [range_eq_insert_Icc p (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)]
  rw [Finset.sum_insert (by simp)]
  have h0 : GiriFreq.chi p 0 * ((0 : ℕ) : ℤ) = 0 := by
    rw [chi_zero p]
    simp
  rw [h0, zero_add]
  rfl

-- χ₈: значения и приведение по mod 8

/-- `χ₈(8t + a) = χ₈(a)` (зависимость только от класса mod 8). -/
lemma chi8_eq (t a : ℕ) :
    ZMod.χ₈ (((8 * t + a : ℕ) : ℤ)) = ZMod.χ₈ ((a : ℕ) : ℤ) := by
  have harg : ((((8 * t + a : ℕ) : ℤ)) : ZMod 8) = ((((a : ℕ) : ℤ)) : ZMod 8) := by
    rw [Int.cast_natCast, Int.cast_natCast]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [h8, zero_mul, zero_add]
  exact congrArg ZMod.χ₈ harg

lemma chi8_v0 : ZMod.χ₈ (((0 : ℕ) : ℤ)) = 0 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

lemma chi8_v1 : ZMod.χ₈ (((1 : ℕ) : ℤ)) = 1 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

lemma chi8_v2 : ZMod.χ₈ (((2 : ℕ) : ℤ)) = 0 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

lemma chi8_v3 : ZMod.χ₈ (((3 : ℕ) : ℤ)) = -1 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

lemma chi8_v4 : ZMod.χ₈ (((4 : ℕ) : ℤ)) = 0 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

lemma chi8_v5 : ZMod.χ₈ (((5 : ℕ) : ℤ)) = -1 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

lemma chi8_v6 : ZMod.χ₈ (((6 : ℕ) : ℤ)) = 0 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

lemma chi8_v7 : ZMod.χ₈ (((7 : ℕ) : ℤ)) = 1 := by
  rw [Int.cast_natCast, ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

-- ============================================================
-- §1. СДВИГ-ЛЕММЫ (SHIFT-C, SHIFT-W)
-- ============================================================

/-- **SHIFT-C:** `Σ_{t<p} χ(t + m) = 0`. -/
lemma chi_shift_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) :
    (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m)) = 0 := by
  have h1 : (∑ s ∈ Finset.Ico m (m + p), GiriFreq.chi p s)
      = ∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) := by
    rw [Finset.sum_Ico_eq_sum_range]
    rw [show m + p - m = p by omega]
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.add_comm m t]
  have hA := Finset.sum_range_add (fun s => GiriFreq.chi p s) m p
  have hcomm : (∑ x ∈ Finset.range p, GiriFreq.chi p (m + x))
      = ∑ x ∈ Finset.range p, GiriFreq.chi p (x + m) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_comm m x]
  rw [hcomm] at hA
  have hstep : (∑ s ∈ Finset.Ico m (m + p), GiriFreq.chi p s)
      = (∑ s ∈ Finset.range (m + p), GiriFreq.chi p s)
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s := by
    rw [h1]
    linarith [hA]
  have hpeak : (∑ s ∈ Finset.range (m + p), GiriFreq.chi p s)
      = (∑ s ∈ Finset.range p, GiriFreq.chi p s)
        + ∑ x ∈ Finset.range m, GiriFreq.chi p (p + x) := by
    have h := Finset.sum_range_add (fun s => GiriFreq.chi p s) p m
    rwa [Nat.add_comm p m] at h
  have hper : ∀ x, GiriFreq.chi p (p + x) = GiriFreq.chi p x := chi_period p
  have hroot : (∑ s ∈ Finset.range p, GiriFreq.chi p s) = 0 := chi_sum_range_zero p hp2
  calc (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m))
      = ∑ s ∈ Finset.Ico m (m + p), GiriFreq.chi p s := h1.symm
    _ = (∑ s ∈ Finset.range (m + p), GiriFreq.chi p s)
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s := hstep
    _ = ((∑ s ∈ Finset.range p, GiriFreq.chi p s)
          + ∑ x ∈ Finset.range m, GiriFreq.chi p (p + x))
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s := by rw [hpeak]
    _ = ((∑ s ∈ Finset.range p, GiriFreq.chi p s)
          + ∑ x ∈ Finset.range m, GiriFreq.chi p x)
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s := by
        rw [Finset.sum_congr rfl (fun x _ => hper x)]
    _ = 0 := by rw [hroot]; ring

/-- **SHIFT-W:** `Σ_{t<p} χ(t + m)·(t + m) = BchiSum p + p·Γ(m)`. -/
lemma chi_shift_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) :
    (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
      = GiriFreq.BchiSum p + (p : ℤ) * Gamma p m := by
  have h1 : (∑ s ∈ Finset.Ico m (m + p), GiriFreq.chi p s * ((s : ℕ) : ℤ))
      = ∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    rw [show m + p - m = p by omega]
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.add_comm m t]
  have hA := Finset.sum_range_add (fun s => GiriFreq.chi p s * ((s : ℕ) : ℤ)) m p
  have hcomm : (∑ x ∈ Finset.range p, GiriFreq.chi p (m + x) * ((m + x : ℕ) : ℤ))
      = ∑ x ∈ Finset.range p, GiriFreq.chi p (x + m) * ((x + m : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_comm m x]
  rw [hcomm] at hA
  have hstep : (∑ s ∈ Finset.Ico m (m + p), GiriFreq.chi p s * ((s : ℕ) : ℤ))
      = (∑ s ∈ Finset.range (m + p), GiriFreq.chi p s * ((s : ℕ) : ℤ))
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s * ((s : ℕ) : ℤ) := by
    rw [h1]
    linarith [hA]
  have hpeak : (∑ s ∈ Finset.range (m + p), GiriFreq.chi p s * ((s : ℕ) : ℤ))
      = (∑ s ∈ Finset.range p, GiriFreq.chi p s * ((s : ℕ) : ℤ))
        + ∑ x ∈ Finset.range m, GiriFreq.chi p (p + x) * ((p + x : ℕ) : ℤ) := by
    have h := Finset.sum_range_add (fun s => GiriFreq.chi p s * ((s : ℕ) : ℤ)) p m
    rwa [Nat.add_comm p m] at h
  have hper : ∀ x, GiriFreq.chi p (p + x) = GiriFreq.chi p x := chi_period p
  have hterm : ∀ x, GiriFreq.chi p (p + x) * ((p + x : ℕ) : ℤ)
      = GiriFreq.chi p x * ((x : ℕ) : ℤ) + (p : ℤ) * GiriFreq.chi p x := by
    intro x
    rw [hper x]
    have hcast : ((p + x : ℕ) : ℤ) = (p : ℤ) + (x : ℤ) := by push_cast; ring
    rw [hcast]; ring
  have hrootW : (∑ s ∈ Finset.range p, GiriFreq.chi p s * ((s : ℕ) : ℤ))
      = GiriFreq.BchiSum p := sum_range_mul_eq_BchiSum p
  calc (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
      = ∑ s ∈ Finset.Ico m (m + p), GiriFreq.chi p s * ((s : ℕ) : ℤ) := h1.symm
    _ = (∑ s ∈ Finset.range (m + p), GiriFreq.chi p s * ((s : ℕ) : ℤ))
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s * ((s : ℕ) : ℤ) := hstep
    _ = ((∑ s ∈ Finset.range p, GiriFreq.chi p s * ((s : ℕ) : ℤ))
          + ∑ x ∈ Finset.range m, GiriFreq.chi p (p + x) * ((p + x : ℕ) : ℤ))
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s * ((s : ℕ) : ℤ) := by rw [hpeak]
    _ = ((GiriFreq.BchiSum p)
          + ∑ x ∈ Finset.range m,
              (GiriFreq.chi p x * ((x : ℕ) : ℤ) + (p : ℤ) * GiriFreq.chi p x))
        - ∑ s ∈ Finset.range m, GiriFreq.chi p s * ((s : ℕ) : ℤ) := by
        rw [hrootW, Finset.sum_congr rfl (fun x _ => hterm x)]
    _ = GiriFreq.BchiSum p + (p : ℤ) * Gamma p m := by
        unfold Gamma
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        ring

-- ============================================================
-- §2. KEY: сумма по арифметической прогрессии конца периода
-- ============================================================

/-- **KEY:** при `8·m = a·(p+1)`

    `Σ_{t<p} χ(8t+a)·(8t+a) = 8·χ(8)·(BchiSum p + p·Γ(m))`.

Вывод: `8t+a = 8(t+m) − ap`, `χ(8t+a) = χ(8(t+m)) = χ(8)χ(t+m)`; затем SHIFT-W/SHIFT-C. -/
lemma key (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a m : ℕ) (hm : 8 * m = a * (p + 1)) :
    (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p m) := by
  have hmul : 8 * m = a * p + a := by
    rw [hm]; ring
  have hlin : ∀ t, 8 * (t + m) = a * p + (8 * t + a) := by
    intro t
    have h1 : 8 * (t + m) = 8 * t + 8 * m := by ring
    rw [h1, hmul]
    ring
  have hmod : ∀ t, GiriFreq.chi p (8 * t + a) = GiriFreq.chi p (8 * (t + m)) := by
    intro t
    unfold GiriFreq.chi
    rw [legendreSym.mod p ((8 * t + a : ℕ) : ℤ), legendreSym.mod p ((8 * (t + m) : ℕ) : ℤ)]
    congr 1
    rw [← Int.natCast_emod (8 * t + a) p, ← Int.natCast_emod (8 * (t + m)) p]
    congr 1
    rw [hlin t, Nat.add_comm (a * p) (8 * t + a)]
    exact (Nat.add_mul_mod_self_right (8 * t + a) a p).symm
  have hweight : ∀ t, ((8 * t + a : ℕ) : ℤ) = ((8 * (t + m) : ℕ) : ℤ) - ((a * p : ℕ) : ℤ) := by
    intro t
    have hZ : ((8 * (t + m) : ℕ) : ℤ) = ((a * p : ℕ) : ℤ) + ((8 * t + a : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← hlin t]
    linarith
  have hmul8 : ∀ s : ℕ, GiriFreq.chi p (8 * s) = GiriFreq.chi p 8 * GiriFreq.chi p s := by
    intro s
    unfold GiriFreq.chi
    push_cast
    rw [legendreSym.mul]
  have hterm : ∀ t, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ)
      = 8 * GiriFreq.chi p 8 * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p 8 * ((a * p : ℕ) : ℤ) * GiriFreq.chi p (t + m) := by
    intro t
    rw [hmod t, hweight t, hmul8 (t + m)]
    push_cast
    ring
  calc (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ))
      = ∑ t ∈ Finset.range p,
          (8 * GiriFreq.chi p 8 * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
            - GiriFreq.chi p 8 * ((a * p : ℕ) : ℤ) * GiriFreq.chi p (t + m)) :=
        Finset.sum_congr rfl (fun t _ => hterm t)
    _ = 8 * GiriFreq.chi p 8
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p 8 * ((a * p : ℕ) : ℤ)
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p m)
        - GiriFreq.chi p 8 * ((a * p : ℕ) : ℤ) * 0 := by
        rw [chi_shift_mul p hp2 m, chi_shift_zero p hp2 m]
    _ = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p m) := by ring

-- ============================================================
-- §3. РАЗЛОЖЕНИЕ S2int: χ₈-сумма по a = i mod 8 и разбиение range
-- ============================================================

/-- Разбиение: `Σ_{i < m·n} f i = Σ_{i<m} Σ_{j<n} f (i·n + j)`. -/
lemma sum_range_mul_nat (f : ℕ → ℤ) (m n : ℕ) :
    (∑ i ∈ Finset.range (m * n), f i)
      = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Внутренняя сумма по a ∈ [0,8): остаются a = 1,3,5,7 со знаками χ₈(a). -/
lemma inner_sum (p : ℕ) [Fact p.Prime] (t : ℕ) :
    (∑ a ∈ Finset.range 8, K2pGround.chi2p p ((8 * t + a : ℕ) : ℤ) * ((8 * t + a : ℕ) : ℤ))
      = GiriFreq.chi p (8 * t + 1) * ((8 * t + 1 : ℕ) : ℤ)
        - GiriFreq.chi p (8 * t + 3) * ((8 * t + 3 : ℕ) : ℤ)
        - GiriFreq.chi p (8 * t + 5) * ((8 * t + 5 : ℕ) : ℤ)
        + GiriFreq.chi p (8 * t + 7) * ((8 * t + 7 : ℕ) : ℤ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
  unfold K2pGround.chi2p GiriFreq.chi
  rw [chi8_eq t 0, chi8_eq t 1, chi8_eq t 2, chi8_eq t 3, chi8_eq t 4, chi8_eq t 5,
      chi8_eq t 6, chi8_eq t 7, chi8_v0, chi8_v1, chi8_v2, chi8_v3, chi8_v4, chi8_v5,
      chi8_v6, chi8_v7]
  ring

-- ============================================================
-- §4. ИДЕНТИЧНОСТЬ S2int
-- ============================================================

/-- `a·(p+1)/8 − 1 = a·p/8` при p ≡ 7 (mod 8), 1 ≤ a ≤ 7. -/
lemma div8_bound (p a : ℕ) (hp8 : p % 8 = 7) (ha1 : 1 ≤ a) (ha7 : a ≤ 7) :
    a * (p + 1) / 8 - 1 = a * p / 8 := by
  have hm := Nat.div_add_mod (a * p) 8
  have hmod : (a * p) % 8 = 8 - a := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (show a < 8 by omega), hp8]
    interval_cases a <;> norm_num
  have hlp : a * (p + 1) = 8 * (a * p / 8 + 1) := by
    calc a * (p + 1) = a * p + a := by ring
      _ = (8 * (a * p / 8) + (a * p) % 8) + a := by omega
      _ = 8 * (a * p / 8) + (8 - a) + a := by rw [hmod]
      _ = 8 * (a * p / 8 + 1) := by omega
  rw [hlp, Nat.mul_div_right (a * p / 8 + 1) (by norm_num : 0 < 8)]
  omega

/-- `Γ(m_a) = γ_{8,a}` при `m_a = a·(p+1)/8`, p ≡ 7 (mod 8), 1 ≤ a ≤ 7. -/
lemma Gamma_eq_gamma (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) {a : ℕ}
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7) :
    Gamma p (a * (p + 1) / 8) = GiriFreq.gamma p 8 a := by
  unfold Gamma GiriFreq.gamma
  rw [range_eq_insert_Icc (a * (p + 1) / 8) (show 1 ≤ a * (p + 1) / 8 by
    have h8a : 8 ≤ a * (p + 1) := by
      calc 8 ≤ p + 1 := by omega
        _ = 1 * (p + 1) := (one_mul _).symm
        _ ≤ a * (p + 1) := Nat.mul_le_mul_right (p + 1) ha1
    exact Nat.div_pos h8a (by norm_num))]
  rw [Finset.sum_insert (by simp)]
  rw [chi_zero p, zero_add]
  rw [div8_bound p a hp8 ha1 ha7]

/-- **ГЛАВНОЕ: `S2int p = 16 · p · (γ_{8,1} − γ_{8,3})` для p ≡ 7 (mod 8), p ≥ 7.** -/
theorem S2int_eq_gamma (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    Eb8Attack.S2int p = 16 * (p : ℤ) * (GiriFreq.gamma p 8 1 - GiriFreq.gamma p 8 3) := by
  haveI : Fact (p % 4 = 3) := ⟨by omega⟩
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hsplit : Eb8Attack.S2int p
      = ∑ t ∈ Finset.range p, ∑ a ∈ Finset.range 8,
          K2pGround.chi2p p ((8 * t + a : ℕ) : ℤ) * ((8 * t + a : ℕ) : ℤ) := by
    unfold Eb8Attack.S2int
    rw [Nat.mul_comm 8 p,
      sum_range_mul_nat (fun i => K2pGround.chi2p p ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ)) p 8]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro a _
    rw [Nat.mul_comm t 8]
  have hI1 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 1) * ((8 * t + 1 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (1 * (p + 1) / 8)) :=
    key p hp2 1 (1 * (p + 1) / 8) (by omega)
  have hI3 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 3) * ((8 * t + 3 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (3 * (p + 1) / 8)) :=
    key p hp2 3 (3 * (p + 1) / 8) (by omega)
  have hI5 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 5) * ((8 * t + 5 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (5 * (p + 1) / 8)) :=
    key p hp2 5 (5 * (p + 1) / 8) (by omega)
  have hI7 : (∑ t ∈ Finset.range p,
        GiriFreq.chi p (8 * t + 7) * ((8 * t + 7 : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (7 * (p + 1) / 8)) :=
    key p hp2 7 (7 * (p + 1) / 8) (by omega)
  have hG1 : Gamma p (1 * (p + 1) / 8) = GiriFreq.gamma p 8 1 :=
    Gamma_eq_gamma p hp8 (a := 1) (by norm_num) (by norm_num)
  have hG3 : Gamma p (3 * (p + 1) / 8) = GiriFreq.gamma p 8 3 :=
    Gamma_eq_gamma p hp8 (a := 3) (by norm_num) (by norm_num)
  have hG5 : Gamma p (5 * (p + 1) / 8) = GiriFreq.gamma p 8 5 :=
    Gamma_eq_gamma p hp8 (a := 5) (by norm_num) (by norm_num)
  have hG7 : Gamma p (7 * (p + 1) / 8) = GiriFreq.gamma p 8 7 :=
    Gamma_eq_gamma p hp8 (a := 7) (by norm_num) (by norm_num)
  have hrefl53 : GiriFreq.gamma p 8 5 = GiriFreq.gamma p 8 3 :=
    BerndtPilot.gamma_compl_eq p 8 3 hp2 (by norm_num) (GiriOctal.prime_not_dvd_eight p hp2)
      (Fact.out : p % 4 = 3) (by norm_num)
  have hrefl71 : GiriFreq.gamma p 8 7 = GiriFreq.gamma p 8 1 :=
    BerndtPilot.gamma_compl_eq p 8 1 hp2 (by norm_num) (GiriOctal.prime_not_dvd_eight p hp2)
      (Fact.out : p % 4 = 3) (by norm_num)
  have hchi : GiriFreq.chi p 8 = 1 := by
    rw [BerndtPilot7.chi_eight_eq_chi_two p hp2,
      OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
  calc Eb8Attack.S2int p
      = ∑ t ∈ Finset.range p, ∑ a ∈ Finset.range 8,
          K2pGround.chi2p p ((8 * t + a : ℕ) : ℤ) * ((8 * t + a : ℕ) : ℤ) := hsplit
    _ = ∑ t ∈ Finset.range p,
          (GiriFreq.chi p (8 * t + 1) * ((8 * t + 1 : ℕ) : ℤ)
            - GiriFreq.chi p (8 * t + 3) * ((8 * t + 3 : ℕ) : ℤ)
            - GiriFreq.chi p (8 * t + 5) * ((8 * t + 5 : ℕ) : ℤ)
            + GiriFreq.chi p (8 * t + 7) * ((8 * t + 7 : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro t _
        exact inner_sum p t
    _ = (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 1) * ((8 * t + 1 : ℕ) : ℤ))
        - (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 3) * ((8 * t + 3 : ℕ) : ℤ))
        - (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 5) * ((8 * t + 5 : ℕ) : ℤ))
        + (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + 7) * ((8 * t + 7 : ℕ) : ℤ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = (8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (1 * (p + 1) / 8)))
        - (8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (3 * (p + 1) / 8)))
        - (8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (5 * (p + 1) / 8)))
        + (8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Gamma p (7 * (p + 1) / 8))) := by
        rw [hI1, hI3, hI5, hI7]
    _ = 16 * (p : ℤ) * (GiriFreq.gamma p 8 1 - GiriFreq.gamma p 8 3) := by
        rw [hG1, hG3, hG5, hG7, hrefl53, hrefl71, hchi]
        ring

-- ============================================================
-- §5. СЛЕДСТВИЯ: EB8 1 и Th3Remainder (№52) — безусловно
-- ============================================================

/-- `B_{χψ₈} = 2(γ_{8,1} − γ_{8,3})` — B-формовая переупаковка `S2int_eq_gamma`. -/
theorem BchiPsi8_relation (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    BerndtPilot4.BchiPsi8 p
      = ((2 * ((GiriFreq.gamma p 8 1 : ℚ) - (GiriFreq.gamma p 8 3 : ℚ)) : ℚ) : ℂ) := by
  have hS := S2int_eq_gamma p hp8 hp7
  rw [Eb8Attack.BchiPsi8_eq_S2int p, hS]
  push_cast
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  field_simp
  ring

/-- **ТОЧКА `EB8 1` для общего p ≡ 7 (mod 8), p ≥ 7 — БЕЗУСЛОВНО.** -/
theorem eb8_one_general (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    BerndtPilot6.EB8 1 p := by
  haveI : Fact (p % 4 = 3) := ⟨by omega⟩
  exact Eb8Attack.EB8_one_of_B8rel p hp8 hp7 (BchiPsi8_relation p hp8 hp7)

/-- **№52 (`Th3Remainder`) для общего p ≡ 7 (mod 8), p ≥ 7 — БЕЗУСЛОВНО.** -/
theorem th3_remainder_general (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) : K2pTh3.Th3Remainder p :=
  Eb8Attack.th3_remainder_of_B8rel p hp8 hp7 (BchiPsi8_relation p hp8 hp7)

-- ============================================================
-- §6. АУДИТ
-- ============================================================

#print axioms Eb8Crt.chi_shift_zero
#print axioms Eb8Crt.chi_shift_mul
#print axioms Eb8Crt.key
#print axioms Eb8Crt.S2int_eq_gamma
#print axioms Eb8Crt.BchiPsi8_relation
#print axioms Eb8Crt.eb8_one_general
#print axioms Eb8Crt.th3_remainder_general

end Eb8Crt
