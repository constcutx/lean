import delta_adv3
import eb8_crt
import berndt_pilot5
import eb10_attack

/-!
# eb10_7m8.lean — EB10-7M8: ветвь 7 mod 8 точки `EB10 1` — CRT-метод EB8

**Дата:** 2026-09-15 (ночь). **Задача:** EB10-7M8 — последняя ветвь точки `EB10 1`
(`δ₀ = γ_{10,1}` = №90): ветви `p ≡ 3 (mod 8)` закрыты в `eb10_attack.lean`
(δ₀ = 0 / h₁); осталась ветвь `p ≡ 7 (mod 8)`, где RHS точки (`eblockB10_rhs_eq`):

    γ_{10,1} = h₁ − h₂/2,      h₂ = h(−5p) = `OctalClose.h2`.

Аффинные суммы (`half_ten_dirichlet` + P1) дают только `δ₀ + 2δ₁ = (3−χ₅)h₁/2` —
**не хватает одного уравнения с h₂**. Этот файл даёт его CRT-методом EB8:

* **(A) mod 10:** `Σ_{i<10p} ψ₁₀(i)χ_p(i)·i = 20p·χ_p(2)·(γ_{10,1} − γ_{10,3})`
  (ψ₁₀ — чётный характер mod 10); мост `B_{χψ₅^{(10)}} = (1−χ₂ψ₅(2))B_{χψ₅} = −2h₂`
  (кирпичи 4/5) даёт на `7 mod 8`: **`γ₁ − γ₃ = −h₂`**;
* **(B) mod 5:** `Σ_{i<5p} χ_{−5p}(i)·i = 10p·(γ_{10,2} − γ_{10,4})`; мост
  `B_{χψ₅} = −h₂` даёт **`2(γ₂ − γ₄) = −h₂`**;

(теорема монстра Σ: 2×(A)+... — далее): из (A),(B) и аффинных сумм
(`W = 2(γ₁+γ₂+γ₃+γ₄)+γ₅ = (10−χ₁₀)h₁`, `S = γ₅ = h₁`, структурное 7-mod-8
`2δ₀+4δ₁ = W−7S`) линейная система даёт **`γ₁ = h₁ − h₂/2`** — точка `EB10 1`
на ветви `7 mod 8` **безусловно**.

Метод — дословный аналог `eb8_crt.lean` (KEY-сдвиг + гашение `BchiSum` весами ψ),
применённый к модулям 10 и 5. 0 sorry / 0 axiom. Численно: `eb10_7m8_check.py`
(338 простых `p ≡ 3 mod 4`, `p < 5000`, все тождества (A),(B),(D) — 0 расхождений).
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace Eb10SevenMod8

open GiriFreq

-- ============================================================
-- §0. ОБЪЕКТЫ: ψ₁₀ (ℤ-функция), T10int (числитель B_{χψ₁₀}), S5int (= S5)
-- ============================================================

/-- ψ₁₀(i) = 0 при `2|i` или `5|i`, иначе `(i/5)` — ℤ-версия лифта ψ₅ на mod 10
(значение `BerndtPilot5.chi5lift10` на касте). -/
def psi10z (i : ℕ) : ℤ := if 2 ∣ i ∨ 5 ∣ i then 0 else GiriFreq.chi 5 i

/-- `T10int p = Σ_{i<10p} ψ₁₀(i)·χ_p(i)·i` — числитель `B_{χψ₅^{(10)}}`
(аналог `Eb8Attack.S2int` для базы 10). -/
def T10int (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ i ∈ Finset.range (10 * p), psi10z i * (GiriFreq.chi p i * (i : ℤ))

/-- `S5int p = Σ_{i<5p} χ_{−5p}(i)·i` — числитель `B_{χψ₅}` (сумма S5 конвейера K5p). -/
def S5int (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ i ∈ Finset.range (5 * p), K5pGround.chi5p p (i : ℤ) * (i : ℤ)

-- ============================================================
-- §1. ОБЩИЕ CRT-ИНСТРУМЕНТЫ (аналог Eb8Crt.key для произвольной базы b)
-- ============================================================

/-- **KEY (общая форма):** при `b·m = k·p + a`

    `Σ_{t<p} χ(bt+a)·(bt+a) = b·χ(b)·(BchiSum p + p·Γ(m))`.

Вывод: `bt+a = b(t+m) − kp`, `χ(bt+a) = χ(b(t+m)) = χ(b)χ(t+m)`; затем
`Eb8Crt.chi_shift_mul` / `Eb8Crt.chi_shift_zero`. -/
lemma key_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b a k m : ℕ)
    (hm : b * m = k * p + a) :
    (∑ t ∈ Finset.range p, GiriFreq.chi p (b * t + a) * ((b * t + a : ℕ) : ℤ))
      = (b : ℤ) * GiriFreq.chi p b * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m) := by
  have hlin : ∀ t, b * (t + m) = k * p + (b * t + a) := by
    intro t
    have h1 : b * (t + m) = b * t + b * m := by ring
    rw [h1, hm]
    ring
  have hmod : ∀ t, GiriFreq.chi p (b * t + a) = GiriFreq.chi p (b * (t + m)) := by
    intro t
    unfold GiriFreq.chi
    rw [legendreSym.mod p ((b * t + a : ℕ) : ℤ), legendreSym.mod p ((b * (t + m) : ℕ) : ℤ)]
    congr 1
    rw [← Int.natCast_emod (b * t + a) p, ← Int.natCast_emod (b * (t + m)) p]
    congr 1
    rw [hlin t, Nat.add_comm (k * p) (b * t + a)]
    exact (Nat.add_mul_mod_self_right (b * t + a) k p).symm
  have hweight : ∀ t, ((b * t + a : ℕ) : ℤ) = ((b * (t + m) : ℕ) : ℤ) - ((k * p : ℕ) : ℤ) := by
    intro t
    have hZ : ((b * (t + m) : ℕ) : ℤ) = ((k * p : ℕ) : ℤ) + ((b * t + a : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← hlin t]
    linarith
  have hmulb : ∀ s : ℕ, GiriFreq.chi p (b * s) = GiriFreq.chi p b * GiriFreq.chi p s := by
    intro s
    unfold GiriFreq.chi
    push_cast
    rw [legendreSym.mul]
  have hterm : ∀ t, GiriFreq.chi p (b * t + a) * ((b * t + a : ℕ) : ℤ)
      = (b : ℤ) * GiriFreq.chi p b * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p b * ((k * p : ℕ) : ℤ) * GiriFreq.chi p (t + m) := by
    intro t
    rw [hmod t, hweight t, hmulb (t + m)]
    push_cast
    ring
  calc (∑ t ∈ Finset.range p, GiriFreq.chi p (b * t + a) * ((b * t + a : ℕ) : ℤ))
      = ∑ t ∈ Finset.range p,
          ((b : ℤ) * GiriFreq.chi p b * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
            - GiriFreq.chi p b * ((k * p : ℕ) : ℤ) * GiriFreq.chi p (t + m)) :=
        Finset.sum_congr rfl (fun t _ => hterm t)
    _ = (b : ℤ) * GiriFreq.chi p b
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p b * ((k * p : ℕ) : ℤ)
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = (b : ℤ) * GiriFreq.chi p b * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m)
        - GiriFreq.chi p b * ((k * p : ℕ) : ℤ) * 0 := by
        rw [Eb8Crt.chi_shift_mul p hp2 m, Eb8Crt.chi_shift_zero p hp2 m]
    _ = (b : ℤ) * GiriFreq.chi p b * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m) := by
        ring

/-- **Γ vs γ (общая форма):** при `b·m = k·p + a`, `0 < a ≤ b` префиксная сумма
`Γ(m) = Σ_{r<m}χ(r)` равна `γ_{b,k}` (m попадает в «щель» `(kp/b, kp/b + 1]`). -/
lemma Gamma_eq_gamma_gen (p : ℕ) [Fact p.Prime] (b k a m : ℕ) (hb : 0 < b)
    (hm : b * m = k * p + a) (ha1 : 1 ≤ a) (hab : a ≤ b) :
    Eb8Crt.Gamma p m = GiriFreq.gamma p b k := by
  have hlt : k * p / b < m := by
    rw [Nat.div_lt_iff_lt_mul hb]
    have h : k * p < b * m := by omega
    simpa [mul_comm] using h
  have hle : m ≤ k * p / b + 1 := by
    have h2 : m * b ≤ k * p + b := by
      rw [mul_comm m b, hm]
      omega
    have h3 : m ≤ (k * p + b) / b := (Nat.le_div_iff_mul_le hb).mpr h2
    have h4 : (k * p + b) / b = k * p / b + 1 := by
      have hd := Nat.add_mul_div_left (k * p) 1 hb
      simpa using hd
    omega
  have hm1 : m = k * p / b + 1 := by omega
  unfold Eb8Crt.Gamma GiriFreq.gamma
  rw [hm1, Eb8Crt.range_eq_insert_Icc (k * p / b + 1) (Nat.le_add_left 1 (k * p / b))]
  rw [Finset.sum_insert (by simp)]
  rw [Eb8Crt.chi_zero p, zero_add]
  simp only [Nat.add_sub_cancel]

-- ============================================================
-- §2. МОДУЛЬ 10: T10int-РАЗЛОЖЕНИЕ, БЛОКИ, (A)
-- ============================================================

/-- Периодичность ψ₁₀ по mod 10 (аргумент `< 10`). -/
lemma psi10z_period (t a : ℕ) (ha : a < 10) : psi10z (10 * t + a) = psi10z a := by
  unfold psi10z
  have h2 : (2 ∣ 10 * t + a) ↔ 2 ∣ a := by omega
  have h5 : (5 ∣ 10 * t + a) ↔ 5 ∣ a := by omega
  by_cases hc : 2 ∣ 10 * t + a ∨ 5 ∣ 10 * t + a
  · have hca : 2 ∣ a ∨ 5 ∣ a := by omega
    rw [if_pos hc, if_pos hca]
  · have hca : ¬ (2 ∣ a ∨ 5 ∣ a) := by omega
    rw [if_neg hc, if_neg hca]
    have h := Eb8Attack.chi_add_mul_p 5 a (2 * t)
    rw [show 10 * t + a = a + 5 * (2 * t) by ring]
    exact h

/-- Блок класса a (mod 10): `Σ_{t<p} χ(10t+a)·(10t+a)`. -/
def Block10 (p : ℕ) [Fact p.Prime] (a : ℕ) : ℤ :=
  ∑ t ∈ Finset.range p, GiriFreq.chi p (10 * t + a) * ((10 * t + a : ℕ) : ℤ)

/-- **Разложение T10int по классам mod 10:** `T10int = Σ_{a<10} ψ₁₀(a)·Block10(a)`. -/
theorem T10int_eq_blocks (p : ℕ) [Fact p.Prime] :
    T10int p = ∑ a ∈ Finset.range 10, psi10z a * Block10 p a := by
  unfold T10int Block10
  rw [Nat.mul_comm 10 p,
    Eb8Crt.sum_range_mul_nat (fun i => psi10z i * (GiriFreq.chi p i * (i : ℤ))) p 10]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.mul_comm t 10]
  rw [psi10z_period t a (Finset.mem_range.mp ha)]

/-- Веса классов mod 10: остаются `a = 1,3,7,9` со знаками `+ − − +`. -/
lemma sum10_blocks_eq (p : ℕ) [Fact p.Prime] :
    (∑ a ∈ Finset.range 10, psi10z a * Block10 p a)
      = Block10 p 1 - Block10 p 3 - Block10 p 7 + Block10 p 9 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : psi10z 0 = 0 := by decide
  have h1 : psi10z 1 = 1 := by decide
  have h2 : psi10z 2 = 0 := by decide
  have h3 : psi10z 3 = -1 := by decide
  have h4 : psi10z 4 = 0 := by decide
  have h5 : psi10z 5 = 0 := by decide
  have h6 : psi10z 6 = 0 := by decide
  have h7 : psi10z 7 = -1 := by decide
  have h8 : psi10z 8 = 0 := by decide
  have h9 : psi10z 9 = 1 := by decide
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-- **Оценка блока (KEY):** при `10 ∣ k·p + a`

    `Block10(a) = 10·χ_p(10)·(BchiSum p + p·γ_{10,k})`. -/
lemma block10_eval (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {a k : ℕ}
    (hk : 10 ∣ k * p + a) (ha1 : 1 ≤ a) (ha10 : a ≤ 10) :
    Block10 p a = 10 * GiriFreq.chi p 10
      * (GiriFreq.BchiSum p + (p : ℤ) * GiriFreq.gamma p 10 k) := by
  have hm : 10 * ((k * p + a) / 10) = k * p + a := Nat.mul_div_cancel' hk
  have hkey := key_gen p hp2 10 a k ((k * p + a) / 10) hm
  have hG := Gamma_eq_gamma_gen p 10 k a ((k * p + a) / 10) (by norm_num) hm ha1 ha10
  unfold Block10
  rw [hkey, hG]
  norm_num

/-- `(5/p) = (p/5)` и периодичность: значение χ_p(5) по `p mod 5`. -/
lemma chi_five_of_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) (hr : p % 5 = r) :
    GiriFreq.chi p 5 = GiriFreq.chi 5 r := by
  have h1 : GiriFreq.chi p 5 = GiriFreq.chi 5 p :=
    (OctalSpike.legendreSym_five_swap (p := p) hp2).symm
  rw [h1, show p = p % 5 + 5 * (p / 5) by omega,
    Eb8Attack.chi_add_mul_p 5 (p % 5) (p / 5), hr]

/-- `p % 5` через `p % 10` (5 ∣ 10). -/
lemma mod5_of_mod10 (p r : ℕ) (h : p % 10 = r) : p % 5 = r % 5 := by
  have h1 : p % 5 = (p % 10) % 5 := by
    conv_lhs => rw [← Nat.mod_add_div p 10]
    rw [show 10 * (p / 10) = 5 * (2 * (p / 10)) by ring]
    exact Nat.add_mul_mod_self_left (p % 10) 5 (2 * (p / 10))
  rw [h1, h]

/-- `p % 2` через `p % 10` (2 ∣ 10). -/
lemma mod2_of_mod10 (p r : ℕ) (h : p % 10 = r) : p % 2 = r % 2 := by
  conv_lhs => rw [← Nat.mod_add_div p 10]
  rw [h, show 10 * (p / 10) = 2 * (5 * (p / 10)) by ring]
  exact Nat.add_mul_mod_self_left r 2 (5 * (p / 10))

/-- `5 ∤ p` при `p ≡ 3 (mod 4)`, `p` простом. -/
lemma five_not_dvd_of_mod_four_three (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ¬ 5 ∣ p := by
  intro hd
  have h5p : p = 5 :=
    (Nat.Prime.dvd_iff_eq (p := p) (a := 5) (Fact.out : p.Prime)
      (by norm_num : (5 : ℕ) ≠ 1)).mp hd
  rw [h5p] at hp4
  norm_num at hp4

/-- Классы `p mod 10` при `p ≡ 3 (mod 4)`, `p` простом: `{1,3,7,9}`. -/
lemma ten_mem_of_mod_four_three (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have hodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three hp4
  have hd5 := five_not_dvd_of_mod_four_three p hp4
  have hlt : p % 10 < 10 := Nat.mod_lt p (by norm_num)
  have hmod2 : (p % 10) % 2 = 1 := by
    have h := mod2_of_mod10 p (p % 10) rfl
    rw [hodd] at h
    exact h.symm
  have hne5 : p % 10 ≠ 5 := by
    intro h
    apply hd5
    refine ⟨2 * (p / 10) + 1, ?_⟩
    have hh : 5 + 10 * (p / 10) = p := by
      have := Nat.mod_add_div p 10
      rw [h] at this
      exact this
    omega
  omega

/-- `γ_{10,9} = γ_{10,1}` (отражение, `p ≡ 3 mod 4`). -/
lemma gamma10_compl_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    GiriFreq.gamma p 10 9 = GiriFreq.gamma p 10 1 :=
  BerndtPilot.gamma_compl_eq p 10 1 hp2 (by norm_num)
    (GiriOctal.prime_not_dvd_ten p hp2 hp4) hp4 (by norm_num)

/-- `γ_{10,7} = γ_{10,3}`. -/
lemma gamma10_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    GiriFreq.gamma p 10 7 = GiriFreq.gamma p 10 3 :=
  BerndtPilot.gamma_compl_eq p 10 3 hp2 (by norm_num)
    (GiriOctal.prime_not_dvd_ten p hp2 hp4) hp4 (by norm_num)

/-- **(A) CRT mod 10 (безусловно, `p ≡ 3 mod 4`):**

    `Σ_{i<10p} ψ₁₀(i)χ_p(i)·i = 20p·χ_p(2)·(γ_{10,1} − γ_{10,3})`.

Четыре случая `p mod 10 ∈ {1,3,7,9}`; гашение `BchiSum` весами (1,−1,−1,1);
κ(a) = −a·p⁻¹ mod 10 даёт пары (γ₉,γ₇) = (γ₁,γ₃), и χ_p(10) vs χ_p(2)
переключается взаимностью (5/p) = (p/5). -/
theorem T10int_crt (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    T10int p = 20 * (p : ℤ) * GiriFreq.chi p 2
      * ((GiriFreq.gamma p 10 1 : ℤ) - GiriFreq.gamma p 10 3) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have hmem := ten_mem_of_mod_four_three p hp4
  rw [T10int_eq_blocks, sum10_blocks_eq]
  rcases hmem with h10 | h10 | h10 | h10
  · -- p ≡ 1 (mod 10)
    have hb1 := block10_eval (p := p) hp2 (a := 1) (k := 9) (by omega) le_rfl (by norm_num)
    have hb3 := block10_eval (p := p) hp2 (a := 3) (k := 7) (by omega)
      (by norm_num) (by norm_num)
    have hb7 := block10_eval (p := p) hp2 (a := 7) (k := 3) (by omega)
      (by norm_num) (by norm_num)
    have hb9 := block10_eval (p := p) hp2 (a := 9) (k := 1) (by omega)
      (by norm_num) (by norm_num)
    have h9 := gamma10_compl_one p hp2 hp4
    have h7 := gamma10_compl_three p hp2 hp4
    have hchi : GiriFreq.chi p 10 = GiriFreq.chi p 2 := by
      have h5m : p % 5 = 1 := by
        have h := mod5_of_mod10 p 1 h10
        norm_num at h
        exact h
      rw [BerndtPilot3.chi_ten_eq_mul p, chi_five_of_mod p hp2 1 h5m,
        show GiriFreq.chi 5 1 = (1 : ℤ) by decide]
      ring
    rw [hb1, hb3, hb7, hb9, h9, h7, hchi]
    ring
  · -- p ≡ 3 (mod 10)
    have hb1 := block10_eval (p := p) hp2 (a := 1) (k := 3) (by omega) le_rfl (by norm_num)
    have hb3 := block10_eval (p := p) hp2 (a := 3) (k := 9) (by omega)
      (by norm_num) (by norm_num)
    have hb7 := block10_eval (p := p) hp2 (a := 7) (k := 1) (by omega)
      (by norm_num) (by norm_num)
    have hb9 := block10_eval (p := p) hp2 (a := 9) (k := 7) (by omega)
      (by norm_num) (by norm_num)
    have h9 := gamma10_compl_one p hp2 hp4
    have h7 := gamma10_compl_three p hp2 hp4
    have hchi : GiriFreq.chi p 10 = -GiriFreq.chi p 2 := by
      have h5m : p % 5 = 3 := by
        have h := mod5_of_mod10 p 3 h10
        norm_num at h
        exact h
      rw [BerndtPilot3.chi_ten_eq_mul p, chi_five_of_mod p hp2 3 h5m,
        show GiriFreq.chi 5 3 = (-1 : ℤ) by decide]
      ring
    rw [hb1, hb3, hb7, hb9, h9, h7, hchi]
    ring
  · -- p ≡ 7 (mod 10)
    have hb1 := block10_eval (p := p) hp2 (a := 1) (k := 7) (by omega) le_rfl (by norm_num)
    have hb3 := block10_eval (p := p) hp2 (a := 3) (k := 1) (by omega)
      (by norm_num) (by norm_num)
    have hb7 := block10_eval (p := p) hp2 (a := 7) (k := 9) (by omega)
      (by norm_num) (by norm_num)
    have hb9 := block10_eval (p := p) hp2 (a := 9) (k := 3) (by omega)
      (by norm_num) (by norm_num)
    have h9 := gamma10_compl_one p hp2 hp4
    have h7 := gamma10_compl_three p hp2 hp4
    have hchi : GiriFreq.chi p 10 = -GiriFreq.chi p 2 := by
      have h5m : p % 5 = 2 := by
        have h := mod5_of_mod10 p 7 h10
        norm_num at h
        exact h
      rw [BerndtPilot3.chi_ten_eq_mul p, chi_five_of_mod p hp2 2 h5m,
        show GiriFreq.chi 5 2 = (-1 : ℤ) by decide]
      ring
    rw [hb1, hb3, hb7, hb9, h9, h7, hchi]
    ring
  · -- p ≡ 9 (mod 10)
    have hb1 := block10_eval (p := p) hp2 (a := 1) (k := 1) (by omega) le_rfl (by norm_num)
    have hb3 := block10_eval (p := p) hp2 (a := 3) (k := 3) (by omega)
      (by norm_num) (by norm_num)
    have hb7 := block10_eval (p := p) hp2 (a := 7) (k := 7) (by omega)
      (by norm_num) (by norm_num)
    have hb9 := block10_eval (p := p) hp2 (a := 9) (k := 9) (by omega)
      (by norm_num) (by norm_num)
    have h9 := gamma10_compl_one p hp2 hp4
    have h7 := gamma10_compl_three p hp2 hp4
    have hchi : GiriFreq.chi p 10 = GiriFreq.chi p 2 := by
      have h5m : p % 5 = 4 := by
        have h := mod5_of_mod10 p 9 h10
        norm_num at h
        exact h
      rw [BerndtPilot3.chi_ten_eq_mul p, chi_five_of_mod p hp2 4 h5m,
        show GiriFreq.chi 5 4 = (1 : ℤ) by decide]
      ring
    rw [hb1, hb3, hb7, hb9, h9, h7, hchi]
    ring

-- ============================================================
-- §3. МОДУЛЬ 5: S5int-РАЗЛОЖЕНИЕ, БЛОКИ, (B)
-- ============================================================

/-- Блок класса a (mod 5): `Σ_{t<p} χ(5t+a)·(5t+a)`. -/
def Block5 (p : ℕ) [Fact p.Prime] (a : ℕ) : ℤ :=
  ∑ t ∈ Finset.range p, GiriFreq.chi p (5 * t + a) * ((5 * t + a : ℕ) : ℤ)

/-- **Разложение S5int по классам mod 5:**
`S5int = Σ_{a<5} χ_5(a)·Block5(a)` (χ_{−5p}(5t+a) = (a/5)·χ_p(5t+a)). -/
theorem S5int_eq_blocks (p : ℕ) [Fact p.Prime] :
    S5int p = ∑ a ∈ Finset.range 5, GiriFreq.chi 5 a * Block5 p a := by
  unfold S5int Block5
  rw [Nat.mul_comm 5 p,
    Eb8Crt.sum_range_mul_nat
      (fun i => K5pGround.chi5p p (i : ℤ) * (i : ℤ)) p 5]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.mul_comm t 5]
  have hper : GiriFreq.chi 5 (5 * t + a) = GiriFreq.chi 5 a := by
    have h := Eb8Attack.chi_add_mul_p 5 a t
    rw [show a + 5 * t = 5 * t + a by ring] at h
    exact h
  show GiriFreq.chi 5 (5 * t + a) * GiriFreq.chi p (5 * t + a) * (((5 * t + a : ℕ)) : ℤ)
      = GiriFreq.chi 5 a * (GiriFreq.chi p (5 * t + a) * (((5 * t + a : ℕ)) : ℤ))
  rw [hper]
  ring

/-- Веса классов mod 5: `B1 − B2 − B3 + B4`. -/
lemma sum5_blocks_eq (p : ℕ) [Fact p.Prime] :
    (∑ a ∈ Finset.range 5, GiriFreq.chi 5 a * Block5 p a)
      = Block5 p 1 - Block5 p 2 - Block5 p 3 + Block5 p 4 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : GiriFreq.chi 5 0 = 0 := by decide
  have h1 : GiriFreq.chi 5 1 = 1 := by decide
  have h2 : GiriFreq.chi 5 2 = -1 := by decide
  have h3 : GiriFreq.chi 5 3 = -1 := by decide
  have h4 : GiriFreq.chi 5 4 = 1 := by decide
  rw [h0, h1, h2, h3, h4]
  ring

/-- **Оценка блока (KEY, b = 5):** при `5 ∣ k·p + a`

    `Block5(a) = 5·χ_p(5)·(BchiSum p + p·γ_{5,k})`. -/
lemma block5_eval (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {a k : ℕ}
    (hk : 5 ∣ k * p + a) (ha1 : 1 ≤ a) (ha5 : a ≤ 5) :
    Block5 p a = 5 * GiriFreq.chi p 5
      * (GiriFreq.BchiSum p + (p : ℤ) * GiriFreq.gamma p 5 k) := by
  have hm : 5 * ((k * p + a) / 5) = k * p + a := Nat.mul_div_cancel' hk
  have hkey := key_gen p hp2 5 a k ((k * p + a) / 5) hm
  have hG := Gamma_eq_gamma_gen p 5 k a ((k * p + a) / 5) (by norm_num) hm ha1 ha5
  unfold Block5
  rw [hkey, hG]
  norm_num

/-- `γ_{5,4} = γ_{5,1}` (через симметрию базы 10). -/
lemma gamma5_compl_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    GiriFreq.gamma p 5 4 = GiriFreq.gamma p 5 1 := by
  have h1 : GiriFreq.gamma p 10 8 = GiriFreq.gamma p 5 4 :=
    GiriFreq.gamma_dvd p 10 8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : GiriFreq.gamma p 10 8 = GiriFreq.gamma p 10 2 :=
    BerndtPilot.gamma_compl_eq p 10 2 hp2 (by norm_num)
      (GiriOctal.prime_not_dvd_ten p hp2 hp4) hp4 (by norm_num)
  have h3 : GiriFreq.gamma p 10 2 = GiriFreq.gamma p 5 1 :=
    BerndtPilot3.gamma_ten_two_reduce p
  rw [← h1, h2, h3]

/-- `γ_{5,3} = γ_{5,2}`. -/
lemma gamma5_compl_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    GiriFreq.gamma p 5 3 = GiriFreq.gamma p 5 2 := by
  have h1 : GiriFreq.gamma p 10 6 = GiriFreq.gamma p 5 3 :=
    GiriFreq.gamma_dvd p 10 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : GiriFreq.gamma p 10 6 = GiriFreq.gamma p 10 4 :=
    BerndtPilot.gamma_compl_eq p 10 4 hp2 (by norm_num)
      (GiriOctal.prime_not_dvd_ten p hp2 hp4) hp4 (by norm_num)
  have h3 : GiriFreq.gamma p 10 4 = GiriFreq.gamma p 5 2 :=
    BerndtPilot3.gamma_ten_four_reduce p
  rw [← h1, h2, h3]

/-- **(B) CRT mod 5 (безусловно, `p ≡ 3 mod 4`):**

    `Σ_{i<5p} χ_{−5p}(i)·i = 10p·(γ_{5,1} − γ_{5,2})`.

Четыре случая `p mod 5 ∈ {1,2,3,4}`; гашение `BchiSum`; κ(a) = −a·p⁻¹ mod 5;
знак (5/p) = (p/5) переключается согласованно с парой (γ₄,γ₃) = (γ₁,γ₂). -/
theorem S5int_crt (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    S5int p = 10 * (p : ℤ) * ((GiriFreq.gamma p 5 1 : ℤ) - GiriFreq.gamma p 5 2) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have hd5 := five_not_dvd_of_mod_four_three p hp4
  have hmem : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have h0 : p % 5 ≠ 0 := by
      intro h
      apply hd5
      refine ⟨p / 5, ?_⟩
      have hh := Nat.mod_add_div p 5
      rw [h, zero_add] at hh
      exact hh.symm
    have hlt : p % 5 < 5 := Nat.mod_lt p (by norm_num)
    omega
  rw [S5int_eq_blocks, sum5_blocks_eq]
  rcases hmem with h5 | h5 | h5 | h5
  · -- p ≡ 1 (mod 5)
    have hb1 := block5_eval (p := p) hp2 (a := 1) (k := 4) (by omega) le_rfl (by norm_num)
    have hb2 := block5_eval (p := p) hp2 (a := 2) (k := 3) (by omega) (by norm_num) (by norm_num)
    have hb3 := block5_eval (p := p) hp2 (a := 3) (k := 2) (by omega) (by norm_num) (by norm_num)
    have hb4 := block5_eval (p := p) hp2 (a := 4) (k := 1) (by omega) (by norm_num) (by norm_num)
    have h4' := gamma5_compl_one p hp2 hp4
    have h3' := gamma5_compl_two p hp2 hp4
    have hchi : GiriFreq.chi p 5 = 1 := by
      rw [chi_five_of_mod p hp2 1 h5, show GiriFreq.chi 5 1 = (1 : ℤ) by decide]
    rw [hb1, hb2, hb3, hb4, h4', h3', hchi]
    ring
  · -- p ≡ 2 (mod 5)
    have hb1 := block5_eval (p := p) hp2 (a := 1) (k := 2) (by omega) le_rfl (by norm_num)
    have hb2 := block5_eval (p := p) hp2 (a := 2) (k := 4) (by omega) (by norm_num) (by norm_num)
    have hb3 := block5_eval (p := p) hp2 (a := 3) (k := 1) (by omega) (by norm_num) (by norm_num)
    have hb4 := block5_eval (p := p) hp2 (a := 4) (k := 3) (by omega) (by norm_num) (by norm_num)
    have h4' := gamma5_compl_one p hp2 hp4
    have h3' := gamma5_compl_two p hp2 hp4
    have hchi : GiriFreq.chi p 5 = -1 := by
      rw [chi_five_of_mod p hp2 2 h5, show GiriFreq.chi 5 2 = (-1 : ℤ) by decide]
    rw [hb1, hb2, hb3, hb4, h4', h3', hchi]
    ring
  · -- p ≡ 3 (mod 5)
    have hb1 := block5_eval (p := p) hp2 (a := 1) (k := 3) (by omega) le_rfl (by norm_num)
    have hb2 := block5_eval (p := p) hp2 (a := 2) (k := 1) (by omega) (by norm_num) (by norm_num)
    have hb3 := block5_eval (p := p) hp2 (a := 3) (k := 4) (by omega) (by norm_num) (by norm_num)
    have hb4 := block5_eval (p := p) hp2 (a := 4) (k := 2) (by omega) (by norm_num) (by norm_num)
    have h4' := gamma5_compl_one p hp2 hp4
    have h3' := gamma5_compl_two p hp2 hp4
    have hchi : GiriFreq.chi p 5 = -1 := by
      rw [chi_five_of_mod p hp2 3 h5, show GiriFreq.chi 5 3 = (-1 : ℤ) by decide]
    rw [hb1, hb2, hb3, hb4, h4', h3', hchi]
    ring
  · -- p ≡ 4 (mod 5)
    have hb1 := block5_eval (p := p) hp2 (a := 1) (k := 1) (by omega) le_rfl (by norm_num)
    have hb2 := block5_eval (p := p) hp2 (a := 2) (k := 2) (by omega) (by norm_num) (by norm_num)
    have hb3 := block5_eval (p := p) hp2 (a := 3) (k := 3) (by omega) (by norm_num) (by norm_num)
    have hb4 := block5_eval (p := p) hp2 (a := 4) (k := 4) (by omega) (by norm_num) (by norm_num)
    have h4' := gamma5_compl_one p hp2 hp4
    have h3' := gamma5_compl_two p hp2 hp4
    have hchi : GiriFreq.chi p 5 = 1 := by
      rw [chi_five_of_mod p hp2 4 h5, show GiriFreq.chi 5 4 = (1 : ℤ) by decide]
    rw [hb1, hb2, hb3, hb4, h4', h3', hchi]
    ring

-- ============================================================
-- §4. МОСТЫ К B-ЧИСЛАМ (чиcлители ↔ определения кирпичей 4/5)
-- ============================================================

/-- Значение лифта ψ₁₀ на касте: `chi5lift10 ↑k = ↑(ψ₁₀(k))`. -/
lemma chi5lift10_natCast_eq (k : ℕ) :
    BerndtPilot5.chi5lift10 ((k : ℕ) : ZMod 10) = ((psi10z k : ℤ) : ℂ) := by
  by_cases hun : IsUnit ((k : ℕ) : ZMod 10)
  · rw [BerndtPilot5.chi5lift10_apply hun, OctalSpike.chiP_natCast_eq_legendreSym]
    have hk : ¬ (2 ∣ k ∨ 5 ∣ k) := by
      have := (BerndtPilot5.isUnit_zmod_ten_iff k).mp hun
      omega
    unfold psi10z
    rw [if_neg hk]
    simp only [GiriFreq.chi]
  · rw [BerndtPilot5.chi5lift10_apply_not hun]
    have hk : 2 ∣ k ∨ 5 ∣ k := by
      by_contra hc
      push_neg at hc
      exact hun ((BerndtPilot5.isUnit_zmod_ten_iff k).mpr hc)
    unfold psi10z
    rw [if_pos hk]
    norm_num

/-- **Суммовой мост (b = 10):** `Σ_{k∈Icc 1 (10p−1)} k·χψ₁₀ = T10int p` (ℂ). -/
theorem sum_chi10_eq_T10 (p : ℕ) [Fact p.Prime] :
    (∑ k ∈ (Finset.Icc 1 (10 * p - 1) : Finset ℕ),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p)
          * BerndtPilot5.chi5lift10 (k : ZMod 10)))
      = ((T10int p : ℤ) : ℂ) := by
  have h10p : 1 ≤ 10 * p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hcast : ((T10int p : ℤ) : ℂ)
      = ∑ i ∈ Finset.range (10 * p),
          ((psi10z i * (GiriFreq.chi p i * (i : ℤ)) : ℤ) : ℂ) := by
    unfold T10int
    push_cast
    rfl
  rw [hcast, Eb8Crt.range_eq_insert_Icc (10 * p) h10p, Finset.sum_insert (by simp)]
  rw [show (((psi10z 0 * (GiriFreq.chi p 0 * ((0 : ℕ) : ℤ)) : ℤ)) : ℂ) = 0 by
    simp [psi10z]]
  rw [zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [OctalSpike.chiP_natCast_eq_legendreSym p k, chi5lift10_natCast_eq k]
  push_cast
  simp only [GiriFreq.chi]
  ring

/-- **Мост T10 ↔ B-число:** `B_{χψ₅^{(10)}} = T10int/(10p)` (композиция определения
`BchiPsi` и `sum_chi10_eq_T10`). -/
theorem BchiPsi10_five_eq_T10 (p : ℕ) [Fact p.Prime] :
    BerndtPilot5.BchiPsi10_five p = ((T10int p : ℤ) : ℂ) / ((10 * p : ℕ) : ℂ) := by
  unfold BerndtPilot5.BchiPsi10_five VarianceTh2.BchiPsi
  rw [Nat.mul_comm p 10, sum_chi10_eq_T10 p, div_eq_mul_inv]
  ring

/-- **Мост S5int ↔ B-число:** `B_{χψ₅} = S5int/(5p)`. -/
theorem BchiPsi5_eq_S5int (p : ℕ) [Fact p.Prime] :
    BerndtPilot4.BchiPsi5 p = ((S5int p : ℤ) : ℂ) / ((5 * p : ℕ) : ℂ) := by
  unfold BerndtPilot4.BchiPsi5 VarianceTh2.BchiPsi S5int
  rw [Nat.mul_comm p 5, BerndtPilot4.sum_chi5_eq_zsum p, div_eq_mul_inv]
  ring

-- ============================================================
-- §5. ДВА НОВЫХ БЕЗУСЛОВНЫХ СООТНОШЕНИЯ С h(−5p) НА 7 mod 8
-- ============================================================

/-- **(A) `γ_{10,1} − γ_{10,3} = −h(−5p)`** на `p ≡ 7 (mod 8)` — из CRT mod 10
(`T10int_crt`) и лифта `B_{χψ₅^{(10)}} = 2·B_{χψ₅} = −2h(−5p)`. -/
theorem gamma_ten_one_sub_three_of_mod8_seven (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 10 1 : ℚ) - (GiriFreq.gamma p 10 3 : ℚ) = -OctalClose.h2 p := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hT := T10int_crt p (Fact.out : p % 4 = 3)
  have hchi2 : ((GiriFreq.chi p 2 : ℤ) : ℂ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hc2 : OctalSpike.chiP p ((2 : ℕ) : ZMod p) = 1 := by
    rw [BerndtPilot7.chiP_eq_chi_cast p 2, hchi2]
  have hfac : (1 - OctalSpike.chiP p ((2 : ℕ) : ZMod p)
      * OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5)) = 2 := by
    rw [hc2, BerndtPilot5.chiP_five_two]
    norm_num
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h10p : (((10 * p : ℕ)) : ℂ) ≠ 0 := by
    push_cast
    exact mul_ne_zero (by norm_num) hp0
  have hbr : ((T10int p : ℤ) : ℂ) = -(20 * (p : ℂ) * ((OctalClose.h2 p : ℚ) : ℂ)) := by
    have h1 := BchiPsi10_five_eq_T10 p
    have h2 := BerndtPilot5.BchiPsi10_five_eq p (Fact.out : p % 4 = 3)
    have h3 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
    have hmain : ((T10int p : ℤ) : ℂ)
        = (((10 * p : ℕ)) : ℂ) * BerndtPilot5.BchiPsi10_five p := by
      rw [h1]
      exact (mul_div_cancel₀ _ h10p).symm
    have hchain : BerndtPilot5.BchiPsi10_five p = -2 * ((OctalClose.h2 p : ℚ) : ℂ) := by
      rw [h2, hfac, h3]
      ring
    rw [hmain, hchain]
    push_cast
    ring
  have hA1 : ((T10int p : ℤ) : ℂ)
      = 20 * (p : ℂ)
        * (((GiriFreq.gamma p 10 1 : ℚ) : ℂ) - ((GiriFreq.gamma p 10 3 : ℚ) : ℂ)) := by
    rw [hT]
    push_cast
    rw [hchi2]
    ring
  have h20 : (20 * (p : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hgoal : 20 * (p : ℂ)
        * (((GiriFreq.gamma p 10 1 : ℚ) : ℂ) - ((GiriFreq.gamma p 10 3 : ℚ) : ℂ))
      = 20 * (p : ℂ) * (-((OctalClose.h2 p : ℚ) : ℂ)) := by
    rw [← hA1, hbr]
    ring_nf
  have hfin := mul_left_cancel₀ h20 hgoal
  exact_mod_cast hfin

/-- **(B) `2(γ_{10,2} − γ_{10,4}) = −h(−5p)`** — из CRT mod 5 (`S5int_crt`) и моста
`B_{χψ₅} = −h(−5p)`; безусловно для всех `p ≡ 3 (mod 4)`. -/
theorem two_gamma_ten_two_sub_four (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    2 * ((GiriFreq.gamma p 10 2 : ℚ) - (GiriFreq.gamma p 10 4 : ℚ)) = -OctalClose.h2 p := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp7
  have hS := S5int_crt p (Fact.out : p % 4 = 3)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h5p : (((5 * p : ℕ)) : ℂ) ≠ 0 := by
    push_cast
    exact mul_ne_zero (by norm_num) hp0
  have hbr : ((S5int p : ℤ) : ℂ) = -(((5 * p : ℕ)) : ℂ) * ((OctalClose.h2 p : ℚ) : ℂ) := by
    have h1 := BchiPsi5_eq_S5int p
    have h3 := BerndtPilot4.BchiPsi_five_eq_neg_h2 p
    have hmain : ((S5int p : ℤ) : ℂ)
        = (((5 * p : ℕ)) : ℂ) * BerndtPilot4.BchiPsi5 p := by
      rw [h1]
      exact (mul_div_cancel₀ _ h5p).symm
    rw [hmain, h3]
    ring
  have hA1 : ((S5int p : ℤ) : ℂ)
      = 10 * (p : ℂ)
        * (((GiriFreq.gamma p 5 1 : ℚ) : ℂ) - ((GiriFreq.gamma p 5 2 : ℚ) : ℂ)) := by
    rw [hS]
    push_cast
    ring
  have h10 : (10 * (p : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hgoal : 10 * (p : ℂ)
        * (((GiriFreq.gamma p 5 1 : ℚ) : ℂ) - ((GiriFreq.gamma p 5 2 : ℚ) : ℂ))
      = 10 * (p : ℂ) * (-((OctalClose.h2 p : ℚ) : ℂ) / 2) := by
    rw [← hA1, hbr]
    push_cast
    ring_nf
  have hfin := mul_left_cancel₀ h10 hgoal
  have hq : (GiriFreq.gamma p 5 1 : ℚ) - (GiriFreq.gamma p 5 2 : ℚ)
      = -OctalClose.h2 p / 2 := by
    exact_mod_cast hfin
  have hred2 : (GiriFreq.gamma p 5 1 : ℚ) = (GiriFreq.gamma p 10 2 : ℚ) := by
    have h := BerndtPilot3.gamma_ten_two_reduce p
    exact_mod_cast h.symm
  have hred4 : (GiriFreq.gamma p 5 2 : ℚ) = (GiriFreq.gamma p 10 4 : ℚ) := by
    have h := BerndtPilot3.gamma_ten_four_reduce p
    exact_mod_cast h.symm
  rw [← hred2, ← hred4]
  linarith

-- ============================================================
-- §6. ЗАМЫКАНИЕ: γ_{10,1} = h₁ − h₂/2 (7 mod 8) И ТОЧКА EB10 1
-- ============================================================

/-- Телескоп W: `Σ_{k<5}(9−2k)δ_k = 2(γ₁+γ₂+γ₃+γ₄) + γ₅`. -/
lemma W_telescope (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (GiriFreq.delta p 10 k : ℚ))
      = 2 * ((GiriFreq.gamma p 10 1 : ℚ) + (GiriFreq.gamma p 10 2 : ℚ)
          + (GiriFreq.gamma p 10 3 : ℚ) + (GiriFreq.gamma p 10 4 : ℚ))
        + (GiriFreq.gamma p 10 5 : ℚ) := by
  have hpb : ¬ p ∣ 10 := GiriOctal.prime_not_dvd_ten p hp2 (Fact.out : p % 4 = 3)
  have hd : ∀ k : ℕ, k + 1 ≤ 10 → (GiriFreq.delta p 10 k : ℚ)
      = (GiriFreq.gamma p 10 (k + 1) : ℚ) - (GiriFreq.gamma p 10 k : ℚ) := by
    intro k hk
    exact_mod_cast (GiriFreq.delta_eq_gamma_diff p 10 k (by norm_num) hpb hk)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num),
    hd 3 (by norm_num), hd 4 (by norm_num)]
  rw [GiriFreq.gamma_zero]
  ring

/-- Телескоп S: `Σ_{k<5}δ_k = γ₅`. -/
lemma S_telescope (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range 5, (GiriFreq.delta p 10 k : ℚ)) = (GiriFreq.gamma p 10 5 : ℚ) := by
  have hpb : ¬ p ∣ 10 := GiriOctal.prime_not_dvd_ten p hp2 (Fact.out : p % 4 = 3)
  have hd : ∀ k : ℕ, k + 1 ≤ 10 → (GiriFreq.delta p 10 k : ℚ)
      = (GiriFreq.gamma p 10 (k + 1) : ℚ) - (GiriFreq.gamma p 10 k : ℚ) := by
    intro k hk
    exact_mod_cast (GiriFreq.delta_eq_gamma_diff p 10 k (by norm_num) hpb hk)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hd 0 (by norm_num), hd 1 (by norm_num), hd 2 (by norm_num),
    hd 3 (by norm_num), hd 4 (by norm_num), GiriFreq.gamma_zero]
  ring

/-- **Структурное 7-mod-8:** `2δ₀ + 4δ₁ = W − 7S` (из `δ₁+δ₄=0`, `δ₁−δ₂=2δ₃`). -/
lemma struct_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp8 : p % 8 = 7) :
    2 * (GiriFreq.delta p 10 0 : ℚ) + 4 * (GiriFreq.delta p 10 1 : ℚ)
      = (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (GiriFreq.delta p 10 k : ℚ))
        - 7 * (∑ k ∈ Finset.range 5, (GiriFreq.delta p 10 k : ℚ)) := by
  have h4 := OctalAdv2.delta10_one_add_four p hp8
  have h12 := OctalAdv2.delta10_one_sub_two p hp8
  have h4q : (GiriFreq.delta p 10 1 : ℚ) + (GiriFreq.delta p 10 4 : ℚ) = 0 := by
    exact_mod_cast h4
  have h12q : (GiriFreq.delta p 10 1 : ℚ) - (GiriFreq.delta p 10 2 : ℚ)
      = 2 * (GiriFreq.delta p 10 3 : ℚ) := by
    exact_mod_cast h12
  have eq4 : (GiriFreq.delta p 10 4 : ℚ) = -(GiriFreq.delta p 10 1 : ℚ) := by linarith
  have eq2 : (GiriFreq.delta p 10 2 : ℚ)
      = (GiriFreq.delta p 10 1 : ℚ) - 2 * (GiriFreq.delta p 10 3 : ℚ) := by linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [eq4, eq2]
  ring

/-- **🏆 ЗАМЫКАНИЕ ВЕТВИ 7 MOD 8:** `γ_{10,1} = h₁ − h₂/2`,
`h₁ = h(−p)`, `h₂ = h(−5p)` — БЕЗУСЛОВНО. -/
theorem gamma_ten_one_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (GiriFreq.gamma p 10 1 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 2 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hA := gamma_ten_one_sub_three_of_mod8_seven p hp8 hp7
  have hB := two_gamma_ten_two_sub_four p hp7
  have hWval := OctalUltimate.half_ten_dirichlet p hp2 (Fact.out : p % 4 = 3)
  have h1d : OctalClose.h1Dirichlet p = OctalClose.h1 p :=
    (OctalClose.h1_eq_dirichlet p hp7).symm
  rw [h1d] at hWval
  have hWtel := W_telescope p hp2
  rw [hWtel] at hWval
  have hS := S_telescope p hp2
  have hg5 := OctalQuarter.gamma_ten_five_7mod8 p hp8 hp7
  have hc2 : (GiriFreq.chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hc10 : (GiriFreq.chi p 10 : ℚ) = (GiriFreq.chi p 5 : ℚ) := by
    rw [BerndtPilot3.chi_ten_eq_mul_q p, hc2, one_mul]
  rw [hg5] at hWval
  have hstr := struct_7mod8 p hp8
  rw [hWtel, hS] at hstr
  have hd0 : (GiriFreq.delta p 10 0 : ℚ) = (GiriFreq.gamma p 10 1 : ℚ) :=
    DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p
  have hd1 : (GiriFreq.delta p 10 1 : ℚ)
      = (GiriFreq.gamma p 10 2 : ℚ) - (GiriFreq.gamma p 10 1 : ℚ) := by
    have h := GiriFreq.delta_eq_gamma_diff p 10 1 (by norm_num)
      (GiriOctal.prime_not_dvd_ten p hp2 (Fact.out : p % 4 = 3)) (by norm_num)
    exact_mod_cast h
  rw [hd0, hd1, hg5] at hstr
  linarith [hstr, hWval, hA, hB]

/-- δ-форма: `δ₀ = h₁ − h₂/2` (7 mod 8) — тот же результат на языке δ. -/
theorem delta_ten_zero_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (GiriFreq.delta p 10 0 : ℚ) = OctalClose.h1 p - OctalClose.h2 p / 2 := by
  rw [DeltaAdv3.delta_ten_zero_eq_gamma_ten_one p]
  exact gamma_ten_one_7mod8 p hp8 hp7

/-- **🏆 ТОЧКА `EB10 1` НА ВЕТВИ 7 MOD 8 — ДОКАЗАНА БЕЗУСЛОВНО** (`EBlockB10K1`).
Вместе с ветвями 3 mod 8 (`eb10_attack.lean`) это закрывает №90 целиком
(для обеих статейных ветвей ord). -/
theorem EBlockB10K1_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    DeltaAdv3.EBlockB10K1 p := by
  rw [DeltaAdv3.eblockB10_iff_gamma_one p hp7]
  have h := gamma_ten_one_7mod8 p hp8 hp7
  have hc2 : (GiriFreq.chi p 2 : ℚ) = 1 := by
    rw [OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8]
    norm_num
  have hc10 : (GiriFreq.chi p 10 : ℚ)
      = (GiriFreq.chi p 2 : ℚ) * (GiriFreq.chi p 5 : ℚ) :=
    BerndtPilot3.chi_ten_eq_mul_q p
  rw [h, hc10, hc2]
  ring

-- ============================================================
-- §7. ВИТРИНЫ И АУДИТ
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 7 (7 mod 8): точка `EB10 1` — безусловно (ядро Lean). -/
theorem EBlockB10K1_seven_via_CRT : DeltaAdv3.EBlockB10K1 7 :=
  EBlockB10K1_7mod8 7 (by norm_num) (by norm_num)

/-- ВИТРИНА p = 7: `γ₁ − γ₃ = −h₂`. -/
theorem gamma_seven_sub_three : (GiriFreq.gamma 7 10 1 : ℚ) - (GiriFreq.gamma 7 10 3 : ℚ)
    = -OctalClose.h2 7 :=
  gamma_ten_one_sub_three_of_mod8_seven 7 (by norm_num) (by norm_num)

end Showcases

-- ============================================================
-- §8. ПОЛНОЕ ЗАКРЫТИЕ №90: ОБЕ СТАТЕЙНЫЕ ВЕТВИ ТОЧКИ EB10 1
-- ============================================================

/-- Точка `EB10 1`, ветвь 3 mod 8, Th.1 (`ord₁₀ = (p−1)/2`) — из `eb10_attack.lean`
(переналожено для полноты картины: там же ветвь Th.2). -/
theorem EBlockB10K1_3mod8_th1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    DeltaAdv3.EBlockB10K1 p :=
  Eb10Attack.EBlockB10K1_th1_of_ord p hp7 hp8 hord

/-- Точка `EB10 1`, ветвь 3 mod 8, Th.2 (10 — первообразный корень). -/
theorem EBlockB10K1_3mod8_th2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    DeltaAdv3.EBlockB10K1 p :=
  Eb10Attack.EBlockB10K1_th2_of_ord p hp7 hp8 hord

/-- **🏆 №90 ЗАКРЫТ ПОЛНОСТЬЮ** (дихотомия ветвей): для `p ≡ 3 (mod 8)` — Th.1/Th.2
(3 mod 8, `eb10_attack.lean`), для `p ≡ 7 (mod 8)` — этот файл (без ord-гипотез). -/
theorem EBlockB10K1_branches (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hp8 : p % 8 = 7) :
    DeltaAdv3.EBlockB10K1 p :=
  EBlockB10K1_7mod8 p hp8 hp7

-- ============================================================
-- АУДИТ ЯДРА
-- ============================================================

#print axioms Eb10SevenMod8.key_gen
#print axioms Eb10SevenMod8.Gamma_eq_gamma_gen
#print axioms Eb10SevenMod8.T10int_crt
#print axioms Eb10SevenMod8.S5int_crt
#print axioms Eb10SevenMod8.BchiPsi10_five_eq_T10
#print axioms Eb10SevenMod8.BchiPsi5_eq_S5int
#print axioms Eb10SevenMod8.gamma_ten_one_sub_three_of_mod8_seven
#print axioms Eb10SevenMod8.two_gamma_ten_two_sub_four
#print axioms Eb10SevenMod8.gamma_ten_one_7mod8
#print axioms Eb10SevenMod8.EBlockB10K1_7mod8
#print axioms Eb10SevenMod8.EBlockB10K1_branches

end Eb10SevenMod8
