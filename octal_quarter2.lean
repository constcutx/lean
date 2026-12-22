import octal_quarter

/-!
# octal_quarter2.lean — DELTAP2: четверть-сумма γ_{8,2} = 0 / h(−p)

**Новое (0 sorry/axiom/admit):** порт доказательства P2 из
`ath/research/octal_delta_advance.md` §3 («отражение + удвоение»).
Для простого `p ≡ 3 (mod 4)`:

* `gamma_eight_two_3mod8` — `p ≡ 3 (mod 8)` ⟹ `γ_{8,2} := Σ_{r≤p/4} χ_p(r) = 0`
  (чистая комбинаторика; числа классов НЕ используются);
* `gamma_eight_two_7mod8` — `p ≡ 7 (mod 8)`, `p ≥ 7` ⟹ `γ_{8,2} = h(−p)`,
  где `h(−p) = classNumber ℚ(√−p)` (в форме `OctalClose.h1`), через P1
  (`OctalQuarter.gamma_half_h1`, `octal_quarter.lean`);
* `gamma_eight_two_classNumber` — сводная форма
  `γ_{8,2} = if p % 8 = 3 then 0 else h(−p)`.

Ядро (`gamma_eight_two_master`) — Finset-биекции отражения `r ↦ (p−1)/2 − r`,
удвоения `s ↦ 2s` и сдвига нечётных `s ↦ 2s+1` (`Finset.sum_image`),
дающие соотношение `(1 + χ_p(2))·γ_{p/2} = 2·γ_{8,2}`; обе ветви —
немедленные следствия. Витрины: p = 7, 23, 31 (значения 1, 3, 3)
и p = 11 (ветвь 3 mod 8, ноль).

Сборка (cwd = ath/lean):
  python3 m2_compile.py octal_quarter2.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators

namespace OctalQuarter2

open GiriFreq

-- ============================================================
-- §0. ТЕХНИКА: АРИФМЕТИКА, χ, ОТРАЖЕНИЕ
-- ============================================================

/-- `2·p/8 = p/4` — переиндексация `γ_{8,2}` к сумме `Σ_{r ≤ p/4} χ(r)`. -/
lemma two_mul_p_div_eight (p : ℕ) : 2 * p / 8 = p / 4 := by
  have h := Nat.mul_div_mul_left (m := 2) p 4 (by norm_num)
  simpa using h

/-- `p ≡ 3 (mod 4)` ⟹ `(p−1)/2 = 2·(p/4) + 1` (т.е. `N = 2M + 1`). -/
lemma half_eq_two_quarter_add_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (p - 1) / 2 = 2 * (p / 4) + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by
    have h := Nat.div_add_mod p 4
    have hp4 : p % 4 = 3 := Fact.out
    omega⟩
  rw [hm]
  omega

/-- `χ(2)² = 1` для нечётного простого `p`. -/
lemma chi_two_mul_self (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    chi p 2 * chi p 2 = 1 := by
  have h : ((2 : ℤ) : ZMod p) ≠ 0 := by
    simpa using F2Mod8.two_ne_zero_zmod (p := p) hp2
  have hsq := legendreSym.sq_one (p := p) (a := (2 : ℤ)) h
  simpa [chi, pow_two] using hsq

/-- Мультипликативность χ по произведению натуральных аргументов. -/
lemma chi_mul (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    chi p (a * b) = chi p a * chi p b := by
  unfold chi
  rw [Nat.cast_mul]
  exact legendreSym.mul p (a : ℤ) (b : ℤ)

/-- **Отражение**: при `p ≡ 3 (mod 4)` и `r ≤ (p−1)/2`
`χ((p−1)/2 − r) = −χ(2)·χ(2r+1)`. -/
lemma chi_half_sub (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp2 : p ≠ 2)
    {r : ℕ} (hr : r ≤ (p - 1) / 2) :
    chi p ((p - 1) / 2 - r) = -(chi p 2 * chi p (2 * r + 1)) := by
  have h2N : 2 * ((p - 1) / 2) = p - 1 := F2Mod8.two_mul_half (p := p) hp2
  set d : ℕ := (p - 1) / 2 - r with hd
  have hd_add : d + r = (p - 1) / 2 := by
    rw [hd]
    exact Nat.sub_add_cancel hr
  have h2d : 2 * d = p - (2 * r + 1) := by
    have h : (2 * r + 1) + 2 * d = p := by
      calc (2 * r + 1) + 2 * d = 2 * (d + r) + 1 := by ring
        _ = 2 * ((p - 1) / 2) + 1 := by rw [hd_add]
        _ = (p - 1) + 1 := by rw [h2N]
        _ = p := Nat.sub_add_cancel (Nat.Prime.one_le (Fact.out : p.Prime))
    exact Nat.eq_sub_of_add_eq' h
  have hchi2d : chi p (2 * d) = chi p 2 * chi p d := chi_mul p 2 d
  have hchiR : chi p (p - (2 * r + 1)) = -chi p (2 * r + 1) := by
    have h2r : 2 * r ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 hr
    rw [h2N] at h2r
    have h2r1 : 2 * r + 1 ≤ p := by
      have h1 : 2 * r + 1 ≤ (p - 1) + 1 := Nat.add_le_add_right h2r 1
      rwa [Nat.sub_add_cancel (Nat.Prime.one_le (Fact.out : p.Prime))] at h1
    rw [chi_compl p hp2 h2r1,
      ZMod.χ₄_nat_three_mod_four (Fact.out : p % 4 = 3)]
    ring
  have h1 : chi p 2 * chi p d = -chi p (2 * r + 1) := by
    rw [← hchi2d, h2d, hchiR]
  calc chi p d = 1 * chi p d := (one_mul _).symm
    _ = chi p 2 * chi p 2 * chi p d := by rw [chi_two_mul_self p hp2]
    _ = chi p 2 * (chi p 2 * chi p d) := by ring
    _ = chi p 2 * (-(chi p (2 * r + 1))) := by rw [h1]
    _ = -(chi p 2 * chi p (2 * r + 1)) := by ring

-- ============================================================
-- §1. ЯДРО P2: (1 + χ(2))·γ_{p/2} = 2·γ_{8,2}
-- ============================================================

/-- **Ключевое соотношение P2** («отражение + удвоение», ср. §3 отчёта):
для простого `p ≡ 3 (mod 4)` `(1 + χ_p(2))·γ_{p/2} = 2·γ_{8,2}`. -/
lemma gamma_eight_two_master (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp2 : p ≠ 2) :
    (1 + chi p 2) * gamma p 2 1 = 2 * gamma p 8 2 := by
  classical
  set N : ℕ := (p - 1) / 2 with hN
  set M : ℕ := p / 4 with hM
  set R : ℤ := (∑ r ∈ Finset.Icc (M + 1) (N - 1), chi p r) with hR
  set E : ℤ := (∑ r ∈ (Finset.Icc 1 N).filter Even, chi p r) with hE
  set O : ℤ := (∑ r ∈ (Finset.Icc 1 N).filter Odd, chi p r) with hO
  set D : ℤ := (∑ r ∈ Finset.Icc 1 M, chi p (2 * r + 1)) with hD
  have hNM : N = 2 * M + 1 := by
    rw [hN, hM]
    exact half_eq_two_quarter_add_one p
  have hNpos : 1 ≤ N := by omega
  have hMN : M ≤ N - 1 :=
    (Nat.le_sub_iff_add_le (show 1 ≤ N by omega)).mpr (by omega)
  -- γ-суммы через N и M
  have hGam : gamma p 2 1 = ∑ r ∈ Finset.Icc 1 N, chi p r := by
    unfold gamma
    rw [one_mul]
    have h : p / 2 = N := by
      rw [hN]
      exact F2Mod8.div_two_eq_half (p := p) hp2
    rw [h]
  have hS : gamma p 8 2 = ∑ r ∈ Finset.Icc 1 M, chi p r := by
    unfold gamma
    have h : 2 * p / 8 = M := by
      rw [hM]
      exact two_mul_p_div_eight p
    rw [h]
  -- (A) телескоп: γ_{p/2} = γ_{8,2} + R + χ(N), χ(N) = −χ(2)
  have hA : gamma p 2 1 = gamma p 8 2 + R + (-(chi p 2)) := by
    have htop : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
    have hsum1 := Finset.sum_Icc_succ_top (a := 1) (b := N - 1)
      (by rw [htop]; exact hNpos) (fun r : ℕ => chi p r)
    rw [htop] at hsum1
    have hsum2 := GiriFreq.sum_Icc_sub (fun r : ℕ => chi p r) hMN
    have hT : (∑ r ∈ Finset.Icc 1 (N - 1), chi p r) =
        (∑ r ∈ Finset.Icc 1 M, chi p r) + R := by
      rw [hR, hsum2]
      ring
    have hNchi : chi p N = -(chi p 2) := by
      have h := chi_half_sub (p := p) hp2 (r := 0) (by omega)
      rw [← hN] at h
      simpa [chi] using h
    calc gamma p 2 1 = ∑ r ∈ Finset.Icc 1 N, chi p r := hGam
      _ = (∑ r ∈ Finset.Icc 1 (N - 1), chi p r) + chi p N := hsum1
      _ = ((∑ r ∈ Finset.Icc 1 M, chi p r) + R) + chi p N := by rw [hT]
      _ = gamma p 8 2 + R + (-(chi p 2)) := by rw [← hS, hNchi]
  -- (B) чётные точки: биекция s ↦ 2s
  have hEvenSet : (Finset.Icc 1 N).filter Even =
      (Finset.Icc 1 M).image (fun r : ℕ => 2 * r) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨ht1, htN⟩, hte⟩
      obtain ⟨s, rfl⟩ := even_iff_exists_two_mul.mp hte
      exact ⟨s, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨s, ⟨hs1, hsM⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, even_iff_exists_two_mul.mpr ⟨s, rfl⟩⟩
  -- (C) нечётные точки: {1} ∪ {2s+1}
  have hOddSet : (Finset.Icc 1 N).filter Odd =
      insert 1 ((Finset.Icc 1 M).image (fun r : ℕ => 2 * r + 1)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨ht1, htN⟩, htodd⟩
      rcases htodd with ⟨s, rfl⟩
      rcases s with _ | s'
      · exact Or.inl (by norm_num)
      · refine Or.inr ⟨s' + 1, ⟨⟨by omega, by omega⟩, rfl⟩⟩
    · rintro (rfl | ⟨s, ⟨hs1, hsM⟩, rfl⟩)
      · exact ⟨⟨le_refl 1, by omega⟩, ⟨0, by norm_num⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨s, rfl⟩⟩
  have hEven : E = chi p 2 * gamma p 8 2 := by
    rw [hE, hEvenSet, Finset.sum_image (s := Finset.Icc 1 M)
      (g := fun r : ℕ => 2 * r) (f := fun t : ℕ => chi p t)
      (fun a _ b _ hab => by
        have hab' : 2 * a = 2 * b := hab
        omega)]
    rw [hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact chi_mul p 2 r
  have hDval : O = 1 + D := by
    have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 M).image (fun r : ℕ => 2 * r + 1) := by
      rw [Finset.mem_image]
      rintro ⟨s, hs, hsval⟩
      rw [Finset.mem_Icc] at hs
      omega
    rw [hO, hOddSet, Finset.sum_insert hnotmem, hD]
    rw [show chi p 1 = 1 by simp [chi]]
    congr 1
    exact Finset.sum_image (s := Finset.Icc 1 M) (g := fun r : ℕ => 2 * r + 1)
      (f := fun t : ℕ => chi p t) (fun a _ b _ hab => by
        have hab' : 2 * a + 1 = 2 * b + 1 := hab
        omega)
  have hParSum : (∑ r ∈ Finset.Icc 1 N, chi p r) = E + O := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 N)
      (p := fun r : ℕ => Even r) (f := fun r : ℕ => chi p r)
    have hnot : (Finset.Icc 1 N).filter (fun r : ℕ => ¬ Even r) =
        (Finset.Icc 1 N).filter Odd :=
      Finset.filter_congr (fun r _ => Nat.not_even_iff_odd)
    rw [hnot, ← hE, ← hO] at hsplit
    exact hsplit.symm
  have hPar : gamma p 2 1 = chi p 2 * gamma p 8 2 + O := by
    rw [hGam, hParSum, hEven]
  -- (D) отражение: R = −χ(2)·(O − 1)
  have hRrefl : R = ∑ r ∈ Finset.Icc 1 M, chi p (N - r) := by
    have hset : (Finset.Icc 1 M).image (fun r : ℕ => N - r) =
        Finset.Icc (M + 1) (N - 1) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨s, ⟨hs1, hsM⟩, rfl⟩
        exact ⟨(Nat.le_sub_iff_add_le (show s ≤ N by omega)).mpr (by omega),
          Nat.sub_le_sub_left hs1 N⟩
      · rintro ⟨ht1, ht2⟩
        have ht2' : t + 1 ≤ N := (Nat.le_sub_iff_add_le (show 1 ≤ N by omega)).mp ht2
        have htN : t ≤ N := by omega
        refine ⟨N - t, ⟨?_, ?_⟩, ?_⟩
        · exact (Nat.le_sub_iff_add_le htN).mpr (by omega)
        · exact (Nat.sub_le_iff_le_add).mpr (by omega)
        · exact Nat.sub_sub_self htN
    rw [hR, ← hset]
    exact Finset.sum_image (s := Finset.Icc 1 M) (g := fun r : ℕ => N - r)
      (f := fun t : ℕ => chi p t)
      (fun a ha b hb hab => by
        obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp (show a ∈ Finset.Icc 1 M from ha)
        obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp (show b ∈ Finset.Icc 1 M from hb)
        have haN : a ≤ N := by omega
        have hbN : b ≤ N := by omega
        have hab' : N - a = N - b := hab
        calc a = N - (N - a) := (Nat.sub_sub_self haN).symm
          _ = N - (N - b) := by rw [hab']
          _ = b := Nat.sub_sub_self hbN)
  have hRchi : R = ∑ r ∈ Finset.Icc 1 M, (-(chi p 2 * chi p (2 * r + 1))) := by
    rw [hRrefl]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    have h : chi p ((p - 1) / 2 - r) = -(chi p 2 * chi p (2 * r + 1)) :=
      chi_half_sub (p := p) hp2 (by omega)
    rw [← hN] at h
    exact h
  have hB : R = -(chi p 2 * (O - 1)) := by
    rw [hRchi, Finset.sum_neg_distrib]
    have hDsum : (∑ r ∈ Finset.Icc 1 M, chi p 2 * chi p (2 * r + 1)) =
        chi p 2 * D := by
      rw [hD, Finset.mul_sum]
    rw [hDsum]
    have hDO : D = O - 1 := by linarith [hDval]
    rw [hDO]
  -- (E) алгебра
  have hO' : O = gamma p 2 1 - chi p 2 * gamma p 8 2 := by linarith [hPar]
  have hR' : R = gamma p 8 2 - chi p 2 * gamma p 2 1 + chi p 2 := by
    calc R = -(chi p 2 * (O - 1)) := hB
      _ = -(chi p 2 * ((gamma p 2 1 - chi p 2 * gamma p 8 2) - 1)) := by rw [hO']
      _ = gamma p 8 2 - chi p 2 * gamma p 2 1 + chi p 2 := by
        have hmul : chi p 2 * (chi p 2 * gamma p 8 2) = gamma p 8 2 := by
          rw [← mul_assoc, chi_two_mul_self p hp2, one_mul]
        rw [show chi p 2 * ((gamma p 2 1 - chi p 2 * gamma p 8 2) - 1)
              = chi p 2 * gamma p 2 1 - chi p 2 * (chi p 2 * gamma p 8 2) - chi p 2
            by ring]
        rw [hmul]
        ring
  have hA2 : gamma p 2 1 = 2 * gamma p 8 2 - chi p 2 * gamma p 2 1 := by
    calc gamma p 2 1 = gamma p 8 2 + R + (-(chi p 2)) := hA
      _ = gamma p 8 2 + (gamma p 8 2 - chi p 2 * gamma p 2 1 + chi p 2) + (-(chi p 2)) := by
        rw [hR']
      _ = 2 * gamma p 8 2 - chi p 2 * gamma p 2 1 := by ring
  calc (1 + chi p 2) * gamma p 2 1
      = gamma p 2 1 + chi p 2 * gamma p 2 1 := by ring
    _ = (2 * gamma p 8 2 - chi p 2 * gamma p 2 1) + chi p 2 * gamma p 2 1 := by
        linarith [hA2]
    _ = 2 * gamma p 8 2 := by ring

-- ============================================================
-- §2. ОБЕ ВЕТВИ И СВОДНАЯ ФОРМА
-- ============================================================

/-- `p ≡ 3 (mod 8)` ⟹ `γ_{8,2} = 0` (безусловно; без чисел классов). -/
theorem gamma_eight_two_3mod8 (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 3) :
    gamma p 8 2 = 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  haveI : Fact (p % 4 = 3) := ⟨by
    rw [← Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 8), hp8]⟩
  have hm := gamma_eight_two_master p hp2
  have he : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  rw [he] at hm
  have h2 : 2 * gamma p 8 2 = 0 := by
    have h := hm
    ring_nf at h
    omega
  omega

/-- `p ≡ 7 (mod 8)`, `p ≥ 7` ⟹ `γ_{8,2} = h(−p)` (P1 + отражение/удвоение). -/
theorem gamma_eight_two_7mod8 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (gamma p 8 2 : ℚ) = OctalClose.h1 p := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp8
  have hm := gamma_eight_two_master p hp2
  have he : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  rw [he] at hm
  have hSG : gamma p 8 2 = gamma p 2 1 := by
    have h := hm
    ring_nf at h
    omega
  rw [hSG, OctalQuarter.gamma_half_h1 p hp7, he]
  norm_num

/-- При `p ≡ 3 (mod 4)` и `p % 8 ≠ 3` выполнено `p % 8 = 7`. -/
lemma mod8_eq_seven_of_mod4_three (p : ℕ) (h4 : p % 4 = 3) (h3 : p % 8 ≠ 3) :
    p % 8 = 7 := by
  have hmod : p % 8 % 4 = 3 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 8)]
    exact h4
  have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
  interval_cases h : p % 8 <;> norm_num at hmod <;> simp_all

/-- 🎯 **Сводная форма P2**: `γ_{8,2} = if p % 8 = 3 then 0 else h(−p)`. -/
theorem gamma_eight_two_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    (gamma p 8 2 : ℚ) = if p % 8 = 3 then 0 else OctalClose.h1 p := by
  by_cases h3 : p % 8 = 3
  · rw [ite_eq_left h3]
    rw [gamma_eight_two_3mod8 p h3]
    norm_num
  · rw [ite_eq_right h3]
    exact gamma_eight_two_7mod8 p
      (mod8_eq_seven_of_mod4_three p (Fact.out : p % 4 = 3) h3) hp7

-- ============================================================
-- §3. ВИТРИНЫ p = 7, 23, 31 (и p = 11 — ветвь 3 mod 8)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩

/-- Витрина `p = 7` (7 mod 8): `γ_{8,2} = h(−7)`. -/
theorem gamma_eight_two_seven :
    (gamma 7 8 2 : ℚ) = OctalClose.h1 7 :=
  gamma_eight_two_7mod8 7 (by norm_num) (by norm_num)

/-- `h(−23) = classNumber ℚ(√−23) = 3` (ср. `OctalUltimate.h1_twentythree`). -/
theorem h1_twentythree : OctalClose.h1 23 = 3 := by
  unfold OctalClose.h1
  have h : (NumberField.classNumber (ParamGround.KP 23) : ℤ) = ParamFinal.hMinus 23 :=
    ParamFullClose.main_theorem 23 (by norm_num)
  rw [h]
  unfold ParamFinal.hMinus
  have hS : XAltHminus.dirichletSum 23 = -69 := by
    unfold XAltHminus.dirichletSum
    decide
  rw [hS]
  norm_num

/-- Витрина `p = 23` (7 mod 8): `γ_{8,2} = h(−23)`. -/
theorem gamma_eight_two_twentythree :
    (gamma 23 8 2 : ℚ) = OctalClose.h1 23 :=
  gamma_eight_two_7mod8 23 (by norm_num) (by norm_num)

/-- Витрина `p = 31` (7 mod 8): `γ_{8,2} = h(−31)`. -/
theorem gamma_eight_two_thirtyone :
    (gamma 31 8 2 : ℚ) = OctalClose.h1 31 :=
  gamma_eight_two_7mod8 31 (by norm_num) (by norm_num)

/-- Витрина `p = 11` (3 mod 8): `γ_{8,2} = 0`. -/
theorem gamma_eight_two_eleven : gamma 11 8 2 = 0 :=
  gamma_eight_two_3mod8 11 (by norm_num)

/-- Числа: `γ_{8,2}(7) = 1 = h(−7)`. -/
theorem svidetel_seven : (gamma 7 8 2 : ℚ) = 1 := by
  rw [gamma_eight_two_seven, OctalClose.h1_seven]

/-- Числа: `γ_{8,2}(23) = 3 = h(−23)`. -/
theorem svidetel_twentythree : (gamma 23 8 2 : ℚ) = 3 := by
  rw [gamma_eight_two_twentythree, h1_twentythree]

/-- Числа: `γ_{8,2}(31) = 3 = h(−31)`. -/
theorem svidetel_thirtyone : (gamma 31 8 2 : ℚ) = 3 := by
  rw [gamma_eight_two_thirtyone, OctalClose.h1_thirtyone]

/-- Ядро Lean: значения `γ_{8,2}` = 1, 3, 3 (p = 7, 23, 31) и 0 (p = 11). -/
theorem gamma_eight_two_values :
    gamma 7 8 2 = 1 ∧ gamma 23 8 2 = 3 ∧ gamma 31 8 2 = 3 ∧
      gamma 11 8 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Showcases

end OctalQuarter2
