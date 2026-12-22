
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

-- 10 ≠ 0 в ZMod p (p простое, p ≠ 2, p ≠ 5) — ДОКАЗАНО
lemma ten_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h5 : p ≠ 5) : (10 : ZMod p) ≠ 0 := by
  intro h
  have hpd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp h
  have hfac : p ∣ 2 ∨ p ∣ 5 := by
    have hd25 : p ∣ 2 * 5 := by simpa using hpd
    exact (Nat.Prime.dvd_mul (show Nat.Prime p from Fact.out)).mp hd25
  rcases hfac with h2 | h5dvd
  · have h2c : p = 1 ∨ p = 2 := (Nat.dvd_prime (p := 2) (m := p) (by decide : Nat.Prime 2)).mp h2
    rcases h2c with hp1 | hp2
    · have hp_ne1 : p ≠ 1 := Nat.Prime.ne_one (show Nat.Prime p from Fact.out)
      omega
    · exact hp hp2
  · have h5c : p = 1 ∨ p = 5 := (Nat.dvd_prime (p := 5) (m := p) (by decide : Nat.Prime 5)).mp h5dvd
    rcases h5c with hp1 | hp5
    · have hp_ne1 : p ≠ 1 := Nat.Prime.ne_one (show Nat.Prime p from Fact.out)
      omega
    · exact h5 hp5


theorem theorem_I {p d : ℕ} [Fact p.Prime] (h10 : (10 : ZMod p) ≠ 0)
    (hd : d ≠ 0) (h2 : d ∣ p - 1) :
    d ∣ (p - 1) / orderOf (10 : ZMod p) ↔ (10 : ZMod p) ^ ((p - 1) / d) = 1 := by
  have h1 : orderOf (10 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h10)
  have hsym : d ∣ (p - 1) / orderOf (10 : ZMod p) ↔ orderOf (10 : ZMod p) ∣ (p - 1) / d := by
    have hleft : d ∣ (p - 1) / orderOf (10 : ZMod p) ↔ orderOf (10 : ZMod p) * d ∣ p - 1 := Nat.dvd_div_iff_mul_dvd h1
    have hright : orderOf (10 : ZMod p) ∣ (p - 1) / d ↔ d * orderOf (10 : ZMod p) ∣ p - 1 := Nat.dvd_div_iff_mul_dvd h2
    constructor
    · intro hdv; rw [hleft] at hdv; rw [Nat.mul_comm] at hdv; exact (hright).mpr hdv
    · intro hv; rw [hright] at hv; rw [Nat.mul_comm] at hv; exact (hleft).mpr hv
  rw [hsym]
  exact orderOf_dvd_iff_pow_eq_one (x := (10 : ZMod p)) (n := (p - 1) / d)

-- 12kk: k = (p-1)/ord_p(10) чётно ⟺ (10/p) = 1
theorem even_k_iff_legendre_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h5 : p ≠ 5) :
    2 ∣ (p - 1) / orderOf (10 : ZMod p) ↔ legendreSym p 10 = 1 := by
  have h10nz : (10 : ZMod p) ≠ 0 := ten_ne_zero hp h5
  have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out) hp
  have h2dvd : 2 ∣ p - 1 := by
    rcases hpodd with ⟨k, hk⟩
    use k
    omega
  have hI := theorem_I (p := p) (d := 2) h10nz (by norm_num) h2dvd
  have heuler := legendreSym.eq_pow (p := p) (a := 10)
  have hp2 : p / 2 = (p - 1) / 2 := by
    rcases hpodd with ⟨k, hk⟩
    omega
  -- heuler.symm: ↑10^(p/2) = ↑(legendreSym p 10)
  have hrev : ((10 : ℤ) : ZMod p) ^ (p / 2) = ((legendreSym p 10 : ℤ) : ZMod p) := by
    simpa using heuler.symm
  constructor
  · intro h2k
    have hpow : (10 : ZMod p) ^ ((p - 1) / 2) = 1 := (hI).mp h2k
    -- ls = 1: ↑ls = ↑10^(p/2) = ↑10^((p-1)/2) = 1
    have hlsZ : ((legendreSym p 10 : ℤ) : ZMod p) = (1 : ZMod p) := by
      rw [← hrev]
      rw [hp2]
      simpa using hpow
    -- ls ∈ {1,-1} (10 ≠ 0 mod p ⟹ ls ≠ 0); ls = -1 даёт -1=1 mod p ⟹ p|2 ⟹ противоречие
    have h10z : ((10 : ℤ) : ZMod p) ≠ 0 := by simpa using h10nz
    have hcases : legendreSym p 10 = 1 ∨ legendreSym p 10 = -1 := by
      by_cases hsq : IsSquare ((10 : ℤ) : ZMod p)
      · left
        exact (legendreSym.eq_one_iff (p := p) (a := 10) h10z).mpr hsq
      · right
        exact (legendreSym.eq_neg_one_iff (p := p) (a := 10)).mpr hsq
    rcases hcases with h1 | hneg1
    · exact h1
    · -- ls = -1: ↑(-1) = ↑1 (hlsZ) ⟹ -1 = 1 mod p ⟹ p | 2 ⟹ p = 2 противоречие
      exfalso
      have hz : ((legendreSym p 10 : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by simp [hneg1]
      have h2z : (2 : ZMod p) = 0 := by
        have hminus : ((-1 : ℤ) : ZMod p) = (1 : ZMod p) := by simpa [hneg1] using hlsZ
        have hadd := congrArg (fun x : ZMod p => x + 1) hminus
        -- hadd: ↑(-1)+1 = 1+1; ↑(-1)+1 = 0 ⟹ 1+1 = 0
        have hneg1_add : ((-1 : ℤ) : ZMod p) + 1 = 0 := by simp
        have hfinal : (1 : ZMod p) + (1 : ZMod p) = 0 := by
          rw [← hadd]
          exact hneg1_add
        have h2eq : (2 : ZMod p) = (1 : ZMod p) + (1 : ZMod p) := by norm_num
        rw [h2eq]
        exact hfinal
      have hpdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
      have hpc : p = 1 ∨ p = 2 := by
        -- p | 2, p простое
        have h2dvd_p : p ∣ 2 := hpdvd
        have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hpdvd
        have hp_ge1 : 1 ≤ p := Nat.Prime.one_le (show Nat.Prime p from Fact.out)
        omega
      rcases hpc with hp1 | hp2
      · exact (Nat.Prime.ne_one (show Nat.Prime p from Fact.out)) hp1
      · exact hp hp2
  · intro hls1
    have h10pow : ((10 : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← hp2]
      rw [hrev]
      simp [hls1]
    have hpow : (10 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      simpa using h10pow
    exact (hI).mpr hpow
