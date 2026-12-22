import berndt_pilot13
import octal_close
import octal_ultimate
import gamma_sets

-- служебная проба кирпича 14: проверка связок «безусловная def-цель → потребитель»

open scoped BigOperators

open GiriFreq

#check @BerndtPilot13.th1_delta_goal_3mod8_unconditional
#check @BerndtPilot13.th1_delta_goal_7mod8_unconditional
#check @BerndtPilot13.th2_delta_goal_7mod8_unconditional
#check @BerndtPilot13.th3_delta_goal_unconditional
#check @GiriOctal.sum9_th1_3mod8
#check @GiriOctal.sum9_th1_7mod8
#check @GiriOctal.sum11_th2_3mod8
#check @GiriOctal.sum11_th2_7mod8
#check @GiriOctal.sum7_th3
#check @GiriOctal.th3_consequences
#check @GiriOctal.two_mul_sum_ncount_ten
#check @GiriOctal.two_mul_sum_ncount_eight

-- связка 1: 7 mod 8, def-цель с classNumber-именами
example (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    GiriOctal.th1_delta_goal_7mod8 p (OctalClose.h1 p) (OctalClose.h2 p) :=
  BerndtPilot13.th1_delta_goal_7mod8_unconditional p hp7

-- связка 1b: Th.3, def-цель с h2K2
example (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    GiriOctal.th3_delta_goal p (OctalClose.h1 p) (OctalUltimate.h2K2 p) :=
  BerndtPilot13.th3_delta_goal_unconditional p hp7

-- связка 2: sum9 из безусловной def-цели
example (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 9 * OctalClose.h1 p :=
  GiriOctal.sum9_th1_3mod8 p
    (BerndtPilot13.th1_delta_goal_3mod8_unconditional p hp7 hp8 hord) hp8 hord

-- связка 3: следствия Th.3 статьи — безусловно
example (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 7) (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = OctalUltimate.h2K2 p ∧
      ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
        - (ncount p 8 7 : ℚ)) = OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hg := BerndtPilot13.th3_delta_goal_unconditional p hp7
  have hc := hg hp8 hord
  exact GiriOctal.th3_consequences p hp2 (Fact.out : p % 4 = 3) hc.1 hc.2.1

-- связка 4: мост Satz 11 (ℚ-форма) через каст ℤ → ℚ
example (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 3) (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount p 10 k : ℚ))
      = 9 * (((p - 1) / 2 : ℕ) : ℚ) - 9 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := BerndtPilot3.prime_ne_two_of_mod_four p (Fact.out : p % 4 = 3)
  have hZ := GiriOctal.two_mul_sum_ncount_ten p hp2 (Fact.out : p % 4 = 3)
  have h9 : (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 9 * OctalClose.h1 p :=
    GiriOctal.sum9_th1_3mod8 p
      (BerndtPilot13.th1_delta_goal_3mod8_unconditional p hp7 hp8 hord) hp8 hord
  have hc := congrArg (fun z : ℤ => (z : ℚ)) hZ
  push_cast at hc
  rw [h9] at hc
  exact hc
