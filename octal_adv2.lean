import giri_freq
import f2_mod8
import octal_close
import octal_quarter

/-!
# octal_adv2.lean — DELTA-ADV2: следующие податливые δ-тождества (после P1/P2)

**Контекст** (`ath/research/octal_delta_advance.md` §5, `octal_delta_recon.md` §4):

* P1 (`octal_quarter.gamma_half_classNumber`): `γ_{p/2} = (2−χ(2))·h(−p)`;
* P2 (δ-структура b=8, доказательство человека + численно): `γ_{8,2} = 0`
  при `p ≡ 3 (mod 8)`, `= h(−p)` при `p ≡ 7 (mod 8)` — Lean-порта не было.

**Здесь (0 sorry/axiom):**

1. **MOVE-лемма** (`move`) — новый элементарный инструмент переиндексации для сумм
   `S(a,c) = Σ_{ap/b < r ≤ cp/b} χ_p(r)` при чётных `b, a, c` и `p ≡ 3 (mod 4)`:
   `S(a,c) = χ(2)·[ S(a/2, c/2) − S((b−c)/2, (b−a)/2) ]`
   (чётные r ↔ удвоение аргумента; нечётные r = p−2s ↔ отражение; `χ(p−2s) = −χ(2)χ(s)`).

2. **P2 в Lean** (`gamma8_two_eq_zero`, `gamma8_two_eq_h1`): `γ_{8,2} = 0` (3 mod 8),
   `= h(−p)` (7 mod 8, через P1 `octal_quarter.gamma_eight_four_7mod8`).

3. **Новые δ-тождества** (каждое — следствие MOVE, без Берндта и без класса h₂):
   * b=8, все `p ≡ 3 (mod 4)`: `δ_3 = −δ_1`, т.е. `γ_1 + γ_3 = γ_2 + γ_4`;
   * b=8, `p ≡ 3 (mod 8)`: `δ_0 = −δ_1` (⟹ P2 и `δ_0 = −δ_1 = δ_3`);
   * b=8, `p ≡ 7 (mod 8)`: `δ_2 = δ_1`;
   * b=10, `p ≡ 3 (mod 8)`: `δ_2 = −δ_1` (⟺ `γ_{10,3} = γ_{10,1}`), `δ_4 = 2δ_0 + δ_1`;
   * b=10, `p ≡ 7 (mod 8)`: `δ_1 + δ_4 = 0`, `δ_1 − δ_2 = 2δ_3`.

   Это «h₂-ортогональные» куски δ-векторов Th.1/Th.2/Th.3: они не требуют входной
   теоремы Берндта (Th 8.1/7.1). Оставшийся «берндтовский» остаток — значение `δ_0`
   (b=10) / `δ_1 = h(−2p)/4` (b=8, 7 mod 8).

Сборка (cwd = ath/lean):
  /home/cc/.elan/bin/lake env lean -R . octal_adv2.lean
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

namespace OctalAdv2

open GiriFreq

-- ============================================================
-- §0. χ-МОСТЫ И АРИФМЕТИЧЕСКИЕ ПОМОЩНИКИ
-- ============================================================

/-- `χ(2s) = χ(2)·χ(s)`. -/
lemma chi_two_mul (p : ℕ) [Fact p.Prime] (s : ℕ) :
    chi p (2 * s) = chi p 2 * chi p s := by
  unfold chi
  rw [Nat.cast_mul, legendreSym.mul]

/-- `χ(p−2s) = −χ(2)·χ(s)` при `p ≡ 3 (mod 4)` (отражение + удвоение). -/
lemma chi_compl_two_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {s : ℕ} (hs : 2 * s ≤ p) :
    chi p (p - 2 * s) = -(chi p 2 * chi p s) := by
  have h := chi_compl p hp2 (r := 2 * s) (by omega)
  rw [chi_two_mul] at h
  rw [h, ZMod.χ₄_nat_three_mod_four hp4]
  ring

/-- `p ∤ 2b`, если `p` простое нечётное и `p ∤ b`. -/
lemma not_dvd_two_mul (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpb : ¬ p ∣ b) :
    ¬ p ∣ 2 * b := by
  intro hd
  rcases (Fact.out : p.Prime).dvd_mul.mp hd with h | h
  · have hle := Nat.le_of_dvd (by norm_num) h
    have h2le := (Fact.out : p.Prime).two_le
    omega
  · exact hpb h

/-- `p ∤ 8` для `p ≡ 3 (mod 4)` (простое). -/
lemma not_dvd_eight (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ¬ p ∣ 8 := by
  intro hd
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  have h2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (h8 ▸ hd)
  have hle := Nat.le_of_dvd (by norm_num) h2
  have h2le := (Fact.out : p.Prime).two_le
  have hp2' : p = 2 := by omega
  have hmod := (Fact.out : p % 4 = 3)
  rw [hp2'] at hmod
  norm_num at hmod

/-- `p ∤ 10` для `p ≡ 3 (mod 4)` (простое). -/
lemma not_dvd_ten (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ¬ p ∣ 10 := by
  intro hd
  have h10 : (10 : ℕ) = 2 * 5 := by norm_num
  rcases (Fact.out : p.Prime).dvd_mul.mp (h10 ▸ hd) with h | h
  · have hle := Nat.le_of_dvd (by norm_num) h
    have h2le := (Fact.out : p.Prime).two_le
    have hp2' : p = 2 := by omega
    have hmod := (Fact.out : p % 4 = 3)
    rw [hp2'] at hmod
    norm_num at hmod
  · have hle := Nat.le_of_dvd (by norm_num) h
    have h2le := (Fact.out : p.Prime).two_le
    have hmod := (Fact.out : p % 4 = 3)
    have hp3 : p = 3 := by omega
    rw [hp3] at h
    norm_num at h

/-- Нечётное `r` (mod 4 = 3) даёт `r % 2 = 1`. -/
lemma mod_two_of_not_dvd {r : ℕ} (h : ¬ 2 ∣ r) : r % 2 = 1 := by
  have h1 : r % 2 ≠ 0 := by
    intro h0
    exact h (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- `2 ∣ p − r` для нечётных `p, r`, `r ≤ p`. -/
lemma two_dvd_sub_of_odd {p r : ℕ} (hp : p % 2 = 1) (hr : r % 2 = 1) (hrp : r ≤ p) :
    2 ∣ p - r := by
  obtain ⟨k1, hk1⟩ := Nat.odd_iff.mpr hp
  obtain ⟨k2, hk2⟩ := Nat.odd_iff.mpr hr
  exact ⟨k1 - k2, by omega⟩

/-- `¬ 2 ∣ p − 2s` при нечётном `p > 1`. -/
lemma not_two_dvd_odd_sub {p s : ℕ} (hp : p % 2 = 1) (hs : 2 * s ≤ p) :
    ¬ 2 ∣ p - 2 * s := by
  intro hd
  obtain ⟨k, hk⟩ := hd
  obtain ⟨k1, hk1⟩ := Nat.odd_iff.mpr hp
  omega

/-- `a·p/(2b) = (a/2)·p/b` при чётном `a`. -/
lemma div_two_mul_eq (p b a : ℕ) (ha : 2 ∣ a) :
    a * p / (2 * b) = a / 2 * p / b := by
  obtain ⟨a', rfl⟩ := ha
  rw [Nat.mul_div_right a' (by norm_num : 0 < 2)]
  rw [show (2 * a') * p = 2 * (a' * p) by ring]
  exact Nat.mul_div_mul_left (a' * p) b (by norm_num : 0 < 2)

/-- Верх члена нечётной переиндексации даёт `2s ≤ p`. -/
lemma two_mul_le_of_mem (p b a : ℕ) (hb : 0 < b) {s : ℕ}
    (hs : s ≤ (b - a) * p / (2 * b)) : 2 * s ≤ p := by
  have h0 : 0 < 2 * b := by positivity
  have h1 : s * (2 * b) ≤ (b - a) * p := (Nat.le_div_iff_mul_le h0).mp hs
  have e1 : s * (2 * b) = (2 * s) * b := by ring
  rw [e1] at h1
  have h3 : (b - a) * p ≤ p * b := by
    calc (b - a) * p ≤ b * p := Nat.mul_le_mul_right p (by omega)
      _ = p * b := by ring
  exact Nat.le_of_mul_le_mul_right (le_trans h1 h3) hb

-- ============================================================
-- §1. ПЕРЕИНДЕКСАЦИЯ: ЧЁТНЫЕ r ↔ УДВОЕНИЕ
-- ============================================================

/-- Множества: чётные точки `(ap/b, cp/b]` ↔ удвоенные точки `(ap/2b, cp/2b]`. -/
lemma even_Icc_eq (p b a c : ℕ) (hb : 0 < b) :
    (Finset.Icc (a * p / b + 1) (c * p / b)).filter (fun r => 2 ∣ r)
      = (Finset.Icc (a * p / (2 * b) + 1) (c * p / (2 * b))).image (fun s => 2 * s) := by
  have h0 : 0 < 2 * b := by positivity
  ext r
  constructor
  · intro hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hrlo, hrhi⟩, s, hs⟩ := hr
    rw [hs] at hrlo hrhi
    refine Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hs.symm⟩
    · have h1 : a * p / b < 2 * s := by omega
      have h2 : a * p < (2 * s) * b := (Nat.div_lt_iff_lt_mul hb).mp h1
      have hmul : (2 * s) * b = s * (2 * b) := by ring
      rw [hmul] at h2
      have h3 : a * p / (2 * b) < s := (Nat.div_lt_iff_lt_mul h0).mpr h2
      omega
    · have h2 : (2 * s) * b ≤ c * p := (Nat.le_div_iff_mul_le hb).mp hrhi
      have hmul : (2 * s) * b = s * (2 * b) := by ring
      rw [hmul] at h2
      exact (Nat.le_div_iff_mul_le h0).mpr h2
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨s, hsI, hs⟩ := hr
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hslo : a * p / (2 * b) + 1 ≤ s := (Finset.mem_Icc.mp hsI).1
    have hshi : s ≤ c * p / (2 * b) := (Finset.mem_Icc.mp hsI).2
    refine ⟨⟨?_, ?_⟩, s, hs.symm⟩
    · rw [← hs]
      have h3 : a * p / (2 * b) < s := by omega
      have h4 : a * p < s * (2 * b) := (Nat.div_lt_iff_lt_mul h0).mp h3
      have hmul : s * (2 * b) = (2 * s) * b := by ring
      rw [hmul] at h4
      have h5 : a * p / b < 2 * s := (Nat.div_lt_iff_lt_mul hb).mpr h4
      omega
    · rw [← hs]
      have h3 : s * (2 * b) ≤ c * p := (Nat.le_div_iff_mul_le h0).mp hshi
      have hmul : s * (2 * b) = (2 * s) * b := by ring
      rw [hmul] at h3
      exact (Nat.le_div_iff_mul_le hb).mpr h3

/-- Сумма χ по чётным точкам `(ap/b, cp/b]` = `χ(2)·S(a/2, c/2)`. -/
lemma sum_even_Icc (p b a c : ℕ) [Fact p.Prime] (hb : 0 < b) :
    (∑ r ∈ (Finset.Icc (a * p / b + 1) (c * p / b)).filter (fun r => 2 ∣ r), chi p r)
      = chi p 2 *
          ∑ s ∈ Finset.Icc (a * p / (2 * b) + 1) (c * p / (2 * b)), chi p s := by
  have hinj : Set.InjOn (fun s => 2 * s) ↑(Finset.Icc (a * p / (2 * b) + 1)
      (c * p / (2 * b))) := by
    intro x _ y _ h
    have h' : 2 * x = 2 * y := h
    omega
  rw [even_Icc_eq p b a c hb, Finset.sum_image hinj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact chi_two_mul p s

-- ============================================================
-- §2. ПЕРЕИНДЕКСАЦИЯ: НЕЧЁТНЫЕ r = p − 2s ↔ ОТРАЖЕНИЕ
-- ============================================================

/-- Множества: нечётные точки `(ap/b, cp/b]` ↔ образ отражения `s ↦ p−2s`. -/
lemma odd_Icc_eq (p b a c : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpb : ¬ p ∣ b)
    (hb : 0 < b) (ha : 2 ∣ a) (hc : 2 ∣ c) (hac : a < c) (hcb : c < b)
    (hp4 : p % 4 = 3) :
    (Finset.Icc (a * p / b + 1) (c * p / b)).filter (fun r => ¬ 2 ∣ r)
      = (Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b))).image
          (fun s => p - 2 * s) := by
  have h0 : 0 < 2 * b := by positivity
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three hp4
  have hpb2 : ¬ p ∣ 2 * b := not_dvd_two_mul p b hp2 hpb
  have hcop : (2 * b).Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpb2).symm
  have hnd_c : ¬ (2 * b) ∣ (b - c) * p := by
    intro hd
    have hd2 : (2 * b) ∣ b - c := hcop.dvd_of_dvd_mul_right hd
    have hpos : 0 < b - c := by omega
    have hle := Nat.le_of_dvd hpos hd2
    omega
  have hnd_a : ¬ (2 * b) ∣ (b - a) * p := by
    intro hd
    have hd2 : (2 * b) ∣ b - a := hcop.dvd_of_dvd_mul_right hd
    have hpos : 0 < b - a := by omega
    have hle := Nat.le_of_dvd hpos hd2
    omega
  ext r
  constructor
  · intro hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hrlo, hrhi⟩, hodd⟩ := hr
    have hrp : r < p := by
      have hcp : c * p / b < p := by
        rw [Nat.div_lt_iff_lt_mul hb]
        calc c * p < b * p := Nat.mul_lt_mul_of_pos_right hcb (Fact.out : p.Prime).pos
          _ = p * b := by ring
      omega
    have hrmod : r % 2 = 1 := mod_two_of_not_dvd hodd
    obtain ⟨s, hs⟩ := two_dvd_sub_of_odd hpodd hrmod (le_of_lt hrp)
    have hsval : p - 2 * s = r := by omega
    refine Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsval⟩
    · -- (b−c)·p/(2b) + 1 ≤ s
      have hrb : r * b ≤ c * p := (Nat.le_div_iff_mul_le hb).mp hrhi
      have hge : (b - c) * p ≤ s * (2 * b) := by
        have h1 : b * (p - r) = s * (2 * b) := by rw [hs]; ring
        have hbr : b * r ≤ c * p := by
          rw [mul_comm b r]
          exact hrb
        calc (b - c) * p = b * p - c * p := by rw [Nat.sub_mul]
          _ ≤ b * p - b * r := by omega
          _ = b * (p - r) := (Nat.mul_sub b p r).symm
          _ = s * (2 * b) := h1
      have hlt : (b - c) * p < s * (2 * b) := by
        rcases lt_or_eq_of_le hge with h | h
        · exact h
        · exfalso
          exact hnd_c ⟨s, by rw [h]; ring⟩
      have h4 := (Nat.div_lt_iff_lt_mul h0).mpr hlt
      omega
    · -- s ≤ (b−a)·p/(2b)
      have har : a * p < r * b := by
        have : a * p / b < r := by omega
        exact (Nat.div_lt_iff_lt_mul hb).mp this
      have hle' : b * (p - r) ≤ (b - a) * p := by
        rw [Nat.mul_sub, Nat.sub_mul]
        have har' : a * p < b * r := by
          rwa [mul_comm r b] at har
        omega
      have hs2 : s * (2 * b) = b * (p - r) := by rw [hs]; ring
      exact (Nat.le_div_iff_mul_le h0).mpr (by rw [hs2]; exact hle')
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨s, hsI, hs⟩ := hr
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hslo : (b - c) * p / (2 * b) + 1 ≤ s := (Finset.mem_Icc.mp hsI).1
    have hshi : s ≤ (b - a) * p / (2 * b) := (Finset.mem_Icc.mp hsI).2
    have hs2p : 2 * s ≤ p := two_mul_le_of_mem p b a hb hshi
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- a·p/b + 1 ≤ r = p − 2s
      rw [← hs]
      have hab : a * p ≤ b * p :=
        Nat.mul_le_mul_right p (le_of_lt (lt_trans hac hcb))
      have hcommO : s * (2 * b) = b * (2 * s) := by ring
      have hb2s : b * (2 * s) ≤ b * p := Nat.mul_le_mul_left b hs2p
      have hge' : s * (2 * b) ≤ (b - a) * p := (Nat.le_div_iff_mul_le h0).mp hshi
      have hge : a * p ≤ b * (p - 2 * s) := by
        have h1 : b * (p - 2 * s) = b * p - s * (2 * b) := by
          rw [Nat.mul_sub b p (2 * s), show b * (2 * s) = s * (2 * b) by ring]
        rw [h1]
        rw [show (b - a) * p = b * p - a * p from Nat.sub_mul b a p] at hge'
        omega
      have hgt : a * p < b * (p - 2 * s) := by
        rcases lt_or_eq_of_le hge with h | h
        · exact h
        · exfalso
          have hdvd : (2 * b) ∣ (b - a) * p := by
            refine ⟨s, ?_⟩
            have hsub : (b - a) * p = b * p - a * p := Nat.sub_mul b a p
            have h1 : b * (p - 2 * s) = b * p - b * (2 * s) := Nat.mul_sub b p (2 * s)
            have hcomm : s * (2 * b) = b * (2 * s) := by ring
            have hcomm2 : (2 * b) * s = s * (2 * b) := by ring
            omega
          exact hnd_a hdvd
      have h5 : a * p / b < p - 2 * s :=
        (Nat.div_lt_iff_lt_mul hb).mpr (by
          rw [mul_comm b (p - 2 * s)] at hgt
          exact hgt)
      omega
    · -- r = p − 2s ≤ c·p/b
      rw [← hs]
      have hgt2 : (b - c) * p < s * (2 * b) := by
        have h := (Nat.div_lt_iff_lt_mul h0).mp (by omega : (b - c) * p / (2 * b) < s)
        exact h
      have hle' : b * (p - 2 * s) ≤ c * p := by
        have hsub : (b - c) * p = b * p - c * p := Nat.sub_mul b c p
        have h1 : b * (p - 2 * s) = b * p - b * (2 * s) := Nat.mul_sub b p (2 * s)
        have hcomm : s * (2 * b) = b * (2 * s) := by ring
        omega
      have h6 : (p - 2 * s) * b ≤ c * p := by
        rw [mul_comm (p - 2 * s) b]
        exact hle'
      exact (Nat.le_div_iff_mul_le hb).mpr h6
    · -- ¬ 2 ∣ r
      rw [← hs]
      exact not_two_dvd_odd_sub hpodd hs2p

/-- Сумма χ по нечётным точкам `(ap/b, cp/b]` = `−χ(2)·S'`, где `S'` — сумма по
    образу отражения; знак — из `χ(p−2s) = −χ(2)χ(s)`. -/
lemma sum_odd_Icc (p b a c : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpb : ¬ p ∣ b)
    (hb : 0 < b) (ha : 2 ∣ a) (hc : 2 ∣ c) (hac : a < c) (hcb : c < b)
    (hp4 : p % 4 = 3) :
    (∑ r ∈ (Finset.Icc (a * p / b + 1) (c * p / b)).filter (fun r => ¬ 2 ∣ r), chi p r)
      = -(chi p 2 *
          ∑ s ∈ Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b)), chi p s) := by
  have hinj : Set.InjOn (fun s => p - 2 * s)
      ↑(Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b))) := by
    intro x hx y hy h
    have hxI : x ∈ Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b)) :=
      Finset.mem_coe.mp hx
    have hyI : y ∈ Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b)) :=
      Finset.mem_coe.mp hy
    have hx2 : 2 * x ≤ p := two_mul_le_of_mem p b a hb (Finset.mem_Icc.mp hxI).2
    have hy2 : 2 * y ≤ p := two_mul_le_of_mem p b a hb (Finset.mem_Icc.mp hyI).2
    have h' : p - 2 * x = p - 2 * y := h
    omega
  rw [odd_Icc_eq p b a c hp2 hpb hb ha hc hac hcb hp4, Finset.sum_image hinj]
  calc ∑ s ∈ Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b)),
          chi p (p - 2 * s)
      = ∑ s ∈ Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b)),
          -(chi p 2 * chi p s) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hs' : s ≤ (b - a) * p / (2 * b) := (Finset.mem_Icc.mp hs).2
        exact chi_compl_two_mul p hp2 hp4 (two_mul_le_of_mem p b a hb hs')
    _ = -(chi p 2 *
          ∑ s ∈ Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b)),
            chi p s) := by
        rw [Finset.sum_neg_distrib, Finset.mul_sum]

-- ============================================================
-- §3. MOVE-ЛЕММА
-- ============================================================

/-- **MOVE-лемма** (новая, элементарная). Для простого `p ≡ 3 (mod 4)`, чётных `b, a, c`
    (`a < c < b`, `p ∤ b`):
    `Σ_{ap/b < r ≤ cp/b} χ(r) = χ(2)·[ Σ_{ap/2b < s ≤ cp/2b} χ(s)
      − Σ_{(b−a)p/2b < ... } ... ]`,
    точнее `S(a,c) = χ(2)·(S(a/2, c/2) − S((b−c)/2, (b−a)/2))`. -/
theorem move (p b a c : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpb : ¬ p ∣ b)
    (hb : 0 < b) (hb2 : 2 ∣ b) (ha : 2 ∣ a) (hc : 2 ∣ c)
    (hac : a < c) (hcb : c < b) (hp4 : p % 4 = 3) :
    gamma p b c - gamma p b a
      = chi p 2 * ((gamma p b (c / 2) - gamma p b (a / 2))
          - (gamma p b ((b - a) / 2) - gamma p b ((b - c) / 2))) := by
  have hle : a * p / b ≤ c * p / b :=
    Nat.div_le_div_right (Nat.mul_le_mul_right p (le_of_lt hac))
  have hsumI : gamma p b c - gamma p b a
      = ∑ r ∈ Finset.Icc (a * p / b + 1) (c * p / b), chi p r :=
    (sum_Icc_sub (chi p) hle).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc (a * p / b + 1) (c * p / b)) (p := fun r => 2 ∣ r) (f := chi p)
  rw [hsumI, ← hsplit, sum_even_Icc p b a c hb,
    sum_odd_Icc p b a c hp2 hpb hb ha hc hac hcb hp4]
  have hbc2 : 2 ∣ b - c := by omega
  have hba2 : 2 ∣ b - a := by omega
  have e1 : (∑ s ∈ Finset.Icc (a * p / (2 * b) + 1) (c * p / (2 * b)), chi p s)
      = gamma p b (c / 2) - gamma p b (a / 2) := by
    have hfa := div_two_mul_eq p b a ha
    have hfc := div_two_mul_eq p b c hc
    rw [hfa, hfc]
    have hle2 : a / 2 * p / b ≤ c / 2 * p / b :=
      Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.div_le_div_right (le_of_lt hac)))
    exact sum_Icc_sub (chi p) hle2
  have e2 : (∑ s ∈ Finset.Icc ((b - c) * p / (2 * b) + 1) ((b - a) * p / (2 * b)), chi p s)
      = gamma p b ((b - a) / 2) - gamma p b ((b - c) / 2) := by
    have hfbc := div_two_mul_eq p b (b - c) hbc2
    have hfba := div_two_mul_eq p b (b - a) hba2
    rw [hfbc, hfba]
    have hle3 : (b - c) / 2 * p / b ≤ (b - a) / 2 * p / b :=
      Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.div_le_div_right (by omega)))
    exact sum_Icc_sub (chi p) hle3
  rw [e1, e2]
  ring

-- ============================================================
-- §4. b = 8: P2 И δ-ТОЖДЕСТВА
-- ============================================================

/-- **P2 (3 mod 8)**: `γ_{8,2} = 0`. -/
theorem gamma8_two_eq_zero (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    gamma p 8 2 = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 8 := by norm_num
  have hb2 : 2 ∣ 8 := by norm_num
  have hpb : ¬ p ∣ 8 := not_dvd_eight p
  have hc2 : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have d0 : delta p 8 0 = gamma p 8 1 - gamma p 8 0 :=
    delta_eq_gamma_diff p 8 0 hb hpb (by norm_num)
  have d1 : delta p 8 1 = gamma p 8 2 - gamma p 8 1 :=
    delta_eq_gamma_diff p 8 1 hb hpb (by norm_num)
  have d2 : delta p 8 2 = gamma p 8 3 - gamma p 8 2 :=
    delta_eq_gamma_diff p 8 2 hb hpb (by norm_num)
  have d3 : delta p 8 3 = gamma p 8 4 - gamma p 8 3 :=
    delta_eq_gamma_diff p 8 3 hb hpb (by norm_num)
  have g0 : gamma p 8 0 = 0 := gamma_zero p 8
  have mv24 := move p 8 2 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  have e24 : gamma p 8 4 - gamma p 8 2 = delta p 8 3 + delta p 8 2 := by
    have : gamma p 8 4 - gamma p 8 2
        = (gamma p 8 4 - gamma p 8 3) + (gamma p 8 3 - gamma p 8 2) := by ring
    rw [this, ← d3, ← d2]
  rw [e24, ← d1, ← d2, hc2] at mv24
  have mv02 := move p 8 0 2 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  rw [← d0, ← d3, g0, sub_zero, hc2] at mv02
  have e2 : delta p 8 0 + delta p 8 1 = gamma p 8 2 := by
    rw [d0, d1, g0]
    ring
  linarith

/-- b=8, 3 mod 8: `δ_0 = −δ_1` (следствие MOVE-леммы). -/
theorem delta8_zero_eq_neg_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    delta p 8 0 = - delta p 8 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 8 := by norm_num
  have hb2 : 2 ∣ 8 := by norm_num
  have hpb : ¬ p ∣ 8 := not_dvd_eight p
  have hc2 : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have d0 : delta p 8 0 = gamma p 8 1 - gamma p 8 0 :=
    delta_eq_gamma_diff p 8 0 hb hpb (by norm_num)
  have d1 : delta p 8 1 = gamma p 8 2 - gamma p 8 1 :=
    delta_eq_gamma_diff p 8 1 hb hpb (by norm_num)
  have d2 : delta p 8 2 = gamma p 8 3 - gamma p 8 2 :=
    delta_eq_gamma_diff p 8 2 hb hpb (by norm_num)
  have d3 : delta p 8 3 = gamma p 8 4 - gamma p 8 3 :=
    delta_eq_gamma_diff p 8 3 hb hpb (by norm_num)
  have g0 : gamma p 8 0 = 0 := gamma_zero p 8
  have mv24 := move p 8 2 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  have e24 : gamma p 8 4 - gamma p 8 2 = delta p 8 3 + delta p 8 2 := by
    have : gamma p 8 4 - gamma p 8 2
        = (gamma p 8 4 - gamma p 8 3) + (gamma p 8 3 - gamma p 8 2) := by ring
    rw [this, ← d3, ← d2]
  rw [e24, ← d1, ← d2, hc2] at mv24
  have mv02 := move p 8 0 2 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  rw [← d0, ← d3, g0, sub_zero, hc2] at mv02
  have e2 : delta p 8 0 + delta p 8 1 = gamma p 8 2 := by
    rw [d0, d1, g0]
    ring
  linarith

/-- b=8, 7 mod 8: `δ_2 = δ_1`. -/
theorem delta8_two_eq_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    delta p 8 2 = delta p 8 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 8 := by norm_num
  have hb2 : 2 ∣ 8 := by norm_num
  have hpb : ¬ p ∣ 8 := not_dvd_eight p
  have hc2 : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have d0 : delta p 8 0 = gamma p 8 1 - gamma p 8 0 :=
    delta_eq_gamma_diff p 8 0 hb hpb (by norm_num)
  have d1 : delta p 8 1 = gamma p 8 2 - gamma p 8 1 :=
    delta_eq_gamma_diff p 8 1 hb hpb (by norm_num)
  have d2 : delta p 8 2 = gamma p 8 3 - gamma p 8 2 :=
    delta_eq_gamma_diff p 8 2 hb hpb (by norm_num)
  have d3 : delta p 8 3 = gamma p 8 4 - gamma p 8 3 :=
    delta_eq_gamma_diff p 8 3 hb hpb (by norm_num)
  have g0 : gamma p 8 0 = 0 := gamma_zero p 8
  have mv24 := move p 8 2 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  have e24 : gamma p 8 4 - gamma p 8 2 = delta p 8 3 + delta p 8 2 := by
    have : gamma p 8 4 - gamma p 8 2
        = (gamma p 8 4 - gamma p 8 3) + (gamma p 8 3 - gamma p 8 2) := by ring
    rw [this, ← d3, ← d2]
  rw [e24, ← d1, ← d2, hc2] at mv24
  have mv02 := move p 8 0 2 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  rw [← d0, ← d3, g0, sub_zero, hc2] at mv02
  have e2 : delta p 8 0 + delta p 8 1 = gamma p 8 2 := by
    rw [d0, d1, g0]
    ring
  linarith

/-- b=8, все `p ≡ 3 (mod 4)`: `δ_3 = −δ_1` (⟺ `γ_1 + γ_3 = γ_2 + γ_4`). -/
theorem delta8_three_eq_neg_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    delta p 8 3 = - delta p 8 1 := by
  have hp4 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hb : 0 < 8 := by norm_num
  have hb2 : 2 ∣ 8 := by norm_num
  have hpb : ¬ p ∣ 8 := not_dvd_eight p
  have d1 : delta p 8 1 = gamma p 8 2 - gamma p 8 1 :=
    delta_eq_gamma_diff p 8 1 hb hpb (by norm_num)
  have d2 : delta p 8 2 = gamma p 8 3 - gamma p 8 2 :=
    delta_eq_gamma_diff p 8 2 hb hpb (by norm_num)
  have d3 : delta p 8 3 = gamma p 8 4 - gamma p 8 3 :=
    delta_eq_gamma_diff p 8 3 hb hpb (by norm_num)
  have hmod : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases hmod with hp8 | hp8
  · have hc2 : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
    have mv24 := move p 8 2 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hp4
    have e24 : gamma p 8 4 - gamma p 8 2 = delta p 8 3 + delta p 8 2 := by
      have : gamma p 8 4 - gamma p 8 2
          = (gamma p 8 4 - gamma p 8 3) + (gamma p 8 3 - gamma p 8 2) := by ring
      rw [this, ← d3, ← d2]
    rw [e24, ← d1, ← d2, hc2] at mv24
    linarith
  · have hc2 : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
    have d0 : delta p 8 0 = gamma p 8 1 - gamma p 8 0 :=
      delta_eq_gamma_diff p 8 0 hb hpb (by norm_num)
    have g0 : gamma p 8 0 = 0 := gamma_zero p 8
    have mv02 := move p 8 0 2 hp2 hpb hb hb2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hp4
    rw [← d0, ← d3, g0, sub_zero, hc2] at mv02
    have e2 : delta p 8 0 + delta p 8 1 = gamma p 8 2 := by
      rw [d0, d1, g0]
      ring
    linarith

/-- b=8: `γ_1 + γ_3 = γ_2 + γ_4` (следствие `δ_3 = −δ_1`). -/
theorem gamma8_one_add_three_eq_two_add_four (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    gamma p 8 1 + gamma p 8 3 = gamma p 8 2 + gamma p 8 4 := by
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 8 := by norm_num
  have hpb : ¬ p ∣ 8 := not_dvd_eight p
  have d1 : delta p 8 1 = gamma p 8 2 - gamma p 8 1 :=
    delta_eq_gamma_diff p 8 1 hb hpb (by norm_num)
  have d2 : delta p 8 2 = gamma p 8 3 - gamma p 8 2 :=
    delta_eq_gamma_diff p 8 2 hb hpb (by norm_num)
  have d3 : delta p 8 3 = gamma p 8 4 - gamma p 8 3 :=
    delta_eq_gamma_diff p 8 3 hb hpb (by norm_num)
  have h := delta8_three_eq_neg_one p
  linarith

theorem gamma8_two_eq_h1 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) (hp7 : 7 ≤ p) :
    (gamma p 8 2 : ℚ) = OctalClose.h1 p := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 8 := by norm_num
  have hb2 : 2 ∣ 8 := by norm_num
  have hpb : ¬ p ∣ 8 := not_dvd_eight p
  have hc2 : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have d0 : delta p 8 0 = gamma p 8 1 - gamma p 8 0 :=
    delta_eq_gamma_diff p 8 0 hb hpb (by norm_num)
  have d1 : delta p 8 1 = gamma p 8 2 - gamma p 8 1 :=
    delta_eq_gamma_diff p 8 1 hb hpb (by norm_num)
  have d2 : delta p 8 2 = gamma p 8 3 - gamma p 8 2 :=
    delta_eq_gamma_diff p 8 2 hb hpb (by norm_num)
  have d3 : delta p 8 3 = gamma p 8 4 - gamma p 8 3 :=
    delta_eq_gamma_diff p 8 3 hb hpb (by norm_num)
  have g0 : gamma p 8 0 = 0 := gamma_zero p 8
  have mv24 := move p 8 2 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  have e24 : gamma p 8 4 - gamma p 8 2 = delta p 8 3 + delta p 8 2 := by
    have : gamma p 8 4 - gamma p 8 2
        = (gamma p 8 4 - gamma p 8 3) + (gamma p 8 3 - gamma p 8 2) := by ring
    rw [this, ← d3, ← d2]
  rw [e24, ← d1, ← d2, hc2] at mv24
  have mv02 := move p 8 0 2 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  rw [← d0, ← d3, g0, sub_zero, hc2] at mv02
  have e2 : delta p 8 0 + delta p 8 1 = gamma p 8 2 := by
    rw [d0, d1, g0]
    ring
  have mv04 := move p 8 0 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  have e : gamma p 8 4 - gamma p 8 2 = delta p 8 3 + delta p 8 2 := by
    have : gamma p 8 4 - gamma p 8 2
        = (gamma p 8 4 - gamma p 8 3) + (gamma p 8 3 - gamma p 8 2) := by ring
    rw [this, ← d3, ← d2]
  rw [g0, sub_zero, e, hc2] at mv04
  have h24 : gamma p 8 2 = gamma p 8 4 := by linarith
  rw [h24]
  exact OctalQuarter.gamma_eight_four_7mod8 p hp8 hp7

-- ============================================================
-- §5. b = 10: δ-ТОЖДЕСТВА (3 mod 8 и 7 mod 8)
-- ============================================================

/-- b=10, 3 mod 8: `δ_2 = −δ_1` (⟺ `γ_{10,3} = γ_{10,1}`, 1-й h₂-нуль Th.1/Th.2). -/
theorem delta10_two_eq_neg_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    delta p 10 2 = - delta p 10 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 10 := by norm_num
  have hb2 : 2 ∣ 10 := by norm_num
  have hpb : ¬ p ∣ 10 := not_dvd_ten p
  have hc2 : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have d1 : delta p 10 1 = gamma p 10 2 - gamma p 10 1 :=
    delta_eq_gamma_diff p 10 1 hb hpb (by norm_num)
  have d2 : delta p 10 2 = gamma p 10 3 - gamma p 10 2 :=
    delta_eq_gamma_diff p 10 2 hb hpb (by norm_num)
  have d3 : delta p 10 3 = gamma p 10 4 - gamma p 10 3 :=
    delta_eq_gamma_diff p 10 3 hb hpb (by norm_num)
  have mv := move p 10 2 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  have e : gamma p 10 4 - gamma p 10 2 = delta p 10 3 + delta p 10 2 := by
    have : gamma p 10 4 - gamma p 10 2
        = (gamma p 10 4 - gamma p 10 3) + (gamma p 10 3 - gamma p 10 2) := by ring
    rw [this, ← d3, ← d2]
  rw [e, ← d1, ← d3, hc2] at mv
  linarith

/-- b=10, 3 mod 8: `δ_4 = 2δ_0 + δ_1` (⟺ `γ_1 + γ_2 + γ_4 = γ_5`). -/
theorem delta10_four_eq (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    delta p 10 4 = 2 * delta p 10 0 + delta p 10 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 10 := by norm_num
  have hb2 : 2 ∣ 10 := by norm_num
  have hpb : ¬ p ∣ 10 := not_dvd_ten p
  have hc2 : chi p 2 = -1 := OctalQuarter.chi_two_eq_neg_one_of_mod8_three p hp8
  have d0 : delta p 10 0 = gamma p 10 1 - gamma p 10 0 :=
    delta_eq_gamma_diff p 10 0 hb hpb (by norm_num)
  have d1 : delta p 10 1 = gamma p 10 2 - gamma p 10 1 :=
    delta_eq_gamma_diff p 10 1 hb hpb (by norm_num)
  have d4 : delta p 10 4 = gamma p 10 5 - gamma p 10 4 :=
    delta_eq_gamma_diff p 10 4 hb hpb (by norm_num)
  have g0 : gamma p 10 0 = 0 := gamma_zero p 10
  have mv := move p 10 0 2 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  rw [← d0, ← d4, g0, sub_zero, hc2] at mv
  have e2 : delta p 10 0 + delta p 10 1 = gamma p 10 2 := by
    rw [d0, d1, g0]
    ring
  linarith

/-- b=10, 3 mod 8: `γ_{10,3} = γ_{10,1}`. -/
theorem gamma10_three_eq_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 3) :
    gamma p 10 3 = gamma p 10 1 := by
  have hb : 0 < 10 := by norm_num
  have hpb : ¬ p ∣ 10 := not_dvd_ten p
  have d1 : delta p 10 1 = gamma p 10 2 - gamma p 10 1 :=
    delta_eq_gamma_diff p 10 1 hb hpb (by norm_num)
  have d2 : delta p 10 2 = gamma p 10 3 - gamma p 10 2 :=
    delta_eq_gamma_diff p 10 2 hb hpb (by norm_num)
  have h := delta10_two_eq_neg_one p hp8
  linarith

/-- b=10, 7 mod 8: `δ_1 + δ_4 = 0`. -/
theorem delta10_one_add_four (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    delta p 10 1 + delta p 10 4 = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 10 := by norm_num
  have hb2 : 2 ∣ 10 := by norm_num
  have hpb : ¬ p ∣ 10 := not_dvd_ten p
  have hc2 : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have d0 : delta p 10 0 = gamma p 10 1 - gamma p 10 0 :=
    delta_eq_gamma_diff p 10 0 hb hpb (by norm_num)
  have d1 : delta p 10 1 = gamma p 10 2 - gamma p 10 1 :=
    delta_eq_gamma_diff p 10 1 hb hpb (by norm_num)
  have d4 : delta p 10 4 = gamma p 10 5 - gamma p 10 4 :=
    delta_eq_gamma_diff p 10 4 hb hpb (by norm_num)
  have g0 : gamma p 10 0 = 0 := gamma_zero p 10
  have mv := move p 10 0 2 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  rw [← d0, ← d4, g0, sub_zero, hc2] at mv
  have e2 : delta p 10 0 + delta p 10 1 = gamma p 10 2 := by
    rw [d0, d1, g0]
    ring
  linarith

/-- b=10, 7 mod 8: `δ_1 − δ_2 = 2δ_3`. -/
theorem delta10_one_sub_two (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp8 : p % 8 = 7) :
    delta p 10 1 - delta p 10 2 = 2 * delta p 10 3 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := Fact.out
  have hb : 0 < 10 := by norm_num
  have hb2 : 2 ∣ 10 := by norm_num
  have hpb : ¬ p ∣ 10 := not_dvd_ten p
  have hc2 : chi p 2 = 1 := OctalQuarter.chi_two_eq_one_of_mod8_seven p hp8
  have d1 : delta p 10 1 = gamma p 10 2 - gamma p 10 1 :=
    delta_eq_gamma_diff p 10 1 hb hpb (by norm_num)
  have d2 : delta p 10 2 = gamma p 10 3 - gamma p 10 2 :=
    delta_eq_gamma_diff p 10 2 hb hpb (by norm_num)
  have d3 : delta p 10 3 = gamma p 10 4 - gamma p 10 3 :=
    delta_eq_gamma_diff p 10 3 hb hpb (by norm_num)
  have mv := move p 10 2 4 hp2 hpb hb hb2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hp4
  have e : gamma p 10 4 - gamma p 10 2 = delta p 10 3 + delta p 10 2 := by
    have : gamma p 10 4 - gamma p 10 2
        = (gamma p 10 4 - gamma p 10 3) + (gamma p 10 3 - gamma p 10 2) := by ring
    rw [this, ← d3, ← d2]
  rw [e, ← d1, ← d3, hc2] at mv
  linarith

end OctalAdv2
