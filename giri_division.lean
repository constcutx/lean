import giri_freq
import giri_survey
import x_alt_hminus
import param_full_close

/-!
# giri_division.lean — GIRI1997-DIVISION: b-division vector (q = 2)

Формализация **q = 2-части** конструкции *b-division vector* К. Girstmair,
«Class number factors and distribution of residues»,
Abh. Math. Sem. Univ. Hamburg **67** (1997), 65–104 (DOI 10.1007/BF02940820)
(см. разбор `ath/docs/papers/REVIEW_HIRABAYASHI_SCHOOL.md`, §1, §3.2, §3.4).

Наша постановка: m = p — простое, p ≡ 3 (mod 4), G = (ℤ/p)^×,
H = QR ⊂ G — подгруппа индекса q = 2, классы C ∈ G/H: C₁ = H = QR, C₂ = N = NR;
R = {H} — представители G/(H·{±1}). Для b ≥ 2, p ∤ b:

* `S_C^(b) = Σ_{k∈C} [bk/p]` (`Sclass`, `SH`, `SN`) — «пол»-суммы Гирстмайра (m = p);
* `S^(b) = (1/q)·Σ_C S_C^(b)` = `Smean`; `T_C^(b) = S_C^(b) − S^(b)` (`TH`, `TN`) — компоненты
  b-division вектора; `T_{−C} = −T_C` (`TN_eq_neg_TH`);
* `B_χ = (1/p)·Σ_{k=1}^{p−1} χ_p(k)·k` (`BchiQ`) — обобщённое число Бернулли
  (в школе: `B_{χ_f}`; наш `BchiSum`); для p ≡ 3 (mod 4): `B_χ = −h(−p)` (`BchiQ_eq_neg_hMinus`).

## Результаты (все БЕЗУСЛОВНЫЕ; 0 sorry/axiom/admit/unsafe)

1. `girstmair1997_q2_floor` — ℤ-ядро леммы Гирстмайра 1997 через наш floor-twist
   (`twist_chi_mod`, `twist_floor` — порт из `octal_ultimate.lean`):
   `p·(S_H − S_N) = (b − χ_p(b))·Σ_k χ_p(k)·k`, т.е. `S_H − S_N = (b − χ_p(b))·B_χ`;
2. `girstmair1997_q2` — **лемма Гирстмайра 1997** в форме `(1/2)c_χ(b)B_{χ_f} = Σ_{C∈R}χ̄(C)T_C`
   (при m = p: c_χ(b) = b − χ(b)):  `T_H = (1/2)·(b − χ_p(b))·B_χ`;
3. `girstmair_lemma_pairing` — спаривание по обоим классам:
   `Σ_C χ̄₂(C)·T_C = T_H − T_N = (b − χ_p(b))·B_χ`;
4. `TH_eq_neg_h`, `TH_eq_neg_classNumber` — **следствие Майе/Дирихле** (B_χ = −h(−p)):
   `T_H = −(b − χ_p(b))·h(−p)/2` (численно: 3849 контролей; здесь — безусловно, через
   `ParamFullClose.main_theorem`);
5. `maillet_QR_sum_int` / `maillet_sum_QR` / `maillet_sum_QR_classNumber` — **Maillet-1×1**
   (b = p+1, так что [bk/p] = k):  `2·Σ_{QR} k = p·((p−1)/2 − h(−p))`,
   т.е. `Σ_{QR} k = p·((p−1)/2 − h)/2`;
6. витрины p = 7, 11, 19, 23 (числа классов через наши h-теоремы) + S1-контроль
   (b = 2: `−2·T_H = (2 − χ_p(2))·h`; отождествление с δ-эксцессом QR/NR —
   численно, REVIEW §3.4a).

Численная проверка (python, точные дроби, `probe_giri_div.py` перед Lean):
p < 400, p ≡ 3 (mod 4), b ∈ {2..30} ∪ {p+1}: лемма (2), следствие (4), Maillet (5),
S1-эксцесс — **2441 контроль, 0 расхождений** (ср. 3849 в REVIEW §3.4a).

Сборка (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . giri_division.lean
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

namespace GiriDivision

open GiriFreq

-- ============================================================
-- §0. МОСТЫ: range p ↔ Icc 1 (p−1), BchiSum ↔ dirichletSum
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

/-- **Мост B_χ**: `BchiSum p = dirichletSum p` (Σ по range с нулевым членом a = 0). -/
lemma BchiSum_eq_dirichletSum (p : ℕ) [Fact p.Prime] :
    BchiSum p = XAltHminus.dirichletSum p := by
  simp only [BchiSum, chi, XAltHminus.dirichletSum]
  exact sum_Icc_eq_sum_range_of_zero (fun a => legendreSym p (a : ℤ) * (a : ℤ)) p
    (Fact.out : p.Prime).pos (by simp)

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ (Girstmair 1997, m = p, q = 2)
-- ============================================================

/-- Класс C₁ = H = QR ⊂ (ℤ/p)^× (квадратичные вычеты, 1 ≤ k ≤ p−1). -/
def QR (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun k => chi p k = 1)

/-- Класс C₂ = N = NR ⊂ (ℤ/p)^× (невычеты). -/
def NR (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun k => chi p k = -1)

/-- **Класс-сумма Гирстмайра**: `S_C^(b) = Σ_{k∈C} [bk/p]` (m = p, целые части). -/
def Sclass (p b : ℕ) (C : Finset ℕ) : ℤ :=
  ∑ k ∈ C, ((b * k / p : ℕ) : ℤ)

/-- `S_H^(b)` — значение класс-суммы на H = QR. -/
def SH (p b : ℕ) [Fact p.Prime] : ℤ := Sclass p b (QR p)

/-- `S_N^(b)` — значение класс-суммы на N = NR. -/
def SN (p b : ℕ) [Fact p.Prime] : ℤ := Sclass p b (NR p)

/-- `S^(b) = (1/q)·Σ_C S_C^(b)`, q = 2 — «среднее» компонент (E^(b) статьи). -/
def Smean (p b : ℕ) [Fact p.Prime] : ℚ := ((SH p b : ℚ) + (SN p b : ℚ)) / 2

/-- `T_H^(b) = S_H^(b) − S^(b)` — компонента b-division вектора (R = {H}). -/
def TH (p b : ℕ) [Fact p.Prime] : ℚ := (SH p b : ℚ) - Smean p b

/-- `T_N^(b) = S_N^(b) − S^(b)` — компонента в классе N = −H. -/
def TN (p b : ℕ) [Fact p.Prime] : ℚ := (SN p b : ℚ) - Smean p b

/-- **Обобщённое число Бернулли** `B_χ = (1/p)·Σ_{k=1}^{p−1} χ_p(k)·k`
(для χ = χ_p; ср. школу: `B_{χ_f}`, и `p·B_χ = BchiSum p`). -/
def BchiQ (p : ℕ) [Fact p.Prime] : ℚ := (BchiSum p : ℚ) / (p : ℚ)

-- ============================================================
-- §2. СТРУКТУРА: РАЗБИЕНИЕ QR/NR И T_{−C} = −T_C
-- ============================================================

/-- Дополнение фильтра «χ = 1» в [1,p−1] — это NR (дихотомия Лежандра). -/
lemma filter_not_one_eq_NR (p : ℕ) [Fact p.Prime] :
    (Finset.Icc 1 (p - 1)).filter (fun k => ¬ (chi p k = 1)) = NR p := by
  unfold NR
  apply Finset.filter_congr
  intro k hk
  constructor
  · intro hne
    rcases chi_dichotomy_mem p (subset_rfl) k hk with h1 | hm1
    · exact absurd h1 hne
    · exact hm1
  · intro hm1 h1
    rw [h1] at hm1
    norm_num at hm1

/-- Разбиение: `Σ_{QR} f + Σ_{NR} f = Σ_{[1,p−1]} f`. -/
lemma sum_split_QR_NR (p : ℕ) [Fact p.Prime] (f : ℕ → ℤ) :
    (∑ k ∈ QR p, f k) + (∑ k ∈ NR p, f k) = ∑ k ∈ Finset.Icc 1 (p - 1), f k := by
  have h := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 (p - 1))
    (p := fun k : ℕ => chi p k = 1) (f := f)
  rw [filter_not_one_eq_NR p] at h
  exact h

/-- `S_H^(b) + S_N^(b) = Σ_{k=1}^{p−1} [bk/p]`. -/
lemma SH_add_SN (p b : ℕ) [Fact p.Prime] :
    SH p b + SN p b
      = ∑ k ∈ Finset.Icc 1 (p - 1), ((b * k / p : ℕ) : ℤ) := by
  unfold SH SN Sclass
  exact sum_split_QR_NR p (fun k => ((b * k / p : ℕ) : ℤ))

/-- `S_H^(b) − S_N^(b) = Σ_{k=1}^{p−1} χ_p(k)·[bk/p]` (χ-взвешенная сумма через разбиение). -/
lemma SH_sub_SN (p b : ℕ) [Fact p.Prime] :
    SH p b - SN p b
      = ∑ k ∈ Finset.Icc 1 (p - 1), chi p k * ((b * k / p : ℕ) : ℤ) := by
  have h1 : (∑ k ∈ QR p, chi p k * ((b * k / p : ℕ) : ℤ))
      = ∑ k ∈ QR p, ((b * k / p : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [(Finset.mem_filter.mp hk).2, one_mul]
  have h2 : (∑ k ∈ NR p, chi p k * ((b * k / p : ℕ) : ℤ))
      = -(∑ k ∈ NR p, ((b * k / p : ℕ) : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [(Finset.mem_filter.mp hk).2]
    ring
  have hsplit := sum_split_QR_NR p (fun k => chi p k * ((b * k / p : ℕ) : ℤ))
  rw [h1, h2] at hsplit
  unfold SH SN Sclass
  rw [← hsplit]
  ring

/-- `T_H = (S_H − S_N)/2` (q = 2). -/
lemma TH_eq (p b : ℕ) [Fact p.Prime] :
    TH p b = ((SH p b : ℚ) - (SN p b : ℚ)) / 2 := by
  unfold TH Smean
  ring

/-- **`T_{−C} = −T_C`** (Girstmair 1997): `T_N = −T_H`. -/
lemma TN_eq_neg_TH (p b : ℕ) [Fact p.Prime] : TN p b = -TH p b := by
  unfold TN TH Smean
  ring

/-- Сумма компонент вектора равна нулю: `T_H + T_N = 0`. -/
lemma T_sum_zero (p b : ℕ) [Fact p.Prime] : TH p b + TN p b = 0 := by
  rw [TN_eq_neg_TH, add_neg_cancel]

-- ============================================================
-- §3. ЯДРО: FLOOR-TWIST Σ χ(k)·[bk/p] = (b − χ(b))·B_χ
--     (порт `twist_chi_mod`/`twist_floor` из octal_ultimate.lean,
--      ср. `GiriSurvey.giri_core_p` — та же теорема в ℂ-форме)
-- ============================================================

/-- **Твист-сумма**: `Σ_k ((b·k) mod p)·χ(k) = χ(b)·Σ_k k·χ(k)`
(мультипликативность χ + биекция `k ↦ (b·k) mod p`). -/
lemma twist_chi_mod (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℤ) * chi p k)
      = chi p b * BchiSum p := by
  have hb0 : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hb0z : ((b : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_natCast]; exact hb0
  have hsq : chi p b ^ 2 = 1 := by
    unfold chi
    exact legendreSym.sq_one (p := p) (a := (b : ℤ)) hb0z
  have hmul : ∀ k : ℕ, chi p ((b * k) % p) = chi p b * chi p k := by
    intro k
    unfold chi
    have hz : ((((b * k) % p : ℕ) : ℤ) : ZMod p) = (((b : ℤ) * (k : ℤ) : ℤ) : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_mod]
      push_cast
      ring
    rw [XAltHminus.legendreSym_eq_of_zmod_eq p hz]
    exact legendreSym.mul (p := p) (b : ℤ) (k : ℤ)
  calc (∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℤ) * chi p k)
      = ∑ k ∈ Finset.Icc 1 (p - 1),
          (((b * k) % p : ℕ) : ℤ) * (chi p b * chi p ((b * k) % p)) := by
        apply Finset.sum_congr rfl
        intro k _
        have hpoint : chi p k = chi p b * chi p ((b * k) % p) := by
          calc chi p k = chi p b ^ 2 * chi p k := by rw [hsq, one_mul]
            _ = chi p b * (chi p b * chi p k) := by ring
            _ = chi p b * chi p ((b * k) % p) := by rw [hmul k]
        rw [hpoint]
    _ = chi p b * ∑ k ∈ Finset.Icc 1 (p - 1),
          (((b * k) % p : ℕ) : ℤ) * chi p ((b * k) % p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = chi p b * ∑ y ∈ Finset.Icc 1 (p - 1), (y : ℤ) * chi p y := by
        rw [GiriSurvey.sum_bij_phi p b hb (fun y : ℕ => (y : ℤ) * chi p y)]
    _ = chi p b * BchiSum p := by
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        ring

/-- **(ЯДРО, безусловно)** `p·Σ_{k=1}^{p−1} χ(k)·[bk/p] = (b − χ(b))·Σ_k χ(k)·k`:
`b·k = p·[bk/p] + (bk mod p)`, суммируем с χ, вторая сумма = χ(b)·B_χ. -/
lemma twist_floor (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    (p : ℤ) * (∑ k ∈ Finset.Icc 1 (p - 1), chi p k * ((b * k / p : ℕ) : ℤ))
      = ((b : ℤ) - chi p b) * BchiSum p := by
  have hdecomp : ∀ k : ℕ,
      ((b * k : ℕ) : ℤ) = (p : ℤ) * ((b * k / p : ℕ) : ℤ) + (((b * k % p : ℕ)) : ℤ) := by
    intro k
    have h := Nat.div_add_mod (b * k) p
    have hc : ((p * (b * k / p) + b * k % p : ℕ) : ℤ) = ((b * k : ℕ) : ℤ) := by rw [h]
    have hc' : (p : ℤ) * ((b * k / p : ℕ) : ℤ) + ((b * k % p : ℕ) : ℤ)
        = ((p * (b * k / p) + b * k % p : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul]
    exact (hc'.trans hc).symm
  calc (p : ℤ) * (∑ k ∈ Finset.Icc 1 (p - 1), chi p k * ((b * k / p : ℕ) : ℤ))
      = ∑ k ∈ Finset.Icc 1 (p - 1), chi p k * ((p : ℤ) * ((b * k / p : ℕ) : ℤ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = ∑ k ∈ Finset.Icc 1 (p - 1),
          chi p k * (((b * k : ℕ) : ℤ) - (((b * k % p : ℕ)) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hdecomp k]
        ring
    _ = (∑ k ∈ Finset.Icc 1 (p - 1), chi p k * ((b * k : ℕ) : ℤ))
          - ∑ k ∈ Finset.Icc 1 (p - 1), chi p k * (((b * k % p : ℕ)) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = (b : ℤ) * BchiSum p - chi p b * BchiSum p := by
        congr 1
        · calc (∑ k ∈ Finset.Icc 1 (p - 1), chi p k * ((b * k : ℕ) : ℤ))
              = ∑ k ∈ Finset.Icc 1 (p - 1), (b : ℤ) * (chi p k * (k : ℤ)) := by
                apply Finset.sum_congr rfl
                intro k _
                push_cast
                ring
            _ = (b : ℤ) * ∑ k ∈ Finset.Icc 1 (p - 1), chi p k * (k : ℤ) := by
                rw [Finset.mul_sum]
            _ = (b : ℤ) * BchiSum p := rfl
        · rw [show (∑ k ∈ Finset.Icc 1 (p - 1), chi p k * (((b * k % p : ℕ)) : ℤ))
              = ∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℤ) * chi p k from by
                apply Finset.sum_congr rfl
                intro k _
                ring,
              twist_chi_mod p b hb]
    _ = ((b : ℤ) - chi p b) * BchiSum p := by ring

-- ============================================================
-- §4. ЛЕММА ГИРСТМАЙРА 1997 (q = 2): T_H = (1/2)(b − χ(b))B_χ
-- ============================================================

/-- **Лемма Гирстмайра 1997, ℤ-ядро** (через наш floor-twist):
`p·(S_H − S_N) = (b − χ_p(b))·p·B_χ`, где `p·B_χ = BchiSum p = Σ_k χ(k)·k`. -/
theorem girstmair1997_q2_floor (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    (p : ℤ) * (SH p b - SN p b) = ((b : ℤ) - chi p b) * BchiSum p := by
  rw [SH_sub_SN]
  exact twist_floor p b hb

/-- **ЛЕММА ГИРСТМАЙРА 1997** (Abh. 67, лемма (17)–(20); q = 2, m = p):
`(1/2)·c_χ(b)·B_{χ_f} = Σ_{C∈R} χ̄(C)·T_C`, где R = {H}, c_χ(b) = b − χ(b):
`T_H = (1/2)·(b − χ_p(b))·B_χ`. -/
theorem girstmair1997_q2 (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    TH p b = (1 / 2) * ((b : ℚ) - (chi p b : ℚ)) * BchiQ p := by
  have hm := girstmair1997_q2_floor p b hb
  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hcast : (p : ℚ) * ((SH p b : ℚ) - (SN p b : ℚ))
      = ((b : ℚ) - (chi p b : ℚ)) * (BchiSum p : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hm
    push_cast at hz
    exact hz
  have hdiff : (SH p b : ℚ) - (SN p b : ℚ)
      = ((b : ℚ) - (chi p b : ℚ)) * (BchiSum p : ℚ) / (p : ℚ) := by
    have hcp : ((SH p b : ℚ) - (SN p b : ℚ)) * (p : ℚ)
        = ((b : ℚ) - (chi p b : ℚ)) * (BchiSum p : ℚ) := by
      rw [mul_comm]
      exact hcast
    rw [eq_div_iff hp0]
    exact hcp
  have hTH : TH p b = ((SH p b : ℚ) - (SN p b : ℚ)) / 2 := TH_eq p b
  rw [hTH, hdiff]
  unfold BchiQ
  ring

/-- **Спаривание с характером** (по обоим классам G/H):
`Σ_C χ̄₂(C)·T_C = T_H − T_N = (b − χ_p(b))·B_χ`
(χ̄₂(H) = 1, χ̄₂(N) = −1; ср. форму с R = {H} в `girstmair1997_q2`). -/
theorem girstmair_lemma_pairing (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    TH p b - TN p b = ((b : ℚ) - (chi p b : ℚ)) * BchiQ p := by
  rw [TN_eq_neg_TH, sub_neg_eq_add, ← two_mul, girstmair1997_q2 p b hb]
  ring

-- ============================================================
-- §5. СЛЕДСТВИЕ МАЙЕ/ДИРИХЛЕ: B_χ = −h(−p), T_H = −(b − χ(b))h/2
-- ============================================================

/-- **`B_χ = −h(−p)`** (p ≥ 5): `BchiQ p = −hMinus p = −(−Σ χ(k)k/p)`. -/
theorem BchiQ_eq_neg_hMinus (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    BchiQ p = -((ParamFinal.hMinus p : ℤ) : ℚ) := by
  obtain ⟨h, hh, hD⟩ := XAltHminus.a1_hminus_int p hp5
  have hPh : ParamFinal.hMinus p = h := by
    rw [← hh]
    rfl
  unfold BchiQ
  rw [BchiSum_eq_dirichletSum, hD, hPh]
  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

/-- **СЛЕДСТВИЕ (Дирихле/Майе)**: `T_H = −(b − χ_p(b))·h(−p)/2`
(ведь `B_χ = −h(−p)`); ср. REVIEW §3.4a (численно 3849 контролей). -/
theorem TH_eq_neg_h (p b : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hb : ¬ p ∣ b) :
    TH p b = -(((b : ℚ) - (chi p b : ℚ)) * ((ParamFinal.hMinus p : ℤ) : ℚ) / 2) := by
  rw [girstmair1997_q2 p b hb, BchiQ_eq_neg_hMinus p hp5]
  ring

/-- **СЛЕДСТВИЕ (число классов)**: `T_H = −(b − χ_p(b))·h(−p)/2`,
где `h(−p) = classNumber ℚ(√−p)` — БЕЗУСЛОВНО (через 🏆 `ParamFullClose.main_theorem`). -/
theorem TH_eq_neg_classNumber (p b : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) (hb : ¬ p ∣ b) :
    TH p b = -(((b : ℚ) - (chi p b : ℚ))
      * ((NumberField.classNumber (ParamGround.KP p) : ℤ) : ℚ) / 2) := by
  have hp5 : 5 ≤ p := by omega
  have hc : ((NumberField.classNumber (ParamGround.KP p) : ℤ) : ℚ)
      = ((ParamFinal.hMinus p : ℤ) : ℚ) := by
    rw [ParamFullClose.main_theorem p hp7]
  rw [hc]
  exact TH_eq_neg_h p b hp5 hb

/-- **S1-контроль (b = 2)**: `−2·T_H = (2 − χ_p(2))·h(−p)`.
При b = 2 величина `−2·T_H` совпадает с эксцессом QR/NR в первой половине
(«наш S1»; REVIEW §3.4a: δ = h при p ≡ 7 (mod 8), δ = 3h при p ≡ 3 (mod 8);
здесь доказано тождество для T_H, отождествление с δ проверено численно —
2441 контроль, 0 расхождений; формальный мост δ ↔ T_H — отдельная задача). -/
theorem S1_excess (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    -2 * TH p 2 = (2 - (chi p 2 : ℚ))
      * ((NumberField.classNumber (ParamGround.KP p) : ℤ) : ℚ) := by
  have hnp2 : ¬ p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    omega
  rw [TH_eq_neg_classNumber p 2 hp7 hnp2]
  ring

-- ============================================================
-- §6. MAILLET-1×1 (b = p + 1)
-- ============================================================

/-- χ_p(p+1) = χ_p(1) = 1. -/
lemma chi_succ_self (p : ℕ) [Fact p.Prime] : chi p (p + 1) = 1 := by
  have hz : (((p + 1 : ℕ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, Int.cast_one]
    rw [show (p + 1 : ℕ) = 1 + p by omega, Nat.cast_add, ZMod.natCast_self]
    simp
  calc chi p (p + 1) = legendreSym p (1 : ℤ) := XAltHminus.legendreSym_eq_of_zmod_eq p hz
    _ = 1 := legendreSym.at_one p

/-- `[(p+1)·k/p] = k` для `k < p` (Maillet-случай: b = m + 1). -/
lemma succ_mul_div_self (p k : ℕ) (hk : k < p) : (p + 1) * k / p = k := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have h : (p + 1) * k = k + k * p := by ring
  rw [h, Nat.add_mul_div_right k k hp0, Nat.div_eq_of_lt hk, zero_add]

/-- `S_H^(p+1) = Σ_{QR} k` — явное вычисление класс-суммы Maillet. -/
lemma SH_succ (p : ℕ) [Fact p.Prime] :
    SH p (p + 1) = ∑ k ∈ QR p, (k : ℤ) := by
  unfold SH Sclass
  apply Finset.sum_congr rfl
  intro k hk
  have hk2 : k ≤ p - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hklt : k < p := by
    have := (Fact.out : p.Prime).two_le
    omega
  rw [succ_mul_div_self p k hklt]

/-- `S_N^(p+1) = Σ_{NR} k`. -/
lemma SN_succ (p : ℕ) [Fact p.Prime] :
    SN p (p + 1) = ∑ k ∈ NR p, (k : ℤ) := by
  unfold SN Sclass
  apply Finset.sum_congr rfl
  intro k hk
  have hk2 : k ≤ p - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hklt : k < p := by
    have := (Fact.out : p.Prime).two_le
    omega
  rw [succ_mul_div_self p k hklt]

/-- `Σ_{k=1}^{p−1} k = p(p−1)/2` (в ℤ). -/
lemma sum_Icc_id_int (p : ℕ) (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ)) * 2 = (p : ℤ) * ((p - 1 : ℕ) : ℤ) := by
  have hset : (Finset.range p : Finset ℕ) = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext r
    constructor
    · intro hmem
      have hrp := Finset.mem_range.mp hmem
      by_cases hr : r = 0
      · subst r
        simp
      · simp [hr]
        omega
    · intro hmem
      rw [Finset.mem_range]
      rcases Finset.mem_insert.mp hmem with h0 | hicc
      · subst r
        omega
      · rw [Finset.mem_Icc] at hicc
        omega
  have h1 : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ)) = ∑ k ∈ Finset.range p, (k : ℤ) := by
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp
  rw [h1, ← Nat.cast_sum]
  have h2 : ((∑ k ∈ Finset.range p, k) * 2 : ℕ) = p * (p - 1) :=
    Finset.sum_range_id_mul_two p
  exact_mod_cast h2

/-- `Σ_{k=1}^{p−1} k = p·(p−1)/2` (чётная половина: p нечётно). -/
lemma sum_Icc_id_half (p : ℕ) (hpodd : p % 2 = 1) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ)) = (p : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) := by
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · rw [h0] at hpodd
      norm_num at hpodd
    · exact hpos
  have hS := sum_Icc_id_int p hp
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  have key : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ)) * 2
      = ((p : ℤ) * (((p - 1) / 2 : ℕ) : ℤ)) * 2 := by
    rw [hS]
    have hc : ((p - 1 : ℕ) : ℤ) = ((2 * ((p - 1) / 2) : ℕ) : ℤ) := by rw [h2m]
    rw [hc]
    push_cast
    ring
  exact mul_right_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) key

/-- `¬ p ∣ (p+1)`. -/
lemma not_dvd_succ_self (p : ℕ) [Fact p.Prime] : ¬ p ∣ p + 1 := by
  intro h
  have h1 : p ∣ 1 := by
    have hsub : (p + 1) - p = 1 := by omega
    have := Nat.dvd_sub h (dvd_refl p)
    rwa [hsub] at this
  have hle := Nat.le_of_dvd (by norm_num : 0 < 1) h1
  have := (Fact.out : p.Prime).two_le
  omega

/-- **MAILLET-1×1 (ℤ-форма)**: `2·S_H^(p+1) = p·((p−1)/2) − p·h(−p)`,
т.е. `2·Σ_{QR} k = p·((p−1)/2 − h(−p))` — без класс-числовых гипотез
(h — «дирихлево» hMinus; `SH_succ` даёт `S_H^(p+1) = Σ_{QR} k`). -/
theorem maillet_QR_sum_int (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpodd : p % 2 = 1) :
    2 * SH p (p + 1)
      = (p : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) - (p : ℤ) * ParamFinal.hMinus p := by
  have hpq : ¬ p ∣ p + 1 := not_dvd_succ_self p
  have hsum : SH p (p + 1) + SN p (p + 1) = (p : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) := by
    rw [SH_add_SN]
    rw [← sum_Icc_id_half p hpodd]
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < p := by
      have hk2 := (Finset.mem_Icc.mp hk).2
      have := (Fact.out : p.Prime).two_le
      omega
    rw [succ_mul_div_self p k hklt]
  have hdiff : SH p (p + 1) - SN p (p + 1)
      = -((p : ℤ) * ParamFinal.hMinus p) := by
    have hm := girstmair1997_q2_floor p (p + 1) hpq
    have hcast : ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) := by push_cast; ring
    rw [chi_succ_self p, hcast] at hm
    have hpz : (p : ℤ) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hSB : SH p (p + 1) - SN p (p + 1) = BchiSum p := mul_left_cancel₀ hpz hm
    obtain ⟨h, hh, hD⟩ := XAltHminus.a1_hminus_int p hp5
    have hPh : ParamFinal.hMinus p = h := by
      rw [← hh]
      rfl
    rw [hSB, BchiSum_eq_dirichletSum, hD, hPh]
    ring
  have h2 : 2 * SH p (p + 1)
      = (SH p (p + 1) + SN p (p + 1)) + (SH p (p + 1) - SN p (p + 1)) := by ring
  rw [h2, hsum, hdiff]
  ring

/-- **MAILLET-1×1 (ℚ-форма)**: `S_H^(p+1) = p·((p−1)/2 − h)/2`. -/
theorem maillet_QR_sum_rat (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpodd : p % 2 = 1) :
    (SH p (p + 1) : ℚ)
      = (p : ℚ) * ((((p - 1) / 2 : ℕ) : ℚ) - (ParamFinal.hMinus p : ℚ)) / 2 := by
  have h := maillet_QR_sum_int p hp5 hpodd
  have hcast : 2 * (SH p (p + 1) : ℚ)
      = (p : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) - (p : ℚ) * (ParamFinal.hMinus p : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hz
    exact hz
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)]
  linarith

/-- **MAILLET-1×1 (Σ_{QR} k)**: `2·Σ_{QR} k = p·((p−1)/2 − h(−p))`. -/
theorem maillet_sum_QR (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hpodd : p % 2 = 1) :
    2 * (∑ k ∈ QR p, (k : ℤ))
      = (p : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) - (p : ℤ) * ParamFinal.hMinus p := by
  rw [← SH_succ p]
  exact maillet_QR_sum_int p hp5 hpodd

/-- **MAILLET-1×1 (число классов)**: `2·Σ_{QR} k = p·((p−1)/2 − h(−p))`,
`h(−p) = classNumber ℚ(√−p)` — БЕЗУСЛОВНО (через 🏆 `ParamFullClose.main_theorem`). -/
theorem maillet_sum_QR_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp7 : 7 ≤ p) :
    2 * (∑ k ∈ QR p, (k : ℤ))
      = (p : ℤ) * (((p - 1) / 2 : ℕ) : ℤ)
        - (p : ℤ) * (NumberField.classNumber (ParamGround.KP p) : ℤ) := by
  have hp5 : 5 ≤ p := by omega
  have hpodd : p % 2 = 1 := Nat.odd_of_mod_four_eq_three (Fact.out : p % 4 = 3)
  have hc : (NumberField.classNumber (ParamGround.KP p) : ℤ) = ParamFinal.hMinus p :=
    ParamFullClose.main_theorem p hp7
  rw [maillet_sum_QR p hp5 hpodd, hc]

-- ============================================================
-- §7. ВИТРИНЫ: p = 7, 11, 19, 23 (числа классов — через наши теоремы)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩

-- значения χ_p(2) и h(−p)

/-- χ_7(2) = 1 (2 — вычет mod 7). -/
theorem chi_seven_two : chi 7 2 = 1 := by decide

/-- χ_11(2) = −1 (11 ≡ 3 mod 8). -/
theorem chi_eleven_two : chi 11 2 = -1 := by decide

/-- χ_19(2) = −1 (19 ≡ 3 mod 8). -/
theorem chi_nineteen_two : chi 19 2 = -1 := by decide

/-- χ_23(2) = 1 (23 ≡ 7 mod 8). -/
theorem chi_twentythree_two : chi 23 2 = 1 := by decide

/-- h(−7) = 1: dirichletSum 7 = −7. -/
theorem hMinus_seven : ParamFinal.hMinus 7 = 1 := by
  unfold ParamFinal.hMinus
  rw [show XAltHminus.dirichletSum 7 = -7 by decide]
  norm_num

/-- h(−11) = 1: dirichletSum 11 = −11. -/
theorem hMinus_eleven : ParamFinal.hMinus 11 = 1 := by
  unfold ParamFinal.hMinus
  rw [show XAltHminus.dirichletSum 11 = -11 by decide]
  norm_num

/-- h(−19) = 1: dirichletSum 19 = −19. -/
theorem hMinus_nineteen : ParamFinal.hMinus 19 = 1 := by
  unfold ParamFinal.hMinus
  rw [show XAltHminus.dirichletSum 19 = -19 by decide]
  norm_num

/-- h(−23) = 3: dirichletSum 23 = −69. -/
theorem hMinus_twentythree : ParamFinal.hMinus 23 = 3 := by
  unfold ParamFinal.hMinus
  rw [show XAltHminus.dirichletSum 23 = -69 by decide]
  norm_num

-- число классов = hMinus (через main_theorem)

/-- classNumber ℚ(√−7) = 1. -/
theorem classNumber_seven : (NumberField.classNumber (ParamGround.KP 7) : ℤ) = 1 := by
  have h : (NumberField.classNumber (ParamGround.KP 7) : ℤ) = ParamFinal.hMinus 7 :=
    ParamFullClose.main_theorem 7 (by norm_num)
  rw [h, hMinus_seven]

/-- classNumber ℚ(√−11) = 1. -/
theorem classNumber_eleven : (NumberField.classNumber (ParamGround.KP 11) : ℤ) = 1 := by
  have h : (NumberField.classNumber (ParamGround.KP 11) : ℤ) = ParamFinal.hMinus 11 :=
    ParamFullClose.main_theorem 11 (by norm_num)
  rw [h, hMinus_eleven]

/-- classNumber ℚ(√−19) = 1. -/
theorem classNumber_nineteen : (NumberField.classNumber (ParamGround.KP 19) : ℤ) = 1 := by
  have h : (NumberField.classNumber (ParamGround.KP 19) : ℤ) = ParamFinal.hMinus 19 :=
    ParamFullClose.main_theorem 19 (by norm_num)
  rw [h, hMinus_nineteen]

/-- classNumber ℚ(√−23) = 3. -/
theorem classNumber_twentythree : (NumberField.classNumber (ParamGround.KP 23) : ℤ) = 3 := by
  have h : (NumberField.classNumber (ParamGround.KP 23) : ℤ) = ParamFinal.hMinus 23 :=
    ParamFullClose.main_theorem 23 (by norm_num)
  rw [h, hMinus_twentythree]

-- T_H: следствие Майе при b = 2

/-- **p = 7, b = 2**: `T_H = −1/2` (= −(2−1)·1/2). -/
theorem TH_seven_two : TH 7 2 = -(1 / 2) := by
  rw [TH_eq_neg_classNumber 7 2 (by norm_num) (by norm_num : ¬ 7 ∣ 2),
    classNumber_seven, chi_seven_two]
  norm_num

/-- **p = 11, b = 2**: `T_H = −3/2` (= −(2−(−1))·1/2). -/
theorem TH_eleven_two : TH 11 2 = -(3 / 2) := by
  rw [TH_eq_neg_classNumber 11 2 (by norm_num) (by norm_num : ¬ 11 ∣ 2),
    classNumber_eleven, chi_eleven_two]
  norm_num

/-- **p = 19, b = 2**: `T_H = −3/2`. -/
theorem TH_nineteen_two : TH 19 2 = -(3 / 2) := by
  rw [TH_eq_neg_classNumber 19 2 (by norm_num) (by norm_num : ¬ 19 ∣ 2),
    classNumber_nineteen, chi_nineteen_two]
  norm_num

/-- **p = 23, b = 2**: `T_H = −3/2` (= −(2−1)·3/2). -/
theorem TH_twentythree_two : TH 23 2 = -(3 / 2) := by
  rw [TH_eq_neg_classNumber 23 2 (by norm_num) (by norm_num : ¬ 23 ∣ 2),
    classNumber_twentythree, chi_twentythree_two]
  norm_num

-- S1-контроль: δ = −2·T_H = (2−χ(2))h

/-- **S1, p = 7**: δ = −2T_H = 1 = h(−7). -/
theorem S1_seven : -2 * TH 7 2 = 1 := by
  rw [S1_excess 7 (by norm_num), classNumber_seven, chi_seven_two]
  norm_num

/-- **S1, p = 23**: δ = −2T_H = 3 = h(−23). -/
theorem S1_twentythree : -2 * TH 23 2 = 3 := by
  rw [S1_excess 23 (by norm_num), classNumber_twentythree, chi_twentythree_two]
  norm_num

-- Maillet-1×1 (b = p+1): 2·Σ_{QR} k = p·((p−1)/2 − h)

/-- **Maillet, p = 7**: 2·Σ_{QR} k = 14 = 7·(3 − 1). -/
theorem maillet_seven : 2 * (∑ k ∈ QR 7, (k : ℤ)) = 7 * 3 - 7 * 1 := by
  rw [maillet_sum_QR_classNumber 7 (by norm_num), classNumber_seven]
  norm_num

/-- **Maillet, p = 11**: 2·Σ_{QR} k = 44 = 11·(5 − 1). -/
theorem maillet_eleven : 2 * (∑ k ∈ QR 11, (k : ℤ)) = 11 * 5 - 11 * 1 := by
  rw [maillet_sum_QR_classNumber 11 (by norm_num), classNumber_eleven]
  norm_num

/-- **Maillet, p = 19**: 2·Σ_{QR} k = 152 = 19·(9 − 1). -/
theorem maillet_nineteen : 2 * (∑ k ∈ QR 19, (k : ℤ)) = 19 * 9 - 19 * 1 := by
  rw [maillet_sum_QR_classNumber 19 (by norm_num), classNumber_nineteen]
  norm_num

/-- **Maillet, p = 23**: 2·Σ_{QR} k = 184 = 23·(11 − 3). -/
theorem maillet_twentythree : 2 * (∑ k ∈ QR 23, (k : ℤ)) = 23 * 11 - 23 * 3 := by
  rw [maillet_sum_QR_classNumber 23 (by norm_num), classNumber_twentythree]
  norm_num

/-- Maillet-значение `Σ_{QR} k`: p = 7 → 7, 11 → 22, 19 → 76, 23 → 92 (ядро Lean). -/
theorem sum_QR_values :
    (∑ k ∈ QR 7, (k : ℤ)) = 7 ∧ (∑ k ∈ QR 11, (k : ℤ)) = 22 ∧
      (∑ k ∈ QR 19, (k : ℤ)) = 76 ∧ (∑ k ∈ QR 23, (k : ℤ)) = 92 := by
  decide

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms GiriDivision.girstmair1997_q2_floor
#print axioms GiriDivision.girstmair1997_q2
#print axioms GiriDivision.girstmair_lemma_pairing
#print axioms GiriDivision.TH_eq_neg_h
#print axioms GiriDivision.TH_eq_neg_classNumber
#print axioms GiriDivision.S1_excess
#print axioms GiriDivision.maillet_QR_sum_int
#print axioms GiriDivision.maillet_QR_sum_rat
#print axioms GiriDivision.maillet_sum_QR
#print axioms GiriDivision.maillet_sum_QR_classNumber
#print axioms GiriDivision.maillet_twentythree
#print axioms GiriDivision.sum_QR_values

end GiriDivision
