import giri_octal
import octal_close
import k2p_final
import giri_survey

/-!
# octal_ultimate.lean — OCTAL-ULTIMATE: БЕЗУСЛОВНОЕ замыкание взвешенных δ-профилей
Th.1/Th.2/Th.3 Girstmair (arXiv:2510.07873v4) через три числа классов
(namespace `OctalUltimate`; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

## ГЛАВНЫЙ РЕЗУЛЬТАТ (новое, безусловно)

Ключевое наблюдение: δ_{b,k} = Σ_{r ∈ I_k} χ(r) — знаковая сумма Лежандра по интервалу,
поэтому для **линейного** веса w_k = (b−1)−2k вся ВЗВЕШЕННАЯ сумма сворачивается
к полной сумме по r ∈ {1,…,p−1} с биекцией r ↦ b·r mod p — и вычисляется ЭЛЕМЕНТАРНО
(без интервальных сумм Берндта!):

    (p : ℤ) · Σ_{k<b} w_k·δ_{b,k} = −2·(b − χ_p(b))·S(p),   S(p) = Σ_{r=1}^{p−1} (r/p)·r,

ибо Σ_r χ(r)·⌊br/p⌋ = (b − χ(b))·S(p)/p (подстановка s = br mod p + мультипликативность χ).

Следствия (p ≡ 3 mod 4, b чётно; отражение δ_{b−1−k} = −δ_k делит сумму пополам):

* `half_sum_dirichlet`: Σ_{k<b/2}(b−1−2k)δ_{b,k} = (b − χ_p(b))·h₁, h₁ = −S(p)/p;
* `full_sum_dirichlet`: полная сумма = 2(b − χ_p(b))·h₁.

Это РОВНО «9h₁ / 11h₁ / 7h₁»-суммы из следствий Th.1/Th.2/Th.3 — теперь БЕЗУСЛОВНО
(профиль δₖ как гипотеза не нужен!):

* `sum9_ten_classNumber`  (ord_p(10) = (p−1)/2, χ(10)=1):  Σ_{k<5}(9−2k)δ_{10,k} = 9·h(−p);
* `sum11_ten_classNumber` (ord_p(10) = p−1,  χ(10)=−1):     то же = 11·h(−p)  (Th.2);
* `sum7_eight_classNumber` (ord_p(8) = (p−1)/2, χ(8)=1):    Σ_{k<4}(7−2k)δ_{8,k} = 7·h(−p) (Th.3);
* ℤ-версии с `ParamFinal.hMinus` (теорема `ParamFullClose.main_theorem`): `sum9_ten_hMinus` и т.д.

и БЕЗУСЛОВНАЯ форма Сатца 11 (сумма цифр полупериода):

* `satz11_ten_half`:  2·Σ_k k·n_{10,k} = 9T − 9·h(−p),  T = (p−1)/2, ord_p(10) = T;
* `satz11_ten_full`:  2·Σ_k k·n_{10,k} = 9T − 11·h(−p), ord_p(10) = p−1 (Th.2);
* `satz11_eight_half`: 2·Σ_k k·n_{8,k} = 7T − 7·h(−p),  ord_p(8) = T (Th.3).

Значения χ: `chi_eq_one_of_order_half` (ord = (p−1)/2 ⟹ b — квадрат ⟹ χ(b)=1),
`chi_eq_neg_one_of_order_full` (ord = p−1 ⟹ b — не квадрат ⟹ χ(b)=−1) — критерий Эйлера.

## ЧТО ИМЕННО ЗАКРЫТО (полный список, БЕЗУСЛОВНО)

1. `twist_chi_mod`:  Σ_k ((b·k) mod p)·χ(k) = χ(b)·S(p)  (биекция, переиндексация);
2. `twist_floor`:  p·Σ_k χ(k)·⌊bk/p⌋ = (b − χ(b))·S(p)  (ядро!);
3. `weighted_delta_eq`: полная взвешенная сумма по δ = сумма по r ∈ {1,…,p−1};
4. `delta_floor_master`: p·Σ_k w_kδ_k = −2(b−χ(b))·S(p);
5. `full_sum_dirichlet` / `half_sum_dirichlet` (ℚ, p ≡ 3 mod 4);
   явные формы b = 10 и b = 8: `half_ten_dirichlet`, `half_eight_dirichlet`
   (Σ = (b − χ(b))·h₁ без условий на порядок базы);
6. `sum9/sum11/sum7_*_classNumber` и `*_hMinus` — формы Th.1/Th.2/Th.3 с числами классов
   (h(−p) = classNumber ℚ(√−p) — через `ParamFullClose.main_theorem`);
7. `satz11_*` — сумма цифр полупериода (связка с `GiriOctal.two_mul_sum_ncount_ten/eight`);
8. Th.3-конвейер с h(−2p) = classNumber ℚ(√−2p) — через 🏆 `K2pFinal.main_theorem_K2p`:
   `h2K2`, `h2K2_eq_hMinus2P`, `sum7_th3_classNumber`, `th3_consequences_classNumber`
   (4(n₁−n₆) = h(−2p), n₀+n₁−n₆−n₇ = h(−p) — условно лишь на два значения δ₀, δ₁);
   комплементарность Th.2 `th2_even_complement` (n_k* = n_{9−k}) — БЕЗУСЛОВНО из
   структурного отражения;
9. Витрины: p = 7 (Th.2), 23 (Th.3 + h(−2p) = 4), 31 (Th.1), 67 (Th.1, ветвь 3 mod 8).

## ЧЕСТНЫЙ ОСТАТОК (Berndt-барьер)

ИНДИВИДУАЛЬНЫЕ δ_k (а не их линейные комбинации) требуют интервальных сумм Лежандра
Берндта [Berndt76, Th. 7.1/8.1]; наш элементарный bijection-трюк вычисляет только
ЛЮБУЮ ЛИНЕЙНУЮ комбинацию Σ_k f(k)δ_k с f аффинной и, более того, только через
полные суммы — полуинтервальные суммы γ_{b,k} = Σ_{r ≤ kp/b} χ(r) остаются вне
досягаемости. Формы «9h₁/11h₁/7h₁» и следствия Сатца 11 закрыты полностью; сами δ_k
(например δ₀(Th.1, 3 mod 8) = 0, δ₁ = 3h₁/2 − h₂/4) остаются гипотезами def-целей
`GiriOctal.th*_delta_goal`, а для конкретных p вычисляются `decide` (витрины).

Сборка (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . octal_ultimate.lean
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators

namespace OctalUltimate

open GiriFreq

-- ============================================================
-- §0. ТЕХНИЧЕСКИЕ МОСТЫ: range p ↔ Icc 1 (p−1), BchiSum ↔ dirichletSum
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

/-- **Мост S(p)**: `BchiSum p = dirichletSum p` (Σ по range с нулевым членом a = 0). -/
lemma BchiSum_eq_dirichletSum (p : ℕ) [Fact p.Prime] :
    BchiSum p = XAltHminus.dirichletSum p := by
  simp only [BchiSum, chi, XAltHminus.dirichletSum]
  exact sum_Icc_eq_sum_range_of_zero (fun a => legendreSym p (a : ℤ) * (a : ℤ)) p
    (Fact.out : p.Prime).pos (by simp)

/-- Σ_{r∈[1,p−1]} χ(r) = 0 (ортогональность квадратичного характера). -/
lemma sum_chi_Icc_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ r ∈ Finset.Icc 1 (p - 1), chi p r) = 0 := by
  have h := XAltHminus.a1_sum_char_zero p hp2
  rw [← sum_Icc_eq_sum_range_of_zero (fun a => legendreSym p (a : ℤ)) p
    (Fact.out : p.Prime).pos (by simp)] at h
  simpa [chi] using h

-- ============================================================
-- §1. δ_k КАК ЗНАКОВАЯ СУММА ПО ИНТЕРВАЛУ
-- ============================================================

/-- Σ_{r∈s} χ(r) = #(QR∩s) − #(NQR∩s), если на s характер ±1. -/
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

/-- **δ_k = Σ_{r∈I_k} χ(r)** в форме суммы с индикатором интервала. -/
lemma delta_eq_sum_ite (p b k : ℕ) [Fact p.Prime] :
    delta p b k = ∑ r ∈ Finset.Icc 1 (p - 1), (if inI p b k r then chi p r else 0) := by
  have hs : ∀ r ∈ IC p b k, chi p r = 1 ∨ chi p r = -1 := by
    refine chi_dichotomy_mem p ?_
    intro r hr
    exact (mem_IC_iff p b k r).mp hr |>.1
  have hIC : (∑ r ∈ Finset.Icc 1 (p - 1), (if inI p b k r then chi p r else 0))
      = ∑ r ∈ IC p b k, chi p r := by
    rw [show IC p b k = (Finset.Icc 1 (p - 1)).filter (fun r => inI p b k r) from rfl,
      Finset.sum_filter]
  rw [hIC, sum_chi_filter p (IC p b k) hs]
  unfold delta qcount acount
  rfl

-- ============================================================
-- §2. ПЕРЕИНДЕКСАЦИЯ r ↦ b·r mod p:  Σ ((b·k) mod p)·χ(k) = χ(b)·S(p)
-- ============================================================

/-- **Твист-сумма** (ядро!): Σ_{k∈[1,p−1]} ((b·k) mod p)·χ(k) = χ(b)·S(p).
Доказательство: χ(k) = χ(b)·χ((b·k) mod p) (мультипликативность + χ(b)² = 1),
затем биекция k ↦ (b·k) mod p (`GiriSurvey.sum_bij_phi`). -/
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

-- ============================================================
-- §3. FLOOR-ТВИСТ:  p·Σ_k χ(k)·⌊bk/p⌋ = (b − χ(b))·S(p)
-- ============================================================

/-- **(ЯДРО, безусловно)** p·Σ_{k∈[1,p−1]} χ(k)·⌊bk/p⌋ = (b − χ(b))·S(p).
b·k = p·⌊bk/p⌋ + (bk mod p); суммируем с χ, вторая сумма = χ(b)·S(p) (твист). -/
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
    _ = ∑ k ∈ Finset.Icc 1 (p - 1), chi p k * (((b * k : ℕ) : ℤ) - (((b * k % p : ℕ)) : ℤ)) := by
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
-- §4. ВЗВЕШЕННАЯ СУММА ПО δ = СУММА ПО r С МНОЖИТЕЛЕМ ⌊b·r/p⌋
-- ============================================================

/-- **Полная взвешенная сумма** (безусловно): Σ_k w_k·δ_{b,k} = Σ_r χ(r)·w_{⌊b·r/p⌋},
w_k = (b−1)−2k. Доказательство: swap сумм + `inI_iff_div`. -/
lemma weighted_delta_eq (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    (∑ k ∈ Finset.range b, (((b : ℤ) - 1) - 2 * (k : ℤ)) * delta p b k)
      = ∑ r ∈ Finset.Icc 1 (p - 1),
          chi p r * (((b : ℤ) - 1) - 2 * (((b * r / p : ℕ) : ℤ))) := by
  have hpk : 0 < p := (Fact.out : p.Prime).pos
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb
      exact absurd (dvd_zero p) hb
    · exact h
  calc (∑ k ∈ Finset.range b, (((b : ℤ) - 1) - 2 * (k : ℤ)) * delta p b k)
      = ∑ k ∈ Finset.range b, ∑ r ∈ Finset.Icc 1 (p - 1),
          (((b : ℤ) - 1) - 2 * (k : ℤ)) * (if inI p b k r then chi p r else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [delta_eq_sum_ite, Finset.mul_sum]
    _ = ∑ r ∈ Finset.Icc 1 (p - 1), ∑ k ∈ Finset.range b,
          (((b : ℤ) - 1) - 2 * (k : ℤ)) * (if inI p b k r then chi p r else 0) :=
        Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 (p - 1),
          chi p r * (((b : ℤ) - 1) - 2 * (((b * r / p : ℕ) : ℤ))) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hmem : b * r / p ∈ Finset.range b := by
          rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hpk]
          have hrp : r < p := by
            have := (Finset.mem_Icc.mp hr).2
            omega
          exact Nat.mul_lt_mul_of_pos_left hrp hbpos
        rw [Finset.sum_eq_single (b * r / p)]
        · have hin : inI p b (b * r / p) r :=
            (GiriOctal.inI_iff_div p b (b * r / p) hb hr).mpr rfl
          rw [if_pos hin]
          ring
        · intro k _ hne
          have hnin : ¬ inI p b k r :=
            fun h => hne ((GiriOctal.inI_iff_div p b k hb hr).mp h).symm
          rw [if_neg hnin, mul_zero]
        · intro hnot
          exact absurd hmem hnot

-- ============================================================
-- §5. МАСТЕР-ТОЖДЕСТВО: p·Σ w_k·δ_k = −2·(b − χ(b))·S(p)
-- ============================================================

/-- **(МАСТЕР, ℤ)** p·Σ_{k<b} w_k·δ_{b,k} = −2·(b − χ_p(b))·S(p), w_k = (b−1)−2k. -/
theorem delta_floor_master (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : ¬ p ∣ b) :
    (p : ℤ) * (∑ k ∈ Finset.range b, (((b : ℤ) - 1) - 2 * (k : ℤ)) * delta p b k)
      = -2 * ((b : ℤ) - chi p b) * XAltHminus.dirichletSum p := by
  have hsplit : (∑ r ∈ Finset.Icc 1 (p - 1),
        chi p r * (((b : ℤ) - 1) - 2 * (((b * r / p : ℕ) : ℤ))))
      = ((b : ℤ) - 1) * (∑ r ∈ Finset.Icc 1 (p - 1), chi p r)
        - 2 * ∑ r ∈ Finset.Icc 1 (p - 1), chi p r * (((b * r / p : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hS0 : (∑ r ∈ Finset.Icc 1 (p - 1), chi p r) = 0 := sum_chi_Icc_zero p hp2
  have hF := twist_floor p b hb
  rw [BchiSum_eq_dirichletSum p] at hF
  calc (p : ℤ) * (∑ k ∈ Finset.range b, (((b : ℤ) - 1) - 2 * (k : ℤ)) * delta p b k)
      = (p : ℤ) * (∑ r ∈ Finset.Icc 1 (p - 1),
          chi p r * (((b : ℤ) - 1) - 2 * (((b * r / p : ℕ) : ℤ)))) := by
        rw [weighted_delta_eq p b hb]
    _ = (p : ℤ) * (((b : ℤ) - 1) * (∑ r ∈ Finset.Icc 1 (p - 1), chi p r)
          - 2 * ∑ r ∈ Finset.Icc 1 (p - 1), chi p r * (((b * r / p : ℕ) : ℤ))) := by
        rw [hsplit]
    _ = -2 * ((b : ℤ) - chi p b) * XAltHminus.dirichletSum p := by
        rw [hS0, mul_zero, zero_sub]
        calc (p : ℤ) * (-(2 * ∑ r ∈ Finset.Icc 1 (p - 1),
              chi p r * (((b * r / p : ℕ) : ℤ))))
            = -2 * ((p : ℤ) * ∑ r ∈ Finset.Icc 1 (p - 1),
              chi p r * (((b * r / p : ℕ) : ℤ))) := by ring
          _ = -2 * (((b : ℤ) - chi p b) * XAltHminus.dirichletSum p) := by rw [hF]
          _ = -2 * ((b : ℤ) - chi p b) * XAltHminus.dirichletSum p := by ring

-- ============================================================
-- §6. ПОЛОВИНА ДЛЯ ЧЁТНОЙ БАЗЫ (отражение δ_{b−1−k} = −δ_k, p ≡ 3 mod 4)
-- ============================================================

/-- Отражение по чётной базе b = 2m: если δ(m+k) = −δ(m−1−k) (k < m), то
Σ_{k<2m} w_k δ_k = 2·Σ_{k<m} w_k δ_k (w_k = (2m−1)−2k). -/
lemma even_half_reflect (δ : ℕ → ℤ) (m : ℕ)
    (hrefl : ∀ k, k < m → δ (m + k) = -δ (m - 1 - k)) :
    (∑ k ∈ Finset.range (m + m), (((2 * m : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) * δ k)
      = 2 * ∑ k ∈ Finset.range m, (((2 * m : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) * δ k := by
  rw [Finset.sum_range_add]
  have hsecond : (∑ k ∈ Finset.range m,
        (((2 * m : ℕ) : ℤ) - 1 - 2 * ((m + k : ℕ) : ℤ)) * δ (m + k))
      = ∑ k ∈ Finset.range m, (((2 * m : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) * δ k := by
    have hstep : ∀ k, k < m →
        (((2 * m : ℕ) : ℤ) - 1 - 2 * ((m + k : ℕ) : ℤ)) * δ (m + k)
          = (((2 * m : ℕ) : ℤ) - 1 - 2 * ((m - 1 - k : ℕ) : ℤ)) * δ (m - 1 - k) := by
      intro k hk
      rw [hrefl k hk]
      have hw : (((2 * m : ℕ) : ℤ) - 1 - 2 * ((m + k : ℕ) : ℤ))
          = -((((2 * m : ℕ) : ℤ) - 1 - 2 * ((m - 1 - k : ℕ) : ℤ))) := by
        push_cast
        omega
      rw [hw]
      ring
    calc (∑ k ∈ Finset.range m,
          (((2 * m : ℕ) : ℤ) - 1 - 2 * ((m + k : ℕ) : ℤ)) * δ (m + k))
        = ∑ k ∈ Finset.range m,
            (((2 * m : ℕ) : ℤ) - 1 - 2 * ((m - 1 - k : ℕ) : ℤ)) * δ (m - 1 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hstep k (Finset.mem_range.mp hk)
      _ = ∑ k ∈ Finset.range m, (((2 * m : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) * δ k := by
          have hr := Finset.sum_range_reflect
            (fun j : ℕ => (((2 * m : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) * δ j) m
          simpa using hr
  rw [hsecond]
  ring

/-- Полная сумма по b = 10 делится пополам (p ≡ 3 mod 4). -/
lemma half_ten_full (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    (∑ k ∈ Finset.range 10, ((9 : ℤ) - 2 * (k : ℤ)) * delta p 10 k)
      = 2 * ∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * delta p 10 k := by
  have h := even_half_reflect (fun k => delta p 10 k) 5 ?_
  · simpa using h
  · intro k hk
    have hd := GiriOctal.delta_ten_compl_three p hp2 hp4 (k := 4 - k) (by omega)
    have h1 : 9 - (4 - k) = 5 + k := by omega
    have h2 : 5 - 1 - k = 4 - k := by omega
    rw [h2]
    rwa [h1] at hd

/-- Полная сумма по b = 8 делится пополам (p ≡ 3 mod 4). -/
lemma half_eight_full (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    (∑ k ∈ Finset.range 8, ((7 : ℤ) - 2 * (k : ℤ)) * delta p 8 k)
      = 2 * ∑ k ∈ Finset.range 4, ((7 : ℤ) - 2 * (k : ℤ)) * delta p 8 k := by
  have h := even_half_reflect (fun k => delta p 8 k) 4 ?_
  · simpa using h
  · intro k hk
    have hd := GiriOctal.delta_eight_compl_three p hp2 hp4 (k := 3 - k) (by omega)
    have h1 : 7 - (3 - k) = 4 + k := by omega
    have h2 : 4 - 1 - k = 3 - k := by omega
    rw [h2]
    rwa [h1] at hd

-- ============================================================
-- §7. БЕЗУСЛОВНЫЕ ФОРМЫ: полная и половинная суммы через h₁ = −S(p)/p
-- ============================================================

/-- **ПОЛНАЯ (ℚ, безусловно)**: Σ_{k<b} w_k·δ_{b,k} = 2(b − χ(b))·h₁, h₁ = −S(p)/p. -/
theorem full_sum_dirichlet (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : ¬ p ∣ b) :
    (∑ k ∈ Finset.range b, (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ))
      = 2 * ((b : ℚ) - (chi p b : ℚ)) * OctalClose.h1Dirichlet p := by
  have hm := delta_floor_master p b hp2 hb
  have hcast := congrArg (fun z : ℤ => (z : ℚ)) hm
  push_cast at hcast
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : (∑ k ∈ Finset.range b, (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ))
      = -2 * ((b : ℚ) - (chi p b : ℚ)) * (XAltHminus.dirichletSum p : ℚ) / (p : ℚ) := by
    rw [eq_div_iff hp0]
    rw [mul_comm]
    exact hcast
  rw [h1]
  unfold OctalClose.h1Dirichlet
  ring

/-- **Th.2, комплементарность позиций**: n_k* = n_{9−k} (счёт по чётным позициям
равен счёту QR по отражённому интервалу) — БЕЗУСЛОВНО, из структурного
`GiriOctal.acount_ten_compl_three`. -/
theorem th2_even_complement (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 9) : acount p 10 k = qcount p 10 (9 - k) := by
  have h := GiriOctal.acount_ten_compl_three p hp2 hp4 (k := 9 - k) (by omega)
  rwa [show 9 - (9 - k) = k by omega] at h

/-- **ПОЛОВИНА (ℚ, безусловно)**: для чётной базы b = 2m и p ≡ 3 mod 4
Σ_{k<m} w_k·δ_{b,k} = (b − χ(b))·h₁, h₁ = −S(p)/p. («9h₁ / 11h₁ / 7h₁»-формы!) -/
theorem half_sum_dirichlet (p b m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    (hbm : b = 2 * m) (hb : ¬ p ∣ b)
    (hfull : (∑ k ∈ Finset.range b, (((b : ℤ) - 1) - 2 * (k : ℤ)) * delta p b k)
      = 2 * ∑ k ∈ Finset.range m, (((b : ℤ) - 1) - 2 * (k : ℤ)) * delta p b k) :
    (∑ k ∈ Finset.range m, (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ))
      = ((b : ℚ) - (chi p b : ℚ)) * OctalClose.h1Dirichlet p := by
  have hfullQ : (∑ k ∈ Finset.range b, (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ))
      = 2 * ∑ k ∈ Finset.range m, (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hfull
    push_cast at this
    exact this
  have hcast : (p : ℚ) * (∑ k ∈ Finset.range b,
        (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ))
      = -2 * ((b : ℚ) - (chi p b : ℚ)) * (XAltHminus.dirichletSum p : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) (delta_floor_master p b hp2 hb)
    push_cast at this
    exact this
  have h2 : (p : ℚ) * (2 * (∑ k ∈ Finset.range m,
        (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ)))
      = -2 * ((b : ℚ) - (chi p b : ℚ)) * (XAltHminus.dirichletSum p : ℚ) := by
    rw [← hfullQ]
    exact hcast
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hkey : (p : ℚ) * (∑ k ∈ Finset.range m,
        (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ))
      = -(((b : ℚ) - (chi p b : ℚ)) * (XAltHminus.dirichletSum p : ℚ)) := by
    have h2' : (2 : ℚ) * ((p : ℚ) * (∑ k ∈ Finset.range m,
          (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ)))
        = (2 : ℚ) * (-(((b : ℚ) - (chi p b : ℚ)) * (XAltHminus.dirichletSum p : ℚ))) := by
      have h2c := h2
      ring_nf at h2c ⊢
      linarith
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h2'
  have hfinal : (∑ k ∈ Finset.range m,
        (((b : ℚ) - 1) - 2 * (k : ℚ)) * (delta p b k : ℚ))
      = -(((b : ℚ) - (chi p b : ℚ)) * (XAltHminus.dirichletSum p : ℚ)) / (p : ℚ) := by
    rw [eq_div_iff hp0]
    simpa [mul_comm] using hkey
  rw [hfinal]
  unfold OctalClose.h1Dirichlet
  ring

/-- **ПОЛОВИНА, b = 10 (ℚ, безусловно, без условий на порядок 10)**:
Σ_{k<5}(9−2k)δ_{10,k} = (10 − χ(10))·h₁. -/
theorem half_ten_dirichlet (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = (10 - (chi p 10 : ℚ)) * OctalClose.h1Dirichlet p := by
  have h := half_sum_dirichlet p 10 5 hp2 hp4 (by norm_num)
    (GiriOctal.prime_not_dvd_ten p hp2 hp4) (half_ten_full p hp2 hp4)
  have hw : (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = ∑ k ∈ Finset.range 5, (((10 : ℚ) - 1) - 2 * (k : ℚ)) * (delta p 10 k : ℚ) := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hw]
  simpa using h

/-- **ПОЛОВИНА, b = 8 (ℚ, безусловно)**: Σ_{k<4}(7−2k)δ_{8,k} = (8 − χ(8))·h₁. -/
theorem half_eight_dirichlet (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ))
      = (8 - (chi p 8 : ℚ)) * OctalClose.h1Dirichlet p := by
  have h := half_sum_dirichlet p 8 4 hp2 hp4 (by norm_num)
    (GiriOctal.prime_not_dvd_eight p hp2) (half_eight_full p hp2 hp4)
  have hw : (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ))
      = ∑ k ∈ Finset.range 4, (((8 : ℚ) - 1) - 2 * (k : ℚ)) * (delta p 8 k : ℚ) := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hw]
  simpa using h

-- ============================================================
-- §8. χ(b) ИЗ ПОРЯДКОВ (критерий Эйлера): ord = (p−1)/2 ⟹ χ(b) = 1;
--      ord = p−1 ⟹ χ(b) = −1
-- ============================================================

/-- ord_p(b) = (p−1)/2 ⟹ b — квадрат ⟹ χ(b) = 1 (критерий Эйлера). -/
theorem chi_eq_one_of_order_half (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpb : ¬ p ∣ b)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : chi p b = 1 := by
  have hb0 : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hpow : (b : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod p)
  have hdiv : p / 2 = (p - 1) / 2 := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
    omega
  have hpow' : (b : ZMod p) ^ (p / 2) = 1 := by
    rw [hdiv]
    exact hpow
  have hsq : IsSquare ((b : ℤ) : ZMod p) := by
    rw [Int.cast_natCast]
    exact (ZMod.euler_criterion (p := p) hb0).mpr hpow'
  unfold chi
  exact (legendreSym.eq_one_iff (p := p) (a := (b : ℤ))
    (by rw [Int.cast_natCast]; exact hb0)).mpr hsq

/-- ord_p(b) = p−1 ⟹ b — НЕ квадрат ⟹ χ(b) = −1. -/
theorem chi_eq_neg_one_of_order_full (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hpb : ¬ p ∣ b) (hord : orderOf (b : ZMod p) = p - 1) : chi p b = -1 := by
  have hb0 : ((b : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]
    exact fun h => hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := (b : ℤ)) hb0 with h | h
  · exfalso
    have hsq : IsSquare ((b : ℤ) : ZMod p) :=
      (legendreSym.eq_one_iff (p := p) (a := (b : ℤ)) hb0).mp h
    rcases hsq with ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro hyz
      apply hb0
      rw [hy, hyz]
      simp
    have hpow1 : ((b : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
      have hb_eq : ((b : ℤ) : ZMod p) = y ^ 2 := hy.trans (sq y).symm
      calc ((b : ℤ) : ZMod p) ^ ((p - 1) / 2) = (y ^ 2) ^ ((p - 1) / 2) := by rw [hb_eq]
        _ = y ^ (2 * ((p - 1) / 2)) := by rw [pow_mul]
        _ = y ^ (p - 1) := by
              congr 1
              have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
              omega
        _ = 1 := ZMod.pow_card_sub_one_eq_one (p := p) hy0
    have hbpow : (b : ZMod p) ^ ((p - 1) / 2) = 1 := by
      simpa only [Int.cast_natCast] using hpow1
    have hdvd0 : orderOf (b : ZMod p) ∣ (p - 1) / 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr hbpow
    rw [hord] at hdvd0
    have hle := Nat.le_of_dvd (by have := (Fact.out : p.Prime).two_le; omega) hdvd0
    have hlt : (p - 1) / 2 < p - 1 := by
      have := (Fact.out : p.Prime).two_le
      omega
    omega
  · unfold chi
    exact h

-- ============================================================
-- §9. ФОРМЫ Th.1 / Th.2 / Th.3: 9h₁ / 11h₁ / 7h₁
-- ============================================================

/-- **Th.1-ветвь (χ(10) = 1)**: ord_p(10) = (p−1)/2 ⟹ Σ_{k<5}(9−2k)δ = 9·h₁. -/
theorem half_ten_of_order_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 9 * OctalClose.h1Dirichlet p := by
  have h := half_sum_dirichlet p 10 5 hp2 hp4 (by norm_num)
    (GiriOctal.prime_not_dvd_ten p hp2 hp4) (half_ten_full p hp2 hp4)
  rw [chi_eq_one_of_order_half p 10 hp2 (GiriOctal.prime_not_dvd_ten p hp2 hp4) hord] at h
  norm_num at h
  exact h

/-- **Th.2 (10 — первообразный корень, χ(10) = −1)**: Σ_{k<5}(9−2k)δ = 11·h₁. -/
theorem half_ten_of_order_full (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ))
      = 11 * OctalClose.h1Dirichlet p := by
  have h := half_sum_dirichlet p 10 5 hp2 hp4 (by norm_num)
    (GiriOctal.prime_not_dvd_ten p hp2 hp4) (half_ten_full p hp2 hp4)
  rw [chi_eq_neg_one_of_order_full p 10 hp2 (GiriOctal.prime_not_dvd_ten p hp2 hp4) hord] at h
  norm_num at h
  exact h

/-- **Th.3 (восьмеричные, χ(8) = 1)**: ord_p(8) = (p−1)/2 ⟹ Σ_{k<4}(7−2k)δ = 7·h₁. -/
theorem half_eight_of_order_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ))
      = 7 * OctalClose.h1Dirichlet p := by
  have h := half_sum_dirichlet p 8 4 hp2 hp4 (by norm_num)
    (GiriOctal.prime_not_dvd_eight p hp2) (half_eight_full p hp2 hp4)
  rw [chi_eq_one_of_order_half p 8 hp2 (GiriOctal.prime_not_dvd_eight p hp2) hord] at h
  norm_num at h
  exact h

-- ------ формы с числом классов h(−p) = classNumber ℚ(√−p) ------

/-- **Th.1 (число классов)**: ord_p(10) = (p−1)/2 ⟹ Σ_{k<5}(9−2k)δ = 9·h(−p) — БЕЗУСЛОВНО. -/
theorem sum9_ten_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 9 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp7
    norm_num at hp7
  have h := half_ten_of_order_half p hp2 (Fact.out : p % 4 = 3) hord
  rw [h, ← OctalClose.h1_eq_dirichlet p hp7]

/-- **Th.2 (число классов)**: ord_p(10) = p−1 ⟹ Σ_{k<5}(9−2k)δ = 11·h(−p) — БЕЗУСЛОВНО. -/
theorem sum11_ten_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ)) = 11 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp7
    norm_num at hp7
  have h := half_ten_of_order_full p hp2 (Fact.out : p % 4 = 3) hord
  rw [h, ← OctalClose.h1_eq_dirichlet p hp7]

/-- **Th.3 (число классов)**: ord_p(8) = (p−1)/2 ⟹ Σ_{k<4}(7−2k)δ = 7·h(−p) — БЕЗУСЛОВНО. -/
theorem sum7_eight_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ)) = 7 * OctalClose.h1 p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp7
    norm_num at hp7
  have h := half_eight_of_order_half p hp2 (Fact.out : p % 4 = 3) hord
  rw [h, ← OctalClose.h1_eq_dirichlet p hp7]

-- ------ ℤ-формы с ParamFinal.hMinus (h₋(p) = classNumber) ------

/-- **Th.1 (ℤ, h₋)**: Σ_{k<5}(9−2k)δ = 9·h₋(p) = 9·classNumber ℚ(√−p). -/
theorem sum9_ten_hMinus (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * delta p 10 k) = 9 * ParamFinal.hMinus p := by
  have hq := sum9_ten_classNumber p hp7 hord
  have hcast : (((∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * delta p 10 k : ℤ)) : ℚ)
      = ((9 * ParamFinal.hMinus p : ℤ) : ℚ) := by
    push_cast
    rw [hq, OctalClose.h1_eq_hMinus p hp7]
  exact Int.cast_injective hcast

/-- **Th.2 (ℤ, h₋)**: Σ_{k<5}(9−2k)δ = 11·h₋(p). -/
theorem sum11_ten_hMinus (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    (∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * delta p 10 k) = 11 * ParamFinal.hMinus p := by
  have hq := sum11_ten_classNumber p hp7 hord
  have hcast : (((∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * delta p 10 k : ℤ)) : ℚ)
      = ((11 * ParamFinal.hMinus p : ℤ) : ℚ) := by
    push_cast
    rw [hq, OctalClose.h1_eq_hMinus p hp7]
  exact Int.cast_injective hcast

/-- **Th.3 (ℤ, h₋)**: Σ_{k<4}(7−2k)δ = 7·h₋(p). -/
theorem sum7_eight_hMinus (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    (∑ k ∈ Finset.range 4, ((7 : ℤ) - 2 * (k : ℤ)) * delta p 8 k) = 7 * ParamFinal.hMinus p := by
  have hq := sum7_eight_classNumber p hp7 hord
  have hcast : (((∑ k ∈ Finset.range 4, ((7 : ℤ) - 2 * (k : ℤ)) * delta p 8 k : ℤ)) : ℚ)
      = ((7 * ParamFinal.hMinus p : ℤ) : ℚ) := by
    push_cast
    rw [hq, OctalClose.h1_eq_hMinus p hp7]
  exact Int.cast_injective hcast

-- ============================================================
-- §10. ФОРМА САТЦА 11 (сумма цифр полупериода) — БЕЗУСЛОВНО
-- ============================================================

/-- **Сатц 11, b = 10 (Th.1)**: 2·Σ_k k·n_{10,k} = 9T − 9·h₋(p), T = (p−1)/2,
ord_p(10) = T — БЕЗУСЛОВНО (Σ k·n_k = сумма цифр полупериода 1/p в базе 10). -/
theorem satz11_ten_half (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    2 * (∑ k ∈ Finset.range 10, (k : ℤ) * (ncount p 10 k : ℤ))
      = 9 * (((p - 1) / 2 : ℕ) : ℤ) - 9 * ParamFinal.hMinus p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp7
    norm_num at hp7
  rw [GiriOctal.two_mul_sum_ncount_ten p hp2 (Fact.out : p % 4 = 3),
    sum9_ten_hMinus p hp7 hord]

/-- **Сатц 11, b = 10 (Th.2, 10 первообразный)**: 2·Σ_k k·n_{10,k} = 9T − 11·h₋(p). -/
theorem satz11_ten_full (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    2 * (∑ k ∈ Finset.range 10, (k : ℤ) * (ncount p 10 k : ℤ))
      = 9 * (((p - 1) / 2 : ℕ) : ℤ) - 11 * ParamFinal.hMinus p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp7
    norm_num at hp7
  rw [GiriOctal.two_mul_sum_ncount_ten p hp2 (Fact.out : p % 4 = 3),
    sum11_ten_hMinus p hp7 hord]

/-- **Сатц 11, b = 8 (Th.3)**: 2·Σ_k k·n_{8,k} = 7T − 7·h₋(p), ord_p(8) = T. -/
theorem satz11_eight_half (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    2 * (∑ k ∈ Finset.range 8, (k : ℤ) * (ncount p 8 k : ℤ))
      = 7 * (((p - 1) / 2 : ℕ) : ℤ) - 7 * ParamFinal.hMinus p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp7
    norm_num at hp7
  rw [GiriOctal.two_mul_sum_ncount_eight p hp2 (Fact.out : p % 4 = 3),
    sum7_eight_hMinus p hp7 hord]

-- ============================================================
-- §11. КОНВЕЙЕР h(−2p) = classNumber ℚ(√−2p) (🏆 K2pFinal) И Th.3-СЛЕДСТВИЯ
-- ============================================================

/-- h₂(p) := h(−2p) = h(−8p) — число классов ℚ(√−2p) в нашей формализации. -/
def h2K2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : ℚ :=
  ((NumberField.classNumber (K2pGround.K2P p) : ℕ) : ℚ)

/-- **МОСТ h₂ (ℂ)**: h₂(p) = hMinus2P p = −S2/(8p) — развёртка 🏆 `K2pFinal.main_theorem_K2p`. -/
theorem h2K2_eq_hMinus2P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (h2K2 p : ℂ) =
      K2pFinal.hMinus2P p (K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)) := by
  unfold h2K2
  push_cast
  exact K2pFinal.main_theorem_K2p p

/-- **Th.3 + h(−2p)** (условно лишь на два значения δ₀, δ₁ δ-профиля — теорема
Берндта для индивидуальных интервальных сумм): из def-цели `th3_delta_goal` с
h₁ = h(−p), h₂ = h(−2p) следуют следствия статьи: 4(n₁−n₆) = h(−2p),
n₀+n₁−n₆−n₇ = h(−p). Класс-числовые входы ОБА безусловны (`main_theorem`,
`main_theorem_K2p`); остаются ровно δ₀, δ₁ — интервальные суммы Лежандра. -/
theorem th3_consequences_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 7) (hord : orderOf (8 : ZMod p) = (p - 1) / 2)
    (hgoal : GiriOctal.th3_delta_goal p (OctalClose.h1 p) (h2K2 p)) :
    4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = h2K2 p ∧
      ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
        - (ncount p 8 7 : ℚ)) = OctalClose.h1 p := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at h8
    norm_num at h8
  obtain ⟨hδ0, hδ1, _, _⟩ := hgoal h8 hord
  exact GiriOctal.th3_consequences p hp2 (Fact.out : p % 4 = 3) hδ0 hδ1

/-- **Σ_{k<4}(7−2k)δ = 7h(−p)** из Th.3-профиля с h₁ = h(−p) (условно на профиль;
безусловная версия — `sum7_eight_classNumber`). -/
theorem sum7_th3_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (h8 : p % 8 = 7) (hord : orderOf (8 : ZMod p) = (p - 1) / 2)
    (hgoal : GiriOctal.th3_delta_goal p (OctalClose.h1 p) (h2K2 p)) :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ)) = 7 * OctalClose.h1 p :=
  GiriOctal.sum7_th3 p hgoal h8 hord

-- ============================================================
-- §12. ВИТРИНЫ (ПОЛНОСТЬЮ БЕЗУСЛОВНЫЕ; класс-числа — через наши теоремы)
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

-- ------ p = 7 (Th.2: ord_7(10) = 6 = p−1, домен h(−7) = 1) ------

/-- **ВИТРИНА p = 7 (Th.2)**: Σ_{k<5}(9−2k)δ = 11 = 11·h(−7) — через новое
БЕЗУСЛОВНОЕ тождество (§9; ср. условный на профиль `OctalClose.sum11_th2_seven`). -/
theorem sum11_ten_seven :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 7 10 k : ℚ))
      = 11 * OctalClose.h1 7 :=
  sum11_ten_classNumber 7 (by norm_num) (by simpa using OctalClose.orderOf_10_seven)

-- ------ p = 31 (Th.1: ord_31(10) = 15 = (p−1)/2, h(−31) = 3) ------

/-- **ВИТРИНА p = 31 (Th.1)**: Σ(9−2k)δ = 27 = 9·h(−31) — безусловно. -/
theorem sum9_ten_thirtyone :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 31 10 k : ℚ))
      = 9 * OctalClose.h1 31 :=
  sum9_ten_classNumber 31 (by norm_num) (by simpa using GiriLinked.giri_orderOf_10_31)

/-- Перекрёстная проверка p = 31: цифровая сумма полупериода Σ k·n_k = 54 (ядро Lean). -/
theorem satz11_thirtyone_check :
    (∑ k ∈ Finset.range 10, (k : ℤ) * (ncount 31 10 k : ℤ)) = 54 := by
  decide

/-- Форма Сатца 11 для p = 31: 2·Σ k·n_k = 9·15 − 9·h₋(31) и Σ k·n_k = 54. -/
theorem satz11_thirtyone_formula :
    2 * (∑ k ∈ Finset.range 10, (k : ℤ) * (ncount 31 10 k : ℤ)) = 9 * 15 - 9 * 3 := by
  have h := satz11_ten_half 31 (by norm_num) (by simpa using GiriLinked.giri_orderOf_10_31)
  rw [h, GiriLinked.p31_hMinus_value]
  norm_num

-- ------ p = 67 (Th.1, ветвь p ≡ 3 mod 8; h(−67) = 1) ------

/-- ord_67(10) = 33 = (67−1)/2. -/
theorem orderOf_10_sixtyseven : orderOf (10 : ZMod 67) = (67 - 1) / 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 33)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- h(−67) = classNumber ℚ(√−67) = 1. -/
theorem h1_sixtyseven : OctalClose.h1 67 = 1 := by
  unfold OctalClose.h1
  have h : (NumberField.classNumber (ParamGround.KP 67) : ℤ) = ParamFinal.hMinus 67 :=
    ParamFullClose.main_theorem 67 (by norm_num)
  rw [h]
  unfold ParamFinal.hMinus
  have hS : XAltHminus.dirichletSum 67 = -67 := by
    unfold XAltHminus.dirichletSum
    decide
  rw [hS]
  norm_num

/-- **ВИТРИНА p = 67 (Th.1, 3 mod 8)**: δ₀..δ₄ = (0,−3,3,6,−3) (ядро Lean),
Σ(9−2k)δ = 9 = 9·h(−67) — безусловно. -/
theorem sum9_ten_sixtyseven :
    (∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta 67 10 k : ℚ))
      = 9 * OctalClose.h1 67 :=
  sum9_ten_classNumber 67 (by norm_num) orderOf_10_sixtyseven

/-- Профиль δ для p = 67 (3 mod 8): (0, −3, 3, 6, −3) — ядро Lean. -/
theorem delta_sixtyseven :
    delta 67 10 0 = 0 ∧ delta 67 10 1 = -3 ∧ delta 67 10 2 = 3 ∧
      delta 67 10 3 = 6 ∧ delta 67 10 4 = -3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- ------ p = 23 (Th.3: ord_23(8) = 11 = (p−1)/2, h(−23) = 3, h(−2·23) = h(−184) = 4) ------

/-- ord_23(8) = 11 = (23−1)/2. -/
theorem orderOf_8_twentythree : orderOf (8 : ZMod 23) = (23 - 1) / 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 11)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- h(−23) = classNumber ℚ(√−23) = 3. -/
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

/-- **h(−2p) = classNumber ℚ(√−2p)**: h₂(23) = h(−184) = 4 (S2 = Σ_{a<184} χ_{−184}(a)·a = −736;
витрина через 🏆 `K2pFinal.main_theorem_K2p`). -/
theorem h2K2_twentythree : h2K2 23 = 4 := by
  unfold h2K2
  have hC : (NumberField.classNumber (K2pGround.K2P 23) : ℂ) = 4 := by
    rw [K2pFinal.main_theorem_K2p (p := 23)]
    have hbridge : K2pFinal.hMinus2P 23
          (K2pGround.p_ne_two_of_mod_four (Fact.out : 23 % 4 = 3)) =
        K2pFinal.hMinus2P 23 (by norm_num : (23 : ℕ) ≠ 2) :=
      congrArg (fun (hp2 : (23 : ℕ) ≠ 2) => K2pFinal.hMinus2P 23 hp2)
        (Subsingleton.elim _ _)
    rw [hbridge]
    unfold K2pFinal.hMinus2P
    rw [K2pFinal.Ssum_chi2p_eq_zsum 23 (by norm_num : (23 : ℕ) ≠ 2)]
    have hS : (∑ i ∈ Finset.range (8 * 23),
        K2pGround.chi2p 23 (i : ℤ) * (i : ℤ) : ℤ) = -736 := by
      decide
    rw [hS]
    norm_num
  exact_mod_cast hC

/-- **δ-профиль Th.3 для p = 23 — ВЫЧИСЛЕН**: h₁ = 3, h₂ = 4, δ = (2,1,1,−1). -/
theorem th3_delta_goal_twentythree : GiriOctal.th3_delta_goal 23 (3 : ℚ) (4 : ℚ) := by
  intro h8 hord
  have d0 : delta 23 8 0 = (2 : ℤ) := by decide
  have d1 : delta 23 8 1 = (1 : ℤ) := by decide
  have d2 : delta 23 8 2 = (1 : ℤ) := by decide
  have d3 : delta 23 8 3 = (-1 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [d0, d1, d2, d3]; norm_num)

/-- **🏆 ВИТРИНА p = 23 (Th.3, БЕЗУСЛОВНО)**: Σ_{k<4}(7−2k)δ_{8,k} = 21 = 7·h(−23)
(безусловным тождеством §9; независимая проверка профилем `decide`). -/
theorem sum7_eight_twentythree :
    (∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta 23 8 k : ℚ))
      = 7 * OctalClose.h1 23 :=
  sum7_eight_classNumber 23 (by norm_num) orderOf_8_twentythree

/-- **🏆 СЛЕДСТВИЯ Th.3 для p = 23 (БЕЗУСЛОВНО)**: 4(n₁−n₆) = h(−2·23) = 4 и
n₀+n₁−n₆−n₇ = h(−23) = 3 — класс-числовые входы закрыты нашими
`main_theorem` (h(−p)) и `main_theorem_K2p` (h(−2p)); δ-профиль вычислен `decide`. -/
theorem th3_consequences_twentythree :
    4 * ((ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)) = h2K2 23 ∧
      ((ncount 23 8 0 : ℚ) + (ncount 23 8 1 : ℚ) - (ncount 23 8 6 : ℚ)
        - (ncount 23 8 7 : ℚ)) = OctalClose.h1 23 := by
  have hgoal : GiriOctal.th3_delta_goal 23 (OctalClose.h1 23) (h2K2 23) := by
    rw [h1_twentythree, h2K2_twentythree]
    exact th3_delta_goal_twentythree
  exact th3_consequences_classNumber 23 (by norm_num) orderOf_8_twentythree hgoal

/-- Численная сверка следствий p = 23: n₀ = n₁ = 2, n₆ = 1, n₇ = 0 (ядро Lean) —
отсюда 4(n₁−n₆) = 4 и n₀+n₁−n₆−n₇ = 3. -/
theorem th3_consequences_twentythree_values :
    ncount 23 8 0 = 2 ∧ ncount 23 8 1 = 2 ∧ ncount 23 8 6 = 1 ∧ ncount 23 8 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Showcases

-- ============================================================
-- АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================
#print axioms OctalUltimate.delta_floor_master
#print axioms OctalUltimate.sum9_ten_classNumber
#print axioms OctalUltimate.sum11_ten_classNumber
#print axioms OctalUltimate.sum7_eight_classNumber
#print axioms OctalUltimate.satz11_ten_half
#print axioms OctalUltimate.th3_consequences_classNumber
#print axioms OctalUltimate.h2K2_twentythree
#print axioms OctalUltimate.th3_consequences_twentythree

end OctalUltimate
