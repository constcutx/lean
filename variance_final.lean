/-
# variance_final.lean — VARIANCE-FINAL: замыкание variance_th1_goal для q = 2

Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732.  Namespace: VarianceFinal.
Импорты: variance_start, giri_mean, giri_linked, witness_sumhalf, giri_survey2, x_alt_hminus.

СТАТУС (честно).

ЗАМКНУТО БЕЗУСЛОВНО в этом файле — тождество остатков §6(i) плана из variance_start.lean:

    ⭐ two_mul_giri_R_q2:
       2·R = p·(l − h₋),   R = Σ_{i<l} r_i,  r_i = b^i mod p,  l = (p−1)/2,
       для всех простых p ≡ 3 (mod 4), p ≥ 7, и b с ord_p(b) = (p−1)/2.

Это ровно тот «глубокий вход о сумме остатков», который в `giri_mean.lean`
стоял гипотезой `hcorr` в `GiriMean.giri_half_q2_of_hminus`, а в
`giri_linked.lean` был закрыт лишь для витрин (decide).  Теперь он доказан
для всех p ≡ 3 (mod 4) сразу.  Математическая цепочка (вся элементарная,
без формул Дирихле/классовых чисел):

    R = Σ_{квадратичных вычетов} y             [⟨b⟩ = QR: b = (b^{(l+1)/2})² и |QR| = l]
    2·Σ_{QR} y = Σ_{y=1}^{p−1} y + Σ_{y=1}^{p−1} (y/p)·y
    Σ_{y=1}^{p−1} (y/p)·y = wh_dirichletSum p = −p·h₋(p)   [целость p ∣ S(p): a1_divisibility]
    Σ_{y=1}^{p−1} y = p·l
    ⟹ 2R = p·l − p·h₋ = p(l − h₋).

Ключевые ингредиенты: `GiriSurvey2.pow_half_image_qr` (образ k ↦ b^{k−1} mod p есть QR;
p ≡ 3 mod 4), мост χ₂ (в ℂ) ↔ legendreSym (в ℤ), подсчёт через `GiriSurvey2.card_qr`
и целость суммы Дирихле `XAltHminus.a1_divisibility` (p ≥ 5).

Следствия (тоже безусловные):

    ⭐ giri_S_q2_unconditional:     2·S = (b−1)(l − h₋)          (mean value q = 2)
    ⭐ variance_q2_unconditional:   σ² = Q/l − ((b−1)(l−h₋)/(2l))²
                                    (Q = Σ цифр², l = (p−1)/2)

ЧЕСТНО ОСТАВШИЙСЯ ВХОД (зафиксирован def-целью, БЕЗ sorry):

    th1Q_goal:  Q = l·T(b,p) + (b−1)²(l − 2h₋)/4   (для q = 2, p ≡ 3 mod 4)

ОБНОВЛЕНИЕ (2026-09-11): этот вход ЗАКРЫТ в `variance_th1q.lean`
(`VarianceTh1Q.th1Q_proof : VarianceFinal.th1Q_goal`), и там же доказана
`VarianceTh1Q.variance_th1_goal_unconditional : VarianceStart.variance_th1_goal`
— Теорема 1 статьи [A] для q = 2 теперь БЕЗУСЛОВНА (0 sorry), а `th1Q_goal`
выше остаётся как историческая формулировка цели.

Это в точности «дедекиндова часть» Теоремы 1 статьи [A]: она эквивалентна
(при уже доказанном тождестве остатков) заключению σ² = T(b,p) − (b−1)²h₋²/(p−1)².
Чистой алгеброй доказано:

    ⭐ variance_th1_goal_of_th1Q : th1Q_goal → VarianceStart.variance_th1_goal

То есть `variance_th1_goal` для q = 2 сведена к ОДНОМУ оставшемуся входу;
всё остальное теперь безусловно.  Для витрин этот вход тоже закрыт
(`th1Q_at_151`, `th1Q_at_43` — численно), поэтому σ² = T − ... для p = 151, 43
доказана полностью (см. §4).

Замечание о формулировке: при ord_p(b) = (p−1)/2 автоматически b^{(p−1)/2} = 1,
т.е. b — квадратичный ВЫЧЕТ (χ₂(b) = 1 для p ≡ 3 mod 4); случай χ₂(b) = −1
относится к первообразным корням (l = p−1) и здесь не встречается.

Численная проверка (python3, точные дроби): тождество 2R = p(l − h₋) проверено
для всех простых 7 ≤ p < 600 и всех b с ord_p(b) = (p−1)/2 (5904 случая, 0
расхождений); формулы для Q и σ² сверены на p = 7, 31, 43, 151.
-/

import Mathlib
import variance_start
import giri_mean
import giri_linked
import witness_sumhalf
import giri_survey2
import x_alt_hminus

noncomputable section

open scoped BigOperators

namespace VarianceFinal

set_option maxHeartbeats 4000000

/-! ## §1. Вспомогательные леммы: реиндексация, χ₂ ↔ legendreSym, суммы -/

/-- Реиндексация: образ `Icc 1 l` под `f` есть образ `range l` под `f (· + 1)`. -/
lemma image_Icc_one_eq_image_range (l : ℕ) (f : ℕ → ℕ) :
    (Finset.Icc 1 l).image f = (Finset.range l).image (fun i => f (i + 1)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk1, hkl⟩, rfl⟩
    exact ⟨k - 1, by omega, by congr 1; omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, by omega, rfl⟩

/-- Мост: характер `GiriSurvey.chi2` (значения в ℂ) есть каст символа Лежандра. -/
lemma chi2_eq_legendreSym_cast (p : ℕ) [Fact p.Prime] (y : ℕ) :
    GiriSurvey.chi2 p (y : ZMod p) = ((legendreSym p (y : ℤ) : ℤ) : ℂ) := by
  rw [GiriSurvey.chi2_apply]
  unfold legendreSym
  have h : ((y : ℤ) : ZMod p) = (y : ZMod p) := by push_cast; rfl
  rw [h]

/-- `chi2 p y = 1 ↔ legendreSym p y = 1` (каст ℤ → ℂ инъективен). -/
lemma chi2_eq_one_iff_legendreSym (p : ℕ) [Fact p.Prime] (y : ℕ) :
    GiriSurvey.chi2 p (y : ZMod p) = 1 ↔ legendreSym p (y : ℤ) = 1 := by
  rw [chi2_eq_legendreSym_cast p y, ← Int.cast_one]
  constructor
  · intro hh; exact Int.cast_injective hh
  · intro hh; rw [hh]

/-- Множество квадратичных вычетов в `{1, …, p−1}` (по символу Лежандра; `0`
автоматически исключён, т.к. `legendreSym p 0 = 0 ≠ 1`). -/
def qrSet (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.range p).filter (fun y : ℕ => legendreSym p (y : ℤ) = 1)

/-- Согласование двух описаний QR: через `legendreSym` (ℤ) и через `chi2` (ℂ). -/
lemma qrSet_eq_chi2_filter (p : ℕ) [Fact p.Prime] :
    qrSet p = (Finset.Icc 1 (p - 1)).filter
      (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) := by
  ext y
  simp only [qrSet, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hylt, hchi⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero, legendreSym.at_zero] at hchi
      exact absurd hchi (by norm_num)
    exact ⟨⟨by omega, by omega⟩, (chi2_eq_one_iff_legendreSym p y).mpr hchi⟩
  · rintro ⟨⟨hy1, hyle⟩, hchi⟩
    exact ⟨by omega, (chi2_eq_one_iff_legendreSym p y).mp hchi⟩

/-- `2·Σ_{y<p} y = p(p−1)` (в ℤ). -/
lemma two_mul_sum_range_cast (p : ℕ) :
    2 * (∑ y ∈ Finset.range p, (y : ℤ)) = (p : ℤ) * ((p : ℤ) - 1) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

/-- `Σ_{y<p} y = p·l` при `p ≡ 3 (mod 4)`, `l = (p−1)/2`. -/
lemma sum_range_cast_eq (p : ℕ) (hp4 : p % 4 = 3) :
    (∑ y ∈ Finset.range p, (y : ℤ)) = (p : ℤ) * ((((p - 1) / 2 : ℕ)) : ℤ) := by
  have h2 := two_mul_sum_range_cast p
  have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
  have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h2' : ((2 * ((p - 1) / 2) : ℕ) : ℤ) = 2 * ((((p - 1) / 2 : ℕ)) : ℤ) := by
    push_cast; ring
  have h2l : 2 * ((((p - 1) / 2 : ℕ)) : ℤ) = (p : ℤ) - 1 := by
    rw [← h2', hnat, h1]
  have h2pl : 2 * ((p : ℤ) * ((((p - 1) / 2 : ℕ)) : ℤ)) = (p : ℤ) * ((p : ℤ) - 1) := by
    rw [← h2l]; ring
  have hEq : 2 * (∑ y ∈ Finset.range p, (y : ℤ))
      = 2 * ((p : ℤ) * ((((p - 1) / 2 : ℕ)) : ℤ)) := by rw [h2, h2pl]
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hEq

/-- Сумма Дирихле точна: `Σ (y/p)·y = −p·h₋(p)` (следствие целости `p ∣ S(p)`,
`XAltHminus.a1_divisibility`; здесь `wh_hminus` — то же самое `−S(p)/p`). -/
lemma wh_dirichletSum_eq_neg_mul_hminus (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    WitnessHminus.wh_dirichletSum p = -((p : ℤ) * WitnessHminus.wh_hminus p) := by
  have hdvd : (p : ℤ) ∣ WitnessHminus.wh_dirichletSum p :=
    XAltHminus.a1_divisibility p hp5
  obtain ⟨q, hq⟩ := hdvd
  have hpq : (p : ℤ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fact.out : p.Prime).pos)
  have hh : WitnessHminus.wh_hminus p = -q := by
    unfold WitnessHminus.wh_hminus
    rw [hq]
    have h1 : -((p : ℤ) * q) = -q * (p : ℤ) := by ring
    rw [h1, Int.mul_ediv_cancel (-q) hpq]
  rw [hq, hh]
  ring

/-- **2·Σ_{QR} = Σ_{y<p} y + S(p)** — «чистая» часть тождества остатков:
`2·Σ_{вычетов} y = Σ_{y=1}^{p−1} y + Σ_{y=1}^{p−1} (y/p)y` (нулевой член не мешает). -/
theorem two_mul_qrSet_sum (p : ℕ) [Fact p.Prime] :
    2 * (∑ y ∈ qrSet p, (y : ℤ))
      = (∑ y ∈ Finset.range p, (y : ℤ)) + WitnessHminus.wh_dirichletSum p := by
  have hpoint : ∀ y ∈ Finset.range p,
      2 * (if legendreSym p (y : ℤ) = 1 then (y : ℤ) else 0)
        = (y : ℤ) + legendreSym p (y : ℤ) * (y : ℤ) := by
    intro y hy
    have hylt : y < p := Finset.mem_range.mp hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [Nat.cast_zero, legendreSym.at_zero]
      norm_num
    · have hne : ((y : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast]
        intro hz
        have hd : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hz
        have hypos : 0 < y := Nat.pos_of_ne_zero hy0
        have hle := Nat.le_of_dvd hypos hd
        omega
      rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1
      · rw [h1, if_pos (by norm_num : ((1 : ℤ) = 1))]; ring
      · rw [h1, if_neg (by norm_num : ¬(((-1 : ℤ)) = 1))]; ring
  calc 2 * (∑ y ∈ qrSet p, (y : ℤ))
      = ∑ y ∈ Finset.range p,
          2 * (if legendreSym p (y : ℤ) = 1 then (y : ℤ) else 0) := by
        unfold qrSet
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        by_cases h : legendreSym p (y : ℤ) = 1 <;> simp [h]
    _ = ∑ y ∈ Finset.range p, ((y : ℤ) + legendreSym p (y : ℤ) * (y : ℤ)) :=
        Finset.sum_congr rfl hpoint
    _ = (∑ y ∈ Finset.range p, (y : ℤ)) + WitnessHminus.wh_dirichletSum p := by
        rw [Finset.sum_add_distrib]
        rfl

/-! ## §2. Инъективность остатков и образ: ⟨b⟩ = QR -/

/-- Инъективность `i ↦ r_i = b^i mod p` на `range l` при `ord_p(b) = l`
(из `b^i = b^j` и `i ≤ j < l` следует `b^{j−i} = 1`, значит `l ∣ j−i`, значит `i = j`). -/
lemma r3_r_injOn_range (p b l : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0)
    (hord : orderOf (b : ZMod p) = l) :
    Set.InjOn (fun i => ConvS3Real.r3_r p b i) (Finset.range l : Set ℕ) := by
  have hstep : ∀ i j : ℕ, i ≤ j → i < l → j < l →
      (b : ZMod p) ^ i = (b : ZMod p) ^ j → i = j := by
    intro i j hij hi hj hcast
    have hsplit : (b : ZMod p) ^ j
        = (b : ZMod p) ^ i * (b : ZMod p) ^ (j - i) := by
      rw [← pow_add]
      congr 1
      omega
    have hdj : (b : ZMod p) ^ j ≠ 0 := pow_ne_zero j hb0
    have hd : (b : ZMod p) ^ (j - i) = 1 := by
      rw [hcast] at hsplit
      exact (mul_left_cancel₀ hdj (by rw [mul_one]; exact hsplit)).symm
    have hdvd : l ∣ j - i := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.mpr hd
    by_contra hne
    have hpos : 0 < j - i := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  intro i hi j hj h
  have hi' : i < l := by simpa using hi
  have hj' : j < l := by simpa using hj
  have hz : ((ConvS3Real.r3_r p b i : ℕ) : ZMod p)
      = ((ConvS3Real.r3_r p b j : ℕ) : ZMod p) :=
    congrArg (fun x : ℕ => (x : ZMod p)) h
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa [ConvS3Real.r3_r, ConvS3Real.r3_zmod_mod_natCast] using hz
  rcases le_total i j with hij | hji
  · exact hstep i j hij hi' hj' hpow
  · exact (hstep j i hji hj' hi' hpow.symm).symm

/-- **Образ остатков есть множество QR**: при `p ≡ 3 (mod 4)`, `3 < p`,
`p ∤ b`, `ord_p(b) = (p−1)/2` отображение `i ↦ b^i mod p` (i < l) пробегает
в точности квадратичные вычеты (мост из `GiriSurvey2.pow_half_image_qr`). -/
lemma image_r3_r_eq_qrSet (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (Finset.range ((p - 1) / 2)).image (fun i => ConvS3Real.r3_r p b i) = qrSet p := by
  have hbd : ¬ p ∣ b := by
    intro hd
    have h1 : p = 1 := hcop.symm.eq_one_of_dvd hd
    omega
  have hbase := GiriSurvey2.pow_half_image_qr p b hp4 hp hbd hord
  rw [qrSet_eq_chi2_filter p, ← hbase,
    image_Icc_one_eq_image_range ((p - 1) / 2) (fun k => b ^ (k - 1) % p)]
  apply Finset.image_congr
  intro i hi
  show ConvS3Real.r3_r p b i = b ^ (i + 1 - 1) % p
  rw [show i + 1 - 1 = i by omega]
  rfl

/-! ## §3. Главное: тождество остатков q = 2 — БЕЗУСЛОВНО -/

/-- ⭐ **ТОЖДЕСТВО ОСТАТКОВ (бывший «глубокий вход» §6(i)):**
для простого `p ≡ 3 (mod 4)`, `p ≥ 7` и `b` с `ord_p(b) = l = (p−1)/2`
        `2·R = p·(l − h₋(p))`,   `R = Σ_{i<l} (b^i mod p)`.
Доказательство: R = Σ_{QR}; 2Σ_{QR} = Σ y + Σ(y/p)y; Σ y = p·l;
Σ(y/p)y = −p·h₋ (целость суммы Дирихле). -/
theorem two_mul_giri_R_q2 (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp7 : 7 ≤ p)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    2 * GiriMean.giri_R p b ((p - 1) / 2)
      = (p : ℤ) * (((((p - 1) / 2 : ℕ)) : ℤ) - WitnessHminus.wh_hminus p) := by
  have hp5 : 5 ≤ p := by omega
  have hp3 : 3 < p := by omega
  have hbd : ¬ p ∣ b := by
    intro hd
    have h1 : p = 1 := hcop.symm.eq_one_of_dvd hd
    omega
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro hz
    exact hbd ((ZMod.natCast_eq_zero_iff b p).mp hz)
  have himg := image_r3_r_eq_qrSet p b hp4 hp3 hcop hord
  have hinj := r3_r_injOn_range p b ((p - 1) / 2) hb0 hord
  have hR : GiriMean.giri_R p b ((p - 1) / 2) = ∑ y ∈ qrSet p, (y : ℤ) := by
    unfold GiriMean.giri_R
    rw [← Finset.sum_image hinj, himg]
  have hsum := two_mul_qrSet_sum p
  have hD := wh_dirichletSum_eq_neg_mul_hminus p hp5
  have hT := sum_range_cast_eq p hp4
  rw [hR]
  rw [hT, hD] at hsum
  linarith [hsum]

/-- ⭐ **Mean value q = 2 — БЕЗУСЛОВНО:** `2·S = (b−1)(l − h₋)`. -/
theorem giri_S_q2_unconditional (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp7 : 7 ≤ p) (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    2 * GiriMean.giri_S p b ((p - 1) / 2)
      = ((b : ℤ) - 1) * (((((p - 1) / 2 : ℕ)) : ℤ) - WitnessHminus.wh_hminus p) :=
  GiriMean.giri_half_q2_of_hminus p b ((p - 1) / 2) hord
    (two_mul_giri_R_q2 p b hp4 hp7 hcop hord)

/-- ⭐ **Дисперсия цифр q = 2 (средняя форма) — БЕЗУСЛОВНО:**
`σ² = Q/l − ((b−1)(l−h₋)/(2l))²` при `ord_p(b) = l = (p−1)/2`. -/
theorem variance_q2_unconditional (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp7 : 7 ≤ p) (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    VarianceStart.variance ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b)
          / ((((p - 1) / 2 : ℕ)) : ℚ)
        - (((b : ℚ) - 1)
            * (((((p - 1) / 2 : ℕ)) : ℚ) - (WitnessHminus.wh_hminus p : ℚ))
            / (2 * ((((p - 1) / 2 : ℕ)) : ℚ))) ^ 2 := by
  have hl : ((((p - 1) / 2 : ℕ)) : ℚ) ≠ 0 := by
    have : 0 < (p - 1) / 2 := by omega
    exact_mod_cast (ne_of_gt this)
  exact VarianceStart.variance_half_q2_of_hminus p b ((p - 1) / 2) hord
    (two_mul_giri_R_q2 p b hp4 hp7 hcop hord) hl

/-! ## §4. Стыковка с variance_th1_goal: честно оставшийся вход

Сравнение двух выражений для σ² (при l = (p−1)/2, 4l² = (p−1)²):

  σ²(средняя форма) = Q/l − (b−1)²(l−h₋)²/(4l²),
  th1RHS           = T − (b−1)²h₋²/(4l²).

Они совпадают ⟺ Q = l·T + (b−1)²(l − 2h₋)/4.  Это ровно «дедекиндова часть»
Теоремы 1 статьи [A]; она фиксируется ниже как def-цель `th1Q_goal`, а
импликация доказана: `variance_th1_goal_of_th1Q`.  Для витрин p = 151, 43
она закрыта численно (§5). -/

/-- **Оставшийся вход (def-цель, БЕЗ sorry):** формула `Q = Σd²` для q = 2.
Эквивалентна заключению Теоремы 1 [A] при уже доказанном тождестве остатков;
её доказательство — «дедекиндова» часть статьи (ср. `VarianceStart.r3_sq_solve`
и `DedekindStart.dedekindSum_reciprocity`). -/
def th1Q_goal : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime], 3 < p → p % 4 = 3 → Nat.Coprime b p →
    orderOf (b : ZMod p) = (p - 1) / 2 →
    VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = ((((p - 1) / 2 : ℕ)) : ℚ) * VarianceStart.T b p
        + ((b : ℚ) - 1) ^ 2
          * (((((p - 1) / 2 : ℕ)) : ℚ) - 2 * (WitnessHminus.wh_hminus p : ℚ)) / 4

/-- **Стыковка:** из оставшегося входа `th1Q_goal` (формула Q) и уже
безусловного тождества остатков следует `VarianceStart.variance_th1_goal`
целиком (для всех p ≡ 3 mod 4, p ≥ 7, и всех b с ord_p(b) = (p−1)/2). -/
theorem variance_th1_goal_of_th1Q (h : th1Q_goal) :
    VarianceStart.variance_th1_goal := by
  intro p b hprime hp3 hp4 hcop hord
  haveI : Fact p.Prime := hprime
  have hp7 : 7 ≤ p := by omega
  have hvar := variance_q2_unconditional p b hp4 hp7 hcop hord
  have hQ := h p b hp3 hp4 hcop hord
  rw [hvar, hQ]
  unfold VarianceStart.th1RHS
  have hL : ((((p - 1) / 2 : ℕ)) : ℚ) ≠ 0 := by
    have : 0 < (p - 1) / 2 := by omega
    exact_mod_cast (ne_of_gt this)
  have hp2l : (p : ℚ) - 1 = 2 * ((((p - 1) / 2 : ℕ)) : ℚ) := by
    have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast := congrArg (fun n : ℕ => (n : ℚ)) hnat
    push_cast at hcast
    have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    linarith [hcast, hp1]
  rw [hp2l]
  field_simp
  ring

/-! ## §5. Витрины: p = 151, 43, 31, 7 -/

/-- `ord_151(10) = 75 = (151−1)/2`. -/
theorem orderOf_10_151 : orderOf (10 : ZMod 151) = 75 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 75)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- `ord_43(10) = 21 = (43−1)/2`. -/
theorem orderOf_10_43 : orderOf (10 : ZMod 43) = 21 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 21)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- Тождество остатков p = 151, b = 10 — через ОБЩУЮ теорему §3:
`2R = 151·(75 − h₋(151))`. -/
theorem v151_rest_identity :
    2 * GiriMean.giri_R 151 10 75
      = (151 : ℤ) * ((75 : ℤ) - WitnessHminus.wh_hminus 151) :=
  two_mul_giri_R_q2 151 10 (by norm_num) (by norm_num) (by norm_num) orderOf_10_151

/-- Тождество остатков p = 43, b = 10 — через общую теорему. -/
theorem v43_rest_identity :
    2 * GiriMean.giri_R 43 10 21
      = (43 : ℤ) * ((21 : ℤ) - WitnessHminus.wh_hminus 43) :=
  two_mul_giri_R_q2 43 10 (by norm_num) (by norm_num) (by norm_num) orderOf_10_43

/-- Тождество остатков p = 31, b = 10 — через общую теорему (ср. decide-версию
`GiriLinked.giri_p31_b10_rest_classNumber`). -/
theorem v31_rest_identity :
    2 * GiriMean.giri_R 31 10 15
      = (31 : ℤ) * ((15 : ℤ) - WitnessHminus.wh_hminus 31) :=
  two_mul_giri_R_q2 31 10 (by norm_num) (by norm_num) (by norm_num)
    GiriLinked.giri_orderOf_10_31

/-- Тождество остатков p = 7, b = 2 — через общую теорему (ср. decide-версию
`GiriMean.giri_p7_b2_rest`). -/
theorem v7_rest_identity :
    2 * GiriMean.giri_R 7 2 3 = (7 : ℤ) * ((3 : ℤ) - WitnessHminus.wh_hminus 7) :=
  two_mul_giri_R_q2 7 2 (by norm_num) (by norm_num) (by decide) GiriMean.giri_orderOf_2_7

-- ============================================================
-- p = 151, b = 10: σ² = 5046/625 — безусловно, дважды
-- ============================================================

/-- σ² = 5046/625 для p = 151, b = 10 (сборка из variance_start). -/
theorem v151_variance_value : VarianceStart.variance 75 (ConvS3Real.r3_d 151 10) = 5046 / 625 :=
  VarianceStart.v151_variance_r3d

/-- Тело цели `variance_th1_goal` для p = 151, b = 10: `σ² = th1RHS 151 10`. -/
theorem v151_variance_th1_body :
    VarianceStart.variance ((151 - 1) / 2) (ConvS3Real.r3_d 151 10)
      = VarianceStart.th1RHS 151 10 := by
  rw [show (151 - 1) / 2 = 75 by norm_num]
  rw [VarianceStart.v151_variance_r3d, VarianceStart.th1RHS_151]

/-- Тот же факт, но через НОВУЮ общую цепочку (§3): из средней формы
+ численное Q.  Независимая сверка обеих дорог. -/
theorem v151_variance_uncond_num :
    VarianceStart.variance 75 (ConvS3Real.r3_d 151 10) = 5046 / 625 := by
  have h := variance_q2_unconditional 151 10 (by norm_num) (by norm_num)
    (by norm_num) orderOf_10_151
  rw [h]
  have hQ : VarianceStart.digitSumSq 75 (ConvS3Real.r3_d 151 10) = 1854 := by
    rw [VarianceStart.digitSumSq_congr 75 VarianceStart.v151_d_eq_r3d, VarianceStart.v151_Q]
  rw [hQ, VarianceStart.hminus_151]
  norm_num

/-- Оставшийся вход `th1Q_goal` в точке витрины p = 151, b = 10 — замкнут. -/
theorem th1Q_at_151 :
    VarianceStart.digitSumSq 75 (ConvS3Real.r3_d 151 10)
      = (75 : ℚ) * VarianceStart.T 10 151
        + ((10 : ℚ) - 1) ^ 2 * (75 - 2 * (WitnessHminus.wh_hminus 151 : ℚ)) / 4 := by
  have hQ : VarianceStart.digitSumSq 75 (ConvS3Real.r3_d 151 10) = 1854 := by
    rw [VarianceStart.digitSumSq_congr 75 VarianceStart.v151_d_eq_r3d, VarianceStart.v151_Q]
  rw [hQ, VarianceStart.T_10_151, VarianceStart.hminus_151]
  norm_num

-- ============================================================
-- p = 43, b = 10: σ² = 388/49
-- ============================================================

/-- Тело цели `variance_th1_goal` для p = 43, b = 10: `σ² = th1RHS 43 10`. -/
theorem v43_variance_th1_body :
    VarianceStart.variance ((43 - 1) / 2) (ConvS3Real.r3_d 43 10)
      = VarianceStart.th1RHS 43 10 := by
  rw [show (43 - 1) / 2 = 21 by norm_num]
  rw [VarianceStart.v43_variance_r3d, VarianceStart.th1RHS_43]

/-- σ² = 388/49 для p = 43, b = 10 через новую цепочку (§3) + численное Q. -/
theorem v43_variance_uncond_num :
    VarianceStart.variance 21 (ConvS3Real.r3_d 43 10) = 388 / 49 := by
  have h := variance_q2_unconditional 43 10 (by norm_num) (by norm_num)
    (by norm_num) orderOf_10_43
  rw [h]
  have hQ : VarianceStart.digitSumSq 21 (ConvS3Real.r3_d 43 10) = 552 := by
    rw [VarianceStart.digitSumSq_congr 21 VarianceStart.v43_d_eq_r3d, VarianceStart.v43_Q]
  rw [hQ, WitnessSumHalf.wsh_hminus43]
  norm_num

/-- Оставшийся вход `th1Q_goal` в точке витрины p = 43, b = 10 — замкнут. -/
theorem th1Q_at_43 :
    VarianceStart.digitSumSq 21 (ConvS3Real.r3_d 43 10)
      = (21 : ℚ) * VarianceStart.T 10 43
        + ((10 : ℚ) - 1) ^ 2 * (21 - 2 * (WitnessHminus.wh_hminus 43 : ℚ)) / 4 := by
  have hQ : VarianceStart.digitSumSq 21 (ConvS3Real.r3_d 43 10) = 552 := by
    rw [VarianceStart.digitSumSq_congr 21 VarianceStart.v43_d_eq_r3d, VarianceStart.v43_Q]
  rw [hQ, VarianceStart.T_10_43, WitnessSumHalf.wsh_hminus43]
  norm_num

-- ============================================================
-- p = 7, b = 2: σ² = 2/9; p = 31: mean value через общую теорему
-- ============================================================

/-- σ² = 2/9 для p = 7, b = 2 — через новую цепочку (§3). -/
theorem v7_variance_uncond_num :
    VarianceStart.variance 3 (ConvS3Real.r3_d 7 2) = 2 / 9 := by
  have h := variance_q2_unconditional 7 2 (by norm_num) (by norm_num)
    (by decide) GiriMean.giri_orderOf_2_7
  rw [h]
  have hQ : VarianceStart.digitSumSq 3 (ConvS3Real.r3_d 7 2) = 1 := by
    norm_num [VarianceStart.digitSumSq, ConvS3Real.r3_d, ConvS3Real.r3_r]
  rw [hQ, WitnessHminus.wh_hminus7]
  norm_num

/-- Mean value p = 31, b = 10 через общую теорему: `2S = 9·(15 − h₋(31))`
(ср. численное `GiriLinked.giri_p31_b10_value`: S = 54). -/
theorem v31_mean_uncond :
    2 * GiriMean.giri_S 31 10 15
      = ((10 : ℤ) - 1) * ((15 : ℤ) - WitnessHminus.wh_hminus 31) :=
  giri_S_q2_unconditional 31 10 (by norm_num) (by norm_num) (by norm_num)
    GiriLinked.giri_orderOf_10_31

end VarianceFinal
