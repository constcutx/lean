import Mathlib
import giri_survey

/-!
# giri_survey2.lean — SURVEY-THM234: цифровые суммы Girstmair (arXiv:2509.21094, §5)

Разведка и формализация §5 «Digit expansions» обзора K. Girstmair,
«Power residues, digit expansions and relative class numbers», arXiv:2509.21094v1.

## Дословные формулировки §5 (текст ath/docs/references/girstmair_2509.21094.txt)

Обстановка: `p ≡ 3 mod 4`, `p > 3`, `b ≥ 2`, `p ∤ b`; `d = ord_p(b)`, `g` — первообразный
корень, `b_j = (g^{2j})_p`; цифры `a_k^(j) = θ_b(b_j·b^{k−1})` (формула (18)),
`θ_b(k) = (b·(k)_p − (b·k)_p)/p` (6), период длины `d`.

* **Theorem 2 (19)**: `b` — квадратичный невычет, `b_j = (g^{2j})_p`, `j = 0,…, (p−1)/d − 1`,
  `S_j = a_1^(j) + a_3^(j) + … + a_{d−1}^(j)` (сумма цифр с нечётными индексами).
  Тогда  `S_0 + S_1 + … + S_{(p−1)/d−1} = (b−1)(p−1)/4 − (b+1)h₂⁻/2`.  (19)
* **Primitive-root случай (20)**: если `b` — первообразный корень (`d = p−1`), то
  `a_1 + a_3 + … + a_{p−2} = (b−1)(p−1)/4 − (b+1)h₂⁻/2`.  (20)
  (Отсюда + (7) `θ_b(k)+θ_b(p−k)=b−1` выводится (5):
  `(a₂+a₄+…+a_{p−1}) − (a₁+a₃+…+a_{p−2}) = (b+1)h`.)
* **Theorem 3 (21)**: `b` — квадратичный вычет, `b_j = (g^{2j})_p`, `j = 0,…,(p−1)/(2d)−1`,
  `S_j` — сумма ВСЕХ цифр периода `b_j/p`. Тогда
  `S_0 + S_1 + … + S_{(p−1)/(2d)−1} = (b−1)(p−1)/4 − (b−1)h₂⁻/2`.  (21)
  Спецслучай `⟨b⟩ = H`, `d = (p−1)/2`: `S_0 = (b−1)(p−1)/4 − (b−1)h₂⁻/2` ([7], [13]).
* **Theorem 4 (22)**: `p ≡ 3 mod 4`, `p > 3`, `b ≥ 2`, `p ∤ b`, `b` чётно и `ord_p(b) = (p−1)/2`.
  Тогда для периода `(a_1,…,a_{(p−1)/2})` числа `1/p`:
  `|{k : a_k ≤ b/2 − 1}| − |{k : a_k ≥ b/2}| = (2 − χ₂(2))·h₂⁻`.  (22)

Ключ и статьи, и этой формализации: во всех трёх случаях левая часть равна `S_C^(b)`
сумме `θ_b` по квадратичным вычетам (классу `H = C`), после чего применяется (12)
`S_C^(b) = (b−1)(p−1)/4 − (b−χ₂(b))h₂⁻/2` (в `giri_survey.lean` — теоремы
`giri_core_p`, `giri_thm1_q2`, `giri_q2_deviation`).

## Что формализовано здесь (0 sorry/axiom/admit)

Положено `h2 p := −B_{χ₂}` — это и есть `h₂⁻` (для `p ≡ 3 mod 4` — целое `= classNumber`,
см. `giri_linked.lean`: `giri_Bchi = −classNumber`); теоремы записаны в форме
с `Bchi`/`h2` — алгебраически эквивалентной формулам (19)–(22) с `h₂⁻`.

* `dig p b k = θ_b(b^{k−1})` — цифра (18) при `b_j = 1`; агрегаты `digSum`, `oddDigSum`,
  `evenDigSum`, `altDigSum`.
* `pow_mod_mem_Icc`, `zmod_pow_ne_zero`, `card_Icc_one` — техническая база.
* `chi2_pow`, `chi2_pow_mod`, `chi2_neg_one` (`p ≡ 3 (mod 4) ⟹ χ₂(−1) = −1`),
  `chi2_primroot` (**первообразный корень ⟹ χ₂(b) = −1**).
* `sum_pow_dig` — переиндексация `Σ_{k=1}^{p−1} f(b^{k−1} mod p) = Σ_{y=1}^{p−1} f(y)`
  для первообразного корня `b` (через `orderOf b = p−1`).
* `digSum_eq_Tsum`, `altDigSum_eq_Atheta` — полная и знакопеременная суммы цифр равны
  `Tsum` и `Atheta(χ₂)` (знак `(−1)^{k−1} = χ₂(b^{k−1})`).
* `two_oddDigSum`, `evenDigSum_sub_odd` — расщепления `2·odd = digSum + alt`,
  `even − odd = −alt` (чисто комбинаторные, без гипотез).
* `Atheta_primroot`, `primroot_odd_eq_Sqr` — `Σ_{нечёт} θ = S_QR` (главный мост
  доказательства Theorem 2), `Atheta(χ₂) = (b+1)·B_{χ₂}`.
* ⭐ `primroot_odd_digit_sum` — **(20)**.
* ⭐ `primroot_even_sub_odd` — **(5)**.
* `card_qr` — `|QR ∩ [1,p−1]| = (p−1)/2` (для `p ≡ 3 mod 4`, отражение `y ↦ p−y`).
* ⭐ `qr_half_digit_sum` — **Theorem 3 в спецслучае `d = (p−1)/2`**.

## Что не формализовано (план)

**ОБНОВЛЕНО (SURVEY2-CONT, 2026-09-11): пункты 1 и 2 ниже ЗАКРЫТЫ — см. §8
(`thm4_card_deviation` — Theorem 4 (22)), §9 (`thm2_general` — Theorem 2 (19))
и §10 (`thm3_general` — Theorem 3 (21)); остаётся только мост (пункт 3).**

1. ~~**Theorem 2/3 в общей форме**~~ (репы `b_j = g^{2j}`, `j < (p−1)/d`): нужен слой
   «дискретный логарифм + разложение G по подгруппе ⟨b⟩» (`e = (p−1)/d` нечётно для
   невычета; биекция `(j,k) ↦ b_j·b^{k−1} mod p` на `H`), после чего `Σ_j S_j = S_QR`
   и формулы (19)/(21) — дословные следствия `giri_q2_deviation`. Численно агрегаты
   `Σ_j S_j = S_QR` подтверждены для всех `p < 140`, `b < 30` — 0 расхождений.
2. **Theorem 4 (22)**: точная цель в Lean:
   `((s.filter (fun k => dig p b k ≤ b/2 - 1)).card : ℂ)
      − ((s.filter (fun k => b/2 ≤ dig p b k)).card : ℂ)
      = (2 − chi2 p (2 : ZMod p)) * h2 p`, `s = Icc 1 ((p−1)/2)`, `b` чётно,
   `orderOf (b : ZMod p) = (p−1)/2`. Нужны: `card_qr` (есть) + перенос счёта цифр по
   биекции `k ↦ b^{k−1} mod p` на QR (как в `qr_half_digit_sum`) + арифметика
   `2·θ_b(j) ≤ b−2 ↔ 2j < p`, `b/2 ≤ θ_b(j) ↔ p ≤ 2j` (для `b = 2c`:
   `θ_b(j) = 2cj/p`, `(2cj)/p < c ↔ 2j < p`) + `Sqr p 2 = #{j ∈ QR : p ≤ 2j}` + (12)
   при `b = 2`. Численно (22) подтверждена для всех простых `7 ≤ p < 300` и чётных
   `b < 200` с `ord_p(b) = (p−1)/2` — 0 расхождений.
3. **Мост к x_alt_convolve.lean**: `evenDigSum − oddDigSum = −Σ_{i<p−1} (−1)^i d_i`,
   `d_i = ⌊b·(b^i mod p)/p⌋ = ConvS3Real.r3_d p b i`; `XAltConvolve.xac_main` даёт
   `Σ_i (−1)^i d_i = −(b+1)·XAltHminus.hminus p` (при `p ≥ 7`, `p ≡ 3 mod 4`,
   `b` — первообразный корень), т.е. `evenDigSum − oddDigSum = (b+1)·hminus p` —
   в точности `primroot_even_sub_odd` с `h2 = hminus` (связь `B_{χ₂} = −dirichletSum/p`,
   ср. `xac_bridge_S` + `xac_hminus`). Литеральное `h2 p = XAltHminus.hminus p`
   требует сборки `conv_s4.olean`/`x_alt_convolve.olean` (сейчас отсутствуют) —
   оставлено планом; содержательный мост `(b+1)·h₂⁻` доказан здесь.

## Численная проверка (python3, вне Lean)

* `Σ_j S_j = S_QR` (Thm 2/3 в общей форме): все простые `7 ≤ p < 140`, `2 ≤ b < 30` — 0 расхождений.
* (20), χ₂(b) = −1, (5): `7 ≤ p < 200`, `2 ≤ b < 40`, `b` первообразный — 0 расхождений.
* Thm 3 спецслучай `d = (p−1)/2`: `7 ≤ p < 200`, `b < 60` (QR) — 0 расхождений.
* Thm 4 (22): `7 ≤ p < 300`, чётные `b < 200`, `ord_p(b) = (p−1)/2` — 0 расхождений.

Компиляция (cwd = ath/lean):
`lake env lean -o .lake/build/lib/lean/giri_survey2.olean giri_survey2.lean`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators

namespace GiriSurvey2

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ: цифры периода 1/p в базе b и их агрегаты
-- ============================================================

/-- `k`-я цифра периода `1/p` в базе `b`: `a_k = θ_b(b^{k−1})` (формула (18) обзора
при `b_j = 1`; `θ_b` периодична mod `p`, так что для первообразного `b` это полный
период `k = 1,…,p−1`, а для `⟨b⟩` порядка `d` — период длины `d`). -/
def dig (p b k : ℕ) : ℕ := GiriSurvey.theta p b (b ^ (k - 1) % p)

/-- Полная сумма цифр периода: `Σ_{k=1}^{p−1} a_k`. -/
def digSum (p b : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 (p - 1), dig p b k

/-- Сумма цифр с нечётными индексами: `S = a_1 + a_3 + …` (величина `S_0` из Thm 2). -/
def oddDigSum (p b : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k => k % 2 = 1), dig p b k

/-- Сумма цифр с чётными индексами: `a_2 + a_4 + …`. -/
def evenDigSum (p b : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k => k % 2 = 0), dig p b k

/-- Знакопеременная сумма цифр `Σ (−1)^{k−1} a_k`; для первообразного `b` равна
`Σ χ₂(y)·θ_b(y) = Atheta(χ₂)` (знак = χ₂(b^{k−1})). -/
def altDigSum (p b : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (p - 1), (-1 : ℂ) ^ (k - 1) * (dig p b k : ℂ)

/-- `h₂⁻` в форме `−B_{χ₂}` (для `p ≡ 3 mod 4` это целое число классов `h(−p)`,
ср. `GiriLinked.giri_Bchi_eq_classNumber`); формулы (19)–(22) записаны с `h2`. -/
def h2 (p : ℕ) [Fact p.Prime] : ℂ := -GiriSurvey.Bchi p (GiriSurvey.chi2 p)

-- ============================================================
-- §2. ТЕХНИЧЕСКАЯ БАЗА
-- ============================================================

/-- Степень ненулевого элемента `ZMod p` ненулевая (поле). -/
lemma zmod_pow_ne_zero (p : ℕ) [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0) (n : ℕ) :
    b ^ n ≠ 0 :=
  ((isUnit_iff_ne_zero.mpr hb).pow n).ne_zero

/-- `b^{k−1} mod p ∈ {1,…,p−1}` при `(b : ZMod p) ≠ 0`. -/
lemma pow_mod_mem_Icc (p b k : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0) :
    b ^ (k - 1) % p ∈ Finset.Icc 1 (p - 1) := by
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hne : b ^ (k - 1) % p ≠ 0 := by
    intro hz
    have h1 : (((b ^ (k - 1) % p : ℕ)) : ZMod p) = 0 := by
      rw [hz]
      norm_num
    have h2 : (((b ^ (k - 1) % p : ℕ)) : ZMod p) = (b : ZMod p) ^ (k - 1) := by
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_pow]
    exact zmod_pow_ne_zero p hb0 (k - 1) (by rw [← h2]; exact h1)
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, ?_⟩
  have := Nat.mod_lt (b ^ (k - 1)) hp0
  omega

/-- `(Finset.Icc 1 n).card = n` (локальная замена отсутствующей `Finset.card_Icc`). -/
lemma card_Icc_one (n : ℕ) : (Finset.Icc 1 n).card = n := by
  have hset : Finset.Icc 1 n = (Finset.range n).image (fun k => k + 1) := by
    ext m
    constructor
    · intro hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_image]
      exact ⟨m - 1, by rw [Finset.mem_range]; omega, by omega⟩
    · intro hm
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, hkm⟩ := hm
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      rw [← hkm]
      omega
  rw [hset, Finset.card_image_of_injOn (f := fun k => k + 1)
    (fun a _ b _ h => Nat.succ.inj h), Finset.card_range]

/-- `χ₂(x^n) = χ₂(x)^n`. -/
lemma chi2_pow (p : ℕ) [Fact p.Prime] (x : ZMod p) (n : ℕ) :
    GiriSurvey.chi2 p (x ^ n) = GiriSurvey.chi2 p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, map_mul, ih]

/-- `χ₂(b^n mod p) = χ₂(b)^n`. -/
lemma chi2_pow_mod (p b n : ℕ) [Fact p.Prime] :
    GiriSurvey.chi2 p (((b ^ n % p : ℕ)) : ZMod p) =
      GiriSurvey.chi2 p (b : ZMod p) ^ n := by
  rw [GiriSurvey.zmod_mod_natCast p (b ^ n), Nat.cast_pow, chi2_pow p (b : ZMod p) n]

/-- `p ≡ 3 (mod 4) ⟹ χ₂(−1) = −1`. -/
lemma chi2_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    GiriSurvey.chi2 p (-1 : ZMod p) = -1 := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp4
    norm_num at hp4
  have hodd : Odd ((p - 1) / 2) := by
    refine ⟨(p - 3) / 4, ?_⟩
    omega
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hneg0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h1
    have hc := congrArg (fun t : ZMod p => t + 1) h1
    rw [neg_add_cancel] at hc
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have h5 : ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by
        push_cast
        ring
      rw [h5]
      exact hc.symm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hpge : 2 ≤ p := (Fact.out : p.Prime).two_le
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
    omega
  rw [GiriSurvey.chi2_apply, quadraticChar_eq_pow_of_char_ne_two hF hneg0]
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard]
  have hpp : p / 2 = (p - 1) / 2 := by omega
  rw [hpp, hodd.neg_one_pow]
  rw [if_neg hne]
  try norm_num

/-- **Первообразный корень всегда квадратичный невычет**: `χ₂(b) = −1`. -/
lemma chi2_primroot (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : 3 < p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    GiriSurvey.chi2 p (b : ZMod p) = -1 := by
  have hpodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨t, ht⟩
    omega
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h0
    have h1 : (b : ZMod p) ^ (p - 1) = 0 := by
      rw [h0, zero_pow (by omega : p - 1 ≠ 0)]
    have h2 : (b : ZMod p) ^ (p - 1) = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    rw [h2] at h1
    exact zero_ne_one h1.symm
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hpp : p / 2 = (p - 1) / 2 := by omega
  have hneq : (b : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
    intro h1
    have hdvd : orderOf (b : ZMod p) ∣ (p - 1) / 2 :=
      orderOf_dvd_iff_pow_eq_one.mpr h1
    have hpos : 0 < (p - 1) / 2 := by omega
    have hle : orderOf (b : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd hpos hdvd
    rw [hord] at hle
    omega
  rw [GiriSurvey.chi2_apply, quadraticChar_eq_pow_of_char_ne_two hF hb0]
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard, hpp]
  rw [if_neg hneq]
  try norm_num

-- ============================================================
-- §3. ПЕРЕИНДЕКСАЦИЯ k ↦ b^{k−1} mod p (первообразный корень)
-- ============================================================

/-- **Биективность степеней первообразного корня**: если `orderOf (b : ZMod p) = p−1`,
то `Σ_{k=1}^{p−1} f(b^{k−1} mod p) = Σ_{y=1}^{p−1} f(y)` — ядро перехода
«цифры = θ_b на классе» (ср. доказательство Thm 2: «the numbers run through all
elements of H»). -/
lemma sum_pow_dig (p b : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0)
    (hord : orderOf (b : ZMod p) = p - 1) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ k ∈ Finset.Icc 1 (p - 1), f (b ^ (k - 1) % p)) =
      ∑ y ∈ Finset.Icc 1 (p - 1), f y := by
  classical
  set s : Finset ℕ := Finset.Icc 1 (p - 1) with hs
  have hmem : ∀ k ∈ s, b ^ (k - 1) % p ∈ s := by
    intro k hk
    rw [hs] at hk ⊢
    exact pow_mod_mem_Icc p b k hb0
  have hinj : ∀ k ∈ s, ∀ k' ∈ s, b ^ (k - 1) % p = b ^ (k' - 1) % p → k = k' := by
    intro k hk k' hk' heq
    rw [hs] at hk hk'
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    rcases Finset.mem_Icc.mp hk' with ⟨hk1', hk2'⟩
    have hcast : (b : ZMod p) ^ (k - 1) = (b : ZMod p) ^ (k' - 1) := by
      have h1 : (((b ^ (k - 1) % p : ℕ)) : ZMod p) = (b : ZMod p) ^ (k - 1) := by
        rw [GiriSurvey.zmod_mod_natCast, Nat.cast_pow]
      have h2 : (((b ^ (k' - 1) % p : ℕ)) : ZMod p) = (b : ZMod p) ^ (k' - 1) := by
        rw [GiriSurvey.zmod_mod_natCast, Nat.cast_pow]
      rw [← h1, heq, h2]
    rcases le_total k k' with hle | hle
    · have hd : (b : ZMod p) ^ (k' - 1 - (k - 1)) = 1 := by
        have hfac : (b : ZMod p) ^ (k' - 1)
            = (b : ZMod p) ^ (k - 1) * (b : ZMod p) ^ (k' - 1 - (k - 1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hcast
        have h1 : (b : ZMod p) ^ (k - 1) * 1
            = (b : ZMod p) ^ (k - 1) * (b : ZMod p) ^ (k' - 1 - (k - 1)) := by
          rw [mul_one]
          exact hcast
        exact (mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (k - 1)) h1).symm
      have hdvd : p - 1 ∣ k' - 1 - (k - 1) := by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd
      have hzero : k' - 1 - (k - 1) = 0 := by
        by_contra hne
        have hpos : 0 < k' - 1 - (k - 1) := by omega
        have := Nat.le_of_dvd hpos hdvd
        omega
      omega
    · have hd : (b : ZMod p) ^ (k - 1 - (k' - 1)) = 1 := by
        have hfac : (b : ZMod p) ^ (k - 1)
            = (b : ZMod p) ^ (k' - 1) * (b : ZMod p) ^ (k - 1 - (k' - 1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hcast
        have h1 : (b : ZMod p) ^ (k' - 1) * (b : ZMod p) ^ (k - 1 - (k' - 1))
            = (b : ZMod p) ^ (k' - 1) * 1 := by
          rw [mul_one]
          exact hcast
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (k' - 1)) h1
      have hdvd : p - 1 ∣ k - 1 - (k' - 1) := by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd
      have hzero : k - 1 - (k' - 1) = 0 := by
        by_contra hne
        have hpos : 0 < k - 1 - (k' - 1) := by omega
        have := Nat.le_of_dvd hpos hdvd
        omega
      omega
  have hcard : (s.image (fun k => b ^ (k - 1) % p)).card = s.card :=
    Finset.card_image_of_injOn (fun k hk k' hk' h => hinj k hk k' hk' h)
  have hcard_s : s.card = p - 1 := by
    rw [hs, card_Icc_one (p - 1)]
  have himg : s.image (fun k => b ^ (k - 1) % p) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k hk
    · rw [hcard_s, hcard, hcard_s]
  have hinj' : Set.InjOn (fun k => b ^ (k - 1) % p) ↑s :=
    fun a ha b hb h => hinj a ha b hb h
  rw [← Finset.sum_image (g := fun k => b ^ (k - 1) % p) hinj', himg]

-- ============================================================
-- §4. THETA-СУММЫ ЦИФР: Σ a_k = Tsum, Σ(−1)^{k−1} a_k = Atheta(χ₂)
-- ============================================================

/-- Для первообразного `b`: полная сумма цифр периода равна `Tsum = Σ θ_b(y)`
(и, по `GiriSurvey.sum_theta_total`, `(b−1)(p−1)/2`). -/
lemma digSum_eq_Tsum (p b : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (digSum p b : ℂ) = GiriSurvey.Tsum p b := by
  unfold digSum dig GiriSurvey.Tsum
  rw [Nat.cast_sum]
  exact sum_pow_dig p b hb0 hord (fun y => (GiriSurvey.theta p b y : ℂ))

/-- Для первообразного `b`: `Σ_k (−1)^{k−1} a_k = Σ_y χ₂(y)·θ_b(y) = Atheta(χ₂)`
(поскольку `(−1)^{k−1} = χ₂(b^{k−1})` и степени `b` пробегают все `y`). -/
lemma altDigSum_eq_Atheta (p b : ℕ) [Fact p.Prime] (hp : 3 < p) (hbd : ¬ p ∣ b)
    (hord : orderOf (b : ZMod p) = p - 1) :
    altDigSum p b = GiriSurvey.Atheta p b (GiriSurvey.chi2 p) := by
  have hp2 : p ≠ 2 := by omega
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hchi_b : GiriSurvey.chi2 p (b : ZMod p) = -1 := chi2_primroot p b hp2 hp hord
  have hper : ∀ k ∈ Finset.Icc 1 (p - 1),
      (-1 : ℂ) ^ (k - 1) * (dig p b k : ℂ)
        = (GiriSurvey.theta p b (b ^ (k - 1) % p) : ℂ)
            * GiriSurvey.chi2 p (((b ^ (k - 1) % p : ℕ)) : ZMod p) := by
    intro k _
    rw [chi2_pow_mod p b (k - 1), hchi_b]
    unfold dig
    ring
  unfold altDigSum GiriSurvey.Atheta
  rw [Finset.sum_congr rfl hper]
  exact sum_pow_dig p b hb0 hord
    (fun y => (GiriSurvey.theta p b y : ℂ) * GiriSurvey.chi2 p (y : ZMod p))

-- ============================================================
-- §5. РАСЩЕПЛЕНИЕ ЧЁТНЫХ/НЕЧЁТНЫХ (чистая комбинаторика, без гипотез)
-- ============================================================

/-- Для `1 ≤ k`: `(−1)^(k−1) = 1` при нечётном `k` и `= −1` при чётном `k` (явные
вычисления без Even/Odd-свидетелей). -/
lemma neg_one_pow_odd (k : ℕ) (hk : k % 2 = 1) : (-1 : ℂ) ^ (k - 1) = 1 := by
  have hk3 : k - 1 = 2 * (k / 2) := by omega
  rw [hk3, pow_mul]
  norm_num

lemma neg_one_pow_even (k : ℕ) (hk1 : 1 ≤ k) (hk : k % 2 = 0) :
    (-1 : ℂ) ^ (k - 1) = -1 := by
  have hk2 : k = 2 * (k / 2) := by omega
  have hk3 : k - 1 = 2 * (k / 2 - 1) + 1 := by omega
  rw [hk3, pow_succ, pow_mul]
  norm_num

/-- `2·(сумма по нечётным индексам) = (полная сумма) + (знакопеременная сумма)`. -/
lemma two_oddDigSum (p b : ℕ) :
    2 * (oddDigSum p b : ℂ) = (digSum p b : ℂ) + altDigSum p b := by
  have hodd : (oddDigSum p b : ℂ)
      = ∑ k ∈ Finset.Icc 1 (p - 1), (if k % 2 = 1 then (dig p b k : ℂ) else 0) := by
    unfold oddDigSum
    rw [Nat.cast_sum, Finset.sum_filter]
  rw [hodd]
  unfold digSum altDigSum
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  by_cases h : k % 2 = 1
  · have hpow : (-1 : ℂ) ^ (k - 1) = 1 := neg_one_pow_odd k h
    rw [if_pos h, hpow]
    ring
  · have hz : k % 2 = 0 := by omega
    have hpow : (-1 : ℂ) ^ (k - 1) = -1 := neg_one_pow_even k hk1 hz
    rw [if_neg h, hpow]
    ring

/-- `(сумма по чётным) − (сумма по нечётным) = −(знакопеременная сумма)`. -/
lemma evenDigSum_sub_odd (p b : ℕ) :
    (evenDigSum p b : ℂ) - (oddDigSum p b : ℂ) = -altDigSum p b := by
  have heven : (evenDigSum p b : ℂ)
      = ∑ k ∈ Finset.Icc 1 (p - 1), (if k % 2 = 0 then (dig p b k : ℂ) else 0) := by
    unfold evenDigSum
    rw [Nat.cast_sum, Finset.sum_filter]
  have hodd : (oddDigSum p b : ℂ)
      = ∑ k ∈ Finset.Icc 1 (p - 1), (if k % 2 = 1 then (dig p b k : ℂ) else 0) := by
    unfold oddDigSum
    rw [Nat.cast_sum, Finset.sum_filter]
  rw [heven, hodd]
  unfold altDigSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  by_cases h : k % 2 = 1
  · have hz : ¬ k % 2 = 0 := by omega
    have hpow : (-1 : ℂ) ^ (k - 1) = 1 := neg_one_pow_odd k h
    rw [if_neg hz, if_pos h, hpow]
    ring
  · have hz : k % 2 = 0 := by omega
    have hpow : (-1 : ℂ) ^ (k - 1) = -1 := neg_one_pow_even k hk1 hz
    rw [if_pos hz, if_neg h, hpow]
    ring

-- ============================================================
-- §6. ГЛАВНЫЕ ТЕОРЕМЫ: (20), (5), мост S_QR
-- ============================================================

/-- Для первообразного `b`: `Atheta(χ₂) = (b+1)·B_{χ₂}` (так как `χ₂(b) = −1`). -/
lemma Atheta_primroot (p b : ℕ) [Fact p.Prime] (hbd : ¬ p ∣ b)
    (hchi : GiriSurvey.chi2 p (b : ZMod p) = -1) :
    GiriSurvey.Atheta p b (GiriSurvey.chi2 p)
      = ((b : ℂ) + 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) := by
  have h := GiriSurvey.giri_thm1_core p b hbd (GiriSurvey.chi2 p)
  rw [hchi] at h
  have h' : (b : ℂ) - ((-1 : ℂ))⁻¹ = (b : ℂ) + 1 := by norm_num
  rw [h'] at h
  exact h

/-- **Мост Theorem 2**: для первообразного `b` сумма цифр с нечётными индексами равна
сумме `θ_b` по квадратичным вычетам: `Σ_{нечёт} a_k = S_QR` (в статье — «this sum
equals S_C^(b)»; далее (12) даёт (20)). -/
theorem primroot_odd_eq_Sqr (p b : ℕ) [Fact p.Prime] (hp : 3 < p) (hbd : ¬ p ∣ b)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (oddDigSum p b : ℂ) = (GiriSurvey.Sqr p b : ℂ) := by
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have h2o := two_oddDigSum p b
  have hT := digSum_eq_Tsum p b hb0 hord
  have hA := altDigSum_eq_Atheta p b hp hbd hord
  have hSplit := GiriSurvey.Tsum_eq_Sqr_add_Sqnr p b
  have hAsplit := GiriSurvey.Atheta_q2_split p b hbd
  have hmain : 2 * (oddDigSum p b : ℂ) = 2 * (GiriSurvey.Sqr p b : ℂ) := by
    rw [h2o, hT, hA, hSplit, hAsplit]
    ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hmain

/-- ⭐ **(20) обзора**: для простого `p ≡ 3 (mod 4)`, `p > 3`, первообразного корня `b`
сумма цифр периода `1/p` с нечётными индексами равна
`a_1 + a_3 + … + a_{p−2} = (b−1)(p−1)/4 − (b+1)h₂⁻/2`, где `h₂⁻ = h2 p = −B_{χ₂}`. -/
theorem primroot_odd_digit_sum (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hb2 : 2 ≤ b) (hbd : ¬ p ∣ b) (hord : orderOf (b : ZMod p) = p - 1) :
    (oddDigSum p b : ℂ)
      = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 - ((b : ℂ) + 1) * h2 p / 2 := by
  have hp2 : p ≠ 2 := by omega
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hchi : GiriSurvey.chi2 p (b : ZMod p) = -1 := chi2_primroot p b hp2 hp hord
  have htwo := two_oddDigSum p b
  have hdig := digSum_eq_Tsum p b hb0 hord
  have halt := altDigSum_eq_Atheta p b hp hbd hord
  have hT : GiriSurvey.Tsum p b = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 2 := by
    have h := GiriSurvey.sum_theta_total p b hbd
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    rw [mul_comm]
    exact h
  have hA : GiriSurvey.Atheta p b (GiriSurvey.chi2 p)
      = ((b : ℂ) + 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) :=
    Atheta_primroot p b hbd hchi
  have hgoal : (oddDigSum p b : ℂ)
      = (((b : ℂ) - 1) * ((p : ℂ) - 1) / 2
          + ((b : ℂ) + 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p)) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    rw [mul_comm]
    rw [htwo, hdig, halt, hT, hA]
  rw [hgoal]
  unfold h2
  ring

/-- ⭐ **(5) обзора (случай первообразного корня)**: разность сумм цифр по чётным и
нечётным индексам равна `(b+1)h₂⁻`. -/
theorem primroot_even_sub_odd (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hb2 : 2 ≤ b) (hbd : ¬ p ∣ b) (hord : orderOf (b : ZMod p) = p - 1) :
    (evenDigSum p b : ℂ) - (oddDigSum p b : ℂ) = ((b : ℂ) + 1) * h2 p := by
  have hp2 : p ≠ 2 := by omega
  have hchi : GiriSurvey.chi2 p (b : ZMod p) = -1 := chi2_primroot p b hp2 hp hord
  have halt := altDigSum_eq_Atheta p b hp hbd hord
  have hA : GiriSurvey.Atheta p b (GiriSurvey.chi2 p)
      = ((b : ℂ) + 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) :=
    Atheta_primroot p b hbd hchi
  rw [evenDigSum_sub_odd, halt, hA]
  unfold h2
  ring

-- ============================================================
-- §7. ЧИСЛО КВАДРАТИЧНЫХ ВЫЧЕТОВ И THEOREM 3 (спецслучай d = (p−1)/2)
-- ============================================================

/-- `|QR ∩ {1,…,p−1}| = (p−1)/2` для `p ≡ 3 (mod 4)` (отражение `y ↦ p−y`
меняет знак `χ₂`, ибо `χ₂(−1) = −1`). -/
lemma card_qr (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ((Finset.Icc 1 (p - 1)).filter (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).card
      = (p - 1) / 2 := by
  classical
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp4
    norm_num at hp4
  have hpodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨t, ht⟩
    omega
  have hcompl : ∀ y ∈ Finset.Icc 1 (p - 1),
      GiriSurvey.chi2 p ((p - y : ℕ) : ZMod p) = -GiriSurvey.chi2 p (y : ZMod p) := by
    intro y hy
    rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
    have hcast : ((p - y : ℕ) : ZMod p) = -(y : ZMod p) := by
      rw [Nat.cast_sub (by omega : y ≤ p)]
      simp
    rw [hcast, show -(y : ZMod p) = (-1 : ZMod p) * (y : ZMod p) by ring,
      map_mul, chi2_neg_one p hp4]
    try ring
  have hmem1 : ∀ y ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1),
      p - y ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = -1) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, hyχ⟩
    rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hcompl y hyI, hyχ]
    try norm_num
  have hsub2 : ∀ y ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = -1),
      p - y ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, hyχ⟩
    rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hcompl y hyI, hyχ]
    try norm_num
  have hinj : ∀ y1 ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1),
      ∀ y2 ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1),
      p - y1 = p - y2 → y1 = y2 := by
    intro y1 hy1 y2 hy2 h
    have h1 : y1 ≤ p - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy1).1).2
    have h2 : y2 ≤ p - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy2).1).2
    omega
  have himg1 : ((Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).image (fun y => p - y)
      = (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = -1) := by
    apply Finset.Subset.antisymm
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact hmem1 y hy
    · intro y hy
      have hy' : p - y ∈ (Finset.Icc 1 (p - 1)).filter
          (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) := hsub2 y hy
      have hyy : p - (p - y) = y := by
        have : y ≤ p - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        omega
      exact Finset.mem_image.mpr ⟨p - y, hy', by rw [hyy]⟩
  have hswap : ((Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).card
      = ((Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = -1)).card := by
    have h := Finset.card_image_of_injOn (s := (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1))
      (f := fun y => p - y) (fun y1 hy1 y2 hy2 hh => hinj y1 hy1 y2 hy2 hh)
    rw [himg1] at h
    exact h.symm
  have hnegcard : (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => ¬ GiriSurvey.chi2 p (y : ZMod p) = 1)
      = (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = -1) := by
    apply Finset.filter_congr
    intro y hy
    rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
    have hy0 : (y : ZMod p) ≠ 0 := by
      intro hz
      have hd : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hz
      have := Nat.le_of_dvd (by omega : 0 < y) hd
      omega
    constructor
    · intro hh
      rcases GiriSurvey.chi2_dichotomy p hy0 with h1 | h1
      · exact absurd h1 hh
      · exact h1
    · intro hh h1
      rw [h1] at hh
      norm_num at hh
  have hpart : ((Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).card
      + ((Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = -1)).card = p - 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p - 1))
      (p := fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)
    rw [hnegcard, card_Icc_one (p - 1)] at h
    exact h
  have h2m : 2 * ((Finset.Icc 1 (p - 1)).filter
      (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).card = p - 1 := by
    rw [← hswap] at hpart
    omega
  have hodd1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  omega

/-- `Sqr p b = Σ_{QR} θ_b` как сумма кастов (мост Nat-суммы и ℂ-суммы). -/
lemma Sqr_eq_sum (p b : ℕ) [Fact p.Prime] :
    (GiriSurvey.Sqr p b : ℂ)
      = ∑ y ∈ (Finset.Icc 1 (p - 1)).filter
          (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1),
          (GiriSurvey.theta p b y : ℂ) := by
  unfold GiriSurvey.Sqr
  rw [Nat.cast_sum]

/-- ⭐ **Theorem 3 обзора в спецслучае `⟨b⟩ = H`, `d = (p−1)/2`**: сумма цифр периода
`1/p` в базе `b` (`b` — квадратичный вычет порядка `(p−1)/2`) равна
`S₀ = (b−1)(p−1)/4 − (b−1)h₂⁻/2`. -/
theorem qr_half_digit_sum (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hb2 : 2 ≤ b) (hbd : ¬ p ∣ b) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ((∑ k ∈ Finset.Icc 1 ((p - 1) / 2), dig p b k : ℕ) : ℂ)
      = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 - ((b : ℂ) - 1) * h2 p / 2 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hchi_b : GiriSurvey.chi2 p (b : ZMod p) = 1 := by
    have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hpp : p / 2 = (p - 1) / 2 := by omega
    have hbm : (b : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    rw [GiriSurvey.chi2_apply, quadraticChar_eq_pow_of_char_ne_two hF hb0, hcard, hpp,
      if_pos hbm]
    try norm_num
  have hmem : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2),
      b ^ (k - 1) % p ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨pow_mod_mem_Icc p b k hb0, ?_⟩
    rw [GiriSurvey.zmod_mod_natCast p (b ^ (k - 1)), Nat.cast_pow,
      chi2_pow p (b : ZMod p) (k - 1), hchi_b]
    simp
  have hinj : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2),
      ∀ k' ∈ Finset.Icc 1 ((p - 1) / 2),
      b ^ (k - 1) % p = b ^ (k' - 1) % p → k = k' := by
    intro k hk k' hk' heq
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    rcases Finset.mem_Icc.mp hk' with ⟨hk1', hk2'⟩
    have hcast : (b : ZMod p) ^ (k - 1) = (b : ZMod p) ^ (k' - 1) := by
      have h1 : (((b ^ (k - 1) % p : ℕ)) : ZMod p) = (b : ZMod p) ^ (k - 1) := by
        rw [GiriSurvey.zmod_mod_natCast, Nat.cast_pow]
      have h2 : (((b ^ (k' - 1) % p : ℕ)) : ZMod p) = (b : ZMod p) ^ (k' - 1) := by
        rw [GiriSurvey.zmod_mod_natCast, Nat.cast_pow]
      rw [← h1, heq, h2]
    rcases le_total k k' with hle | hle
    · have hd : (b : ZMod p) ^ (k' - 1 - (k - 1)) = 1 := by
        have hfac : (b : ZMod p) ^ (k' - 1)
            = (b : ZMod p) ^ (k - 1) * (b : ZMod p) ^ (k' - 1 - (k - 1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hcast
        have h1 : (b : ZMod p) ^ (k - 1) * 1
            = (b : ZMod p) ^ (k - 1) * (b : ZMod p) ^ (k' - 1 - (k - 1)) := by
          rw [mul_one]
          exact hcast
        exact (mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (k - 1)) h1).symm
      have hdvd : orderOf (b : ZMod p) ∣ k' - 1 - (k - 1) :=
        orderOf_dvd_iff_pow_eq_one.mpr hd
      rw [hord] at hdvd
      have hzero : k' - 1 - (k - 1) = 0 := by
        by_contra hne
        have hpos : 0 < k' - 1 - (k - 1) := by omega
        have := Nat.le_of_dvd hpos hdvd
        omega
      omega
    · have hd : (b : ZMod p) ^ (k - 1 - (k' - 1)) = 1 := by
        have hfac : (b : ZMod p) ^ (k - 1)
            = (b : ZMod p) ^ (k' - 1) * (b : ZMod p) ^ (k - 1 - (k' - 1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hcast
        have h1 : (b : ZMod p) ^ (k' - 1) * (b : ZMod p) ^ (k - 1 - (k' - 1))
            = (b : ZMod p) ^ (k' - 1) * 1 := by
          rw [mul_one]
          exact hcast
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (k' - 1)) h1
      have hdvd : orderOf (b : ZMod p) ∣ k - 1 - (k' - 1) :=
        orderOf_dvd_iff_pow_eq_one.mpr hd
      rw [hord] at hdvd
      have hzero : k - 1 - (k' - 1) = 0 := by
        by_contra hne
        have hpos : 0 < k - 1 - (k' - 1) := by omega
        have := Nat.le_of_dvd hpos hdvd
        omega
      omega
  have hcard_s : (Finset.Icc 1 ((p - 1) / 2)).card = (p - 1) / 2 := by
    rw [card_Icc_one ((p - 1) / 2)]
  have hcard_img : ((Finset.Icc 1 ((p - 1) / 2)).image (fun k => b ^ (k - 1) % p)).card
      = (p - 1) / 2 := by
    rw [Finset.card_image_of_injOn (fun k hk k' hk' h => hinj k hk k' hk' h), hcard_s]
  have hcard_t : ((Finset.Icc 1 (p - 1)).filter
      (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).card = (p - 1) / 2 :=
    card_qr p hp4
  have himg : (Finset.Icc 1 ((p - 1) / 2)).image (fun k => b ^ (k - 1) % p)
      = (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hmem k hk
    · rw [hcard_t, hcard_img]
  have hsum : ((∑ k ∈ Finset.Icc 1 ((p - 1) / 2), dig p b k : ℕ) : ℂ)
      = (GiriSurvey.Sqr p b : ℂ) := by
    rw [Nat.cast_sum]
    have h1 : (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (dig p b k : ℂ))
        = ∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
            (GiriSurvey.theta p b (b ^ (k - 1) % p) : ℂ) := rfl
    have hinj' : Set.InjOn (fun k => b ^ (k - 1) % p) ↑(Finset.Icc 1 ((p - 1) / 2)) :=
      fun a ha b hb h => hinj a ha b hb h
    rw [h1, ← Finset.sum_image (f := fun y => (GiriSurvey.theta p b y : ℂ))
      (g := fun k => b ^ (k - 1) % p) hinj', himg]
    exact (Sqr_eq_sum p b).symm
  have hS := GiriSurvey.giri_q2_deviation p b hbd
  rw [hchi_b] at hS
  have hS' : (GiriSurvey.Sqr p b : ℂ)
      = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4
        + ((b : ℂ) - 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by
    rw [sub_eq_iff_eq_add] at hS
    exact hS.trans (by ring)
  rw [hsum, hS']
  unfold h2
  ring

-- ============================================================
-- §8. THM 4 (22): РАЗНОСТЬ ЧИСЕЛ ЦИФР (b чётно, ord_p(b) = (p−1)/2)
-- ============================================================

/-- `dig p b k = b·(b^{k−1} mod p)/p` при `0 < p` — вторая форма записи (18). -/
lemma dig_eq (p b k : ℕ) (hp : 0 < p) :
    dig p b k = b * (b ^ (k - 1) % p) / p := by
  unfold dig GiriSurvey.theta
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hp)]

/-- Арифметика Thm 4 (нижняя граница): при `b = 2c`, `c ≥ 1` условие
`2c·y/p ≤ c−1` равносильно `2y < p`. -/
lemma two_mul_div_le_iff (p c y : ℕ) (hp : 0 < p) (hc : 1 ≤ c) :
    (2 * c * y / p ≤ c - 1) ↔ 2 * y < p := by
  rw [show 2 * c * y / p ≤ c - 1 ↔ 2 * c * y / p < c by omega]
  rw [Nat.div_lt_iff_lt_mul hp]
  constructor
  · intro h
    have h2 : 2 * y * c < p * c := by
      calc 2 * y * c = 2 * c * y := by ring
        _ < c * p := h
        _ = p * c := by ring
    exact (Nat.mul_lt_mul_right (by omega : 0 < c)).mp h2
  · intro h
    have h2 : 2 * y * c < p * c := (Nat.mul_lt_mul_right (by omega : 0 < c)).mpr h
    calc 2 * c * y = 2 * y * c := by ring
      _ < p * c := h2
      _ = c * p := by ring

/-- Арифметика Thm 4 (верхняя граница): `c ≤ 2c·y/p ↔ p ≤ 2y`. -/
lemma le_two_mul_div_iff (p c y : ℕ) (hp : 0 < p) (hc : 1 ≤ c) :
    c ≤ 2 * c * y / p ↔ p ≤ 2 * y := by
  rw [Nat.le_div_iff_mul_le hp]
  constructor
  · intro h
    have h2 : c * p ≤ c * (2 * y) := by
      calc c * p ≤ 2 * c * y := h
        _ = c * (2 * y) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < c)
  · intro h
    calc c * p ≤ c * (2 * y) := Nat.mul_le_mul_left c h
      _ = 2 * c * y := by ring

/-- Инъективность `k ↦ b^{k−1} mod p` на `k ∈ [1, (p−1)/2]` при
`ord_p(b) = (p−1)/2` (ср. `qr_half_digit_sum`). -/
lemma pow_half_injOn (p b : ℕ) [Fact p.Prime] (hbd : ¬ p ∣ b)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ∀ k ∈ Finset.Icc 1 ((p - 1) / 2), ∀ k' ∈ Finset.Icc 1 ((p - 1) / 2),
      b ^ (k - 1) % p = b ^ (k' - 1) % p → k = k' := by
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  intro k hk k' hk' heq
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  rcases Finset.mem_Icc.mp hk' with ⟨hk1', hk2'⟩
  have hcast : (b : ZMod p) ^ (k - 1) = (b : ZMod p) ^ (k' - 1) := by
    have h1 : (((b ^ (k - 1) % p : ℕ)) : ZMod p) = (b : ZMod p) ^ (k - 1) := by
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_pow]
    have h2 : (((b ^ (k' - 1) % p : ℕ)) : ZMod p) = (b : ZMod p) ^ (k' - 1) := by
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_pow]
    rw [← h1, heq, h2]
  rcases le_total k k' with hle | hle
  · have hd : (b : ZMod p) ^ (k' - 1 - (k - 1)) = 1 := by
      have hfac : (b : ZMod p) ^ (k' - 1)
          = (b : ZMod p) ^ (k - 1) * (b : ZMod p) ^ (k' - 1 - (k - 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hfac] at hcast
      have h1 : (b : ZMod p) ^ (k - 1) * 1
          = (b : ZMod p) ^ (k - 1) * (b : ZMod p) ^ (k' - 1 - (k - 1)) := by
        rw [mul_one]
        exact hcast
      exact (mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (k - 1)) h1).symm
    have hdvd : orderOf (b : ZMod p) ∣ k' - 1 - (k - 1) :=
      orderOf_dvd_iff_pow_eq_one.mpr hd
    rw [hord] at hdvd
    have hzero : k' - 1 - (k - 1) = 0 := by
      by_contra hne
      have hpos : 0 < k' - 1 - (k - 1) := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    omega
  · have hd : (b : ZMod p) ^ (k - 1 - (k' - 1)) = 1 := by
      have hfac : (b : ZMod p) ^ (k - 1)
          = (b : ZMod p) ^ (k' - 1) * (b : ZMod p) ^ (k - 1 - (k' - 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hfac] at hcast
      have h1 : (b : ZMod p) ^ (k' - 1) * (b : ZMod p) ^ (k - 1 - (k' - 1))
          = (b : ZMod p) ^ (k' - 1) * 1 := by
        rw [mul_one]
        exact hcast
      exact mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (k' - 1)) h1
    have hdvd : orderOf (b : ZMod p) ∣ k - 1 - (k' - 1) :=
      orderOf_dvd_iff_pow_eq_one.mpr hd
    rw [hord] at hdvd
    have hzero : k - 1 - (k' - 1) = 0 := by
      by_contra hne
      have hpos : 0 < k - 1 - (k' - 1) := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    omega

/-- Образ `k ↦ b^{k−1} mod p`, `k ∈ [1, (p−1)/2]`, — в точности квадратичные
вычеты (класс `H = C` §4; ср. `qr_half_digit_sum`). -/
lemma pow_half_image_qr (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hbd : ¬ p ∣ b) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (Finset.Icc 1 ((p - 1) / 2)).image (fun k => b ^ (k - 1) % p)
      = (Finset.Icc 1 (p - 1)).filter (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hchi_b : GiriSurvey.chi2 p (b : ZMod p) = 1 := by
    have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hpp : p / 2 = (p - 1) / 2 := by omega
    have hbm : (b : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one _
    rw [GiriSurvey.chi2_apply, quadraticChar_eq_pow_of_char_ne_two hF hb0, hcard, hpp,
      if_pos hbm]
    try norm_num
  have hmem : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2),
      b ^ (k - 1) % p ∈ (Finset.Icc 1 (p - 1)).filter
        (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨pow_mod_mem_Icc p b k hb0, ?_⟩
    rw [GiriSurvey.zmod_mod_natCast p (b ^ (k - 1)), Nat.cast_pow,
      chi2_pow p (b : ZMod p) (k - 1), hchi_b]
    simp
  have hinj := pow_half_injOn p b hbd hord
  have hcard_s : (Finset.Icc 1 ((p - 1) / 2)).card = (p - 1) / 2 :=
    card_Icc_one ((p - 1) / 2)
  have hcard_img : ((Finset.Icc 1 ((p - 1) / 2)).image (fun k => b ^ (k - 1) % p)).card
      = (p - 1) / 2 := by
    rw [Finset.card_image_of_injOn (fun k hk k' hk' h => hinj k hk k' hk' h), hcard_s]
  have hcard_t : ((Finset.Icc 1 (p - 1)).filter
      (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).card = (p - 1) / 2 :=
    card_qr p hp4
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact hmem k hk
  · rw [hcard_t, hcard_img]

/-- `Sqr p 2 = #{y ∈ QR : p ≤ 2y}`: при `b = 2` цифра `θ_2(y) = 2y/p` есть
индикатор условия `p ≤ 2y` (для `1 ≤ y < p`). -/
lemma Sqr_two_eq_card (p : ℕ) [Fact p.Prime] :
    GiriSurvey.Sqr p 2
      = (((Finset.Icc 1 (p - 1)).filter
          (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)).filter
          (fun y : ℕ => p ≤ 2 * y)).card := by
  classical
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hterm : ∀ y ∈ (Finset.Icc 1 (p - 1)).filter
      (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1),
      GiriSurvey.theta p 2 y = if p ≤ 2 * y then 1 else 0 := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, _⟩
    rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2⟩
    have hylt : y < p := by omega
    have hth : GiriSurvey.theta p 2 y = 2 * y / p := by
      unfold GiriSurvey.theta
      rw [Nat.mod_eq_of_lt hylt]
    rw [hth]
    by_cases h : p ≤ 2 * y
    · rw [if_pos h]
      have h1 : 1 ≤ 2 * y / p := by
        rw [Nat.le_div_iff_mul_le hp0]
        simpa using h
      have h2 : 2 * y / p < 2 := by
        rw [Nat.div_lt_iff_lt_mul hp0]
        omega
      omega
    · rw [Nat.div_eq_of_lt (by omega : 2 * y < p), if_neg h]
  have h1 : GiriSurvey.Sqr p 2
      = ∑ y ∈ (Finset.Icc 1 (p - 1)).filter
          (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1),
          (if p ≤ 2 * y then 1 else 0) := by
    unfold GiriSurvey.Sqr
    exact Finset.sum_congr rfl hterm
  rw [h1]
  exact (Finset.card_filter (fun y : ℕ => p ≤ 2 * y)
    ((Finset.Icc 1 (p - 1)).filter
      (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1))).symm

/-- ⭐ **Theorem 4 обзора (22)**: для простого `p ≡ 3 (mod 4)`, `p > 3`, чётного `b ≥ 2`,
`p ∤ b`, `ord_p(b) = (p−1)/2` (период `1/p` в базе `b` имеет длину `(p−1)/2`):
для цифр `a_k = dig p b k`
`|{k : a_k ≤ b/2 − 1}| − |{k : a_k ≥ b/2}| = (2 − χ₂(2))·h₂⁻`, где `h₂⁻ = h2 p`.

Доказательство: биекция `k ↦ b^{k−1} mod p` (`k ∈ [1,(p−1)/2]`) на QR переносит
оба счёта на `y ∈ QR`; условия `dig ≤ b/2−1` и `b/2 ≤ dig` (при `b = 2c`) суть
`2y < p` и `p ≤ 2y`; второй счёт равен `Sqr p 2`, и (12) при `b = 2`
(`giri_q2_deviation`) даёт `Sqr p 2 = (p−1)/4 + (2−χ₂(2))B_{χ₂}/2`. -/
theorem thm4_card_deviation (p b : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hb2 : 2 ≤ b) (hbd : ¬ p ∣ b) (hbe : b % 2 = 0)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (((Finset.Icc 1 ((p - 1) / 2)).filter (fun k : ℕ => dig p b k ≤ b / 2 - 1)).card : ℂ)
      - (((Finset.Icc 1 ((p - 1) / 2)).filter (fun k : ℕ => b / 2 ≤ dig p b k)).card : ℂ)
      = (2 - GiriSurvey.chi2 p (2 : ZMod p)) * h2 p := by
  classical
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hbc : b = 2 * (b / 2) := by
    have h := Nat.div_add_mod b 2
    omega
  have hc1 : 1 ≤ b / 2 := by omega
  set s : Finset ℕ := Finset.Icc 1 ((p - 1) / 2) with hs
  set QR : Finset ℕ :=
    (Finset.Icc 1 (p - 1)).filter (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1) with hQR
  set φ : ℕ → ℕ := fun k => b ^ (k - 1) % p with hφ
  have hφimg : s.image φ = QR := pow_half_image_qr p b hp4 hp hbd hord
  have hφinj : ∀ k ∈ s, ∀ k' ∈ s, φ k = φ k' → k = k' := pow_half_injOn p b hbd hord
  have hφb : ∀ k, b * φ k = 2 * (b / 2) * φ k := by
    intro k
    exact congrArg (fun t : ℕ => t * φ k) hbc
  have hdig : ∀ k, dig p b k = 2 * (b / 2) * φ k / p := by
    intro k
    rw [dig_eq p b k hp0]
    change b * φ k / p = 2 * (b / 2) * φ k / p
    rw [hφb k]
  have hAiff : ∀ k ∈ s, (dig p b k ≤ b / 2 - 1 ↔ 2 * φ k < p) := by
    intro k _
    rw [hdig k]
    exact two_mul_div_le_iff p (b / 2) (φ k) hp0 hc1
  have hBiff : ∀ k ∈ s, (b / 2 ≤ dig p b k ↔ p ≤ 2 * φ k) := by
    intro k _
    rw [hdig k]
    exact le_two_mul_div_iff p (b / 2) (φ k) hp0 hc1
  have hAfil : s.filter (fun k : ℕ => dig p b k ≤ b / 2 - 1)
      = s.filter (fun k : ℕ => 2 * φ k < p) :=
    Finset.filter_congr (fun k hk => hAiff k hk)
  have hBfil : s.filter (fun k : ℕ => b / 2 ≤ dig p b k)
      = s.filter (fun k : ℕ => p ≤ 2 * φ k) :=
    Finset.filter_congr (fun k hk => hBiff k hk)
  have hAimg : (s.filter (fun k : ℕ => 2 * φ k < p)).image φ
      = QR.filter (fun y : ℕ => 2 * y < p) := by
    have h1 := Finset.filter_image (f := φ) (s := s) (p := fun y : ℕ => 2 * y < p)
    rw [hφimg] at h1
    exact h1.symm
  have hBimg : (s.filter (fun k : ℕ => p ≤ 2 * φ k)).image φ
      = QR.filter (fun y : ℕ => p ≤ 2 * y) := by
    have h1 := Finset.filter_image (f := φ) (s := s) (p := fun y : ℕ => p ≤ 2 * y)
    rw [hφimg] at h1
    exact h1.symm
  have hAcardNat : (s.filter (fun k : ℕ => dig p b k ≤ b / 2 - 1)).card
      = (QR.filter (fun y : ℕ => 2 * y < p)).card := by
    rw [hAfil]
    have hinjOn : Set.InjOn φ ↑(s.filter (fun k : ℕ => 2 * φ k < p)) := by
      intro a ha a' ha' h
      exact hφinj a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp ha').1 h
    rw [← Finset.card_image_of_injOn hinjOn, hAimg]
  have hBcardNat : (s.filter (fun k : ℕ => b / 2 ≤ dig p b k)).card
      = (QR.filter (fun y : ℕ => p ≤ 2 * y)).card := by
    rw [hBfil]
    have hinjOn : Set.InjOn φ ↑(s.filter (fun k : ℕ => p ≤ 2 * φ k)) := by
      intro a ha a' ha' h
      exact hφinj a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp ha').1 h
    rw [← Finset.card_image_of_injOn hinjOn, hBimg]
  have hAB : (s.filter (fun k : ℕ => dig p b k ≤ b / 2 - 1)).card
      + (s.filter (fun k : ℕ => b / 2 ≤ dig p b k)).card = (p - 1) / 2 := by
    rw [hAcardNat, hBcardNat]
    have h1 : (QR.filter (fun y : ℕ => 2 * y < p)).card
        + (QR.filter (fun y : ℕ => p ≤ 2 * y)).card = QR.card := by
      have hcompl : QR.filter (fun y : ℕ => ¬ 2 * y < p)
          = QR.filter (fun y : ℕ => p ≤ 2 * y) :=
        Finset.filter_congr (fun y _ => not_lt)
      rw [← Finset.card_filter_add_card_filter_not (s := QR) (p := fun y : ℕ => 2 * y < p),
        hcompl]
    rw [h1, hQR]
    exact card_qr p hp4
  have hN : (((p - 1) / 2 : ℕ) : ℂ) = ((p : ℂ) - 1) / 2 := by
    have h2N : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      have hc := congrArg (fun n : ℕ => (n : ℂ)) h2N
      push_cast at hc
      rw [hc, Nat.cast_sub (by omega : 1 ≤ p)]
      norm_num
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    calc (((p - 1) / 2 : ℕ) : ℂ) * 2
        = (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) := by ring
      _ = (p : ℂ) - 1 := hcast
  have hbd2 : ¬ p ∣ 2 := by
    intro h
    have h2 := Nat.le_of_dvd (by norm_num : 0 < 2) h
    omega
  have hdev : (GiriSurvey.Sqr p 2 : ℂ) - ((p : ℂ) - 1) / 4
      = ((2 : ℂ) - GiriSurvey.chi2 p (2 : ZMod p))
          * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by
    have h := GiriSurvey.giri_q2_deviation p 2 hbd2
    have h2 : ((2 : ℕ) : ℂ) - 1 = 1 := by norm_num
    rw [h2, one_mul] at h
    simpa using h
  have hSqr : GiriSurvey.Sqr p 2 = (QR.filter (fun y : ℕ => p ≤ 2 * y)).card := by
    rw [hQR]
    exact Sqr_two_eq_card p
  have hBcast : ((s.filter (fun k : ℕ => b / 2 ≤ dig p b k)).card : ℂ)
      = (GiriSurvey.Sqr p 2 : ℂ) := by
    rw [hBcardNat, ← hSqr]
  have hAcast : ((s.filter (fun k : ℕ => dig p b k ≤ b / 2 - 1)).card : ℂ)
      = (((p - 1) / 2 : ℕ) : ℂ)
        - ((s.filter (fun k : ℕ => b / 2 ≤ dig p b k)).card : ℂ) := by
    have hle : (s.filter (fun k : ℕ => b / 2 ≤ dig p b k)).card ≤ (p - 1) / 2 := by
      omega
    have hAeq : (s.filter (fun k : ℕ => dig p b k ≤ b / 2 - 1)).card
        = (p - 1) / 2 - (s.filter (fun k : ℕ => b / 2 ≤ dig p b k)).card := by
      omega
    rw [hAeq, Nat.cast_sub hle]
  have hBval : ((s.filter (fun k : ℕ => b / 2 ≤ dig p b k)).card : ℂ)
      = ((p : ℂ) - 1) / 4
        + ((2 : ℂ) - GiriSurvey.chi2 p (2 : ZMod p))
            * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by
    rw [hBcast]
    have h' := hdev
    rw [sub_eq_iff_eq_add] at h'
    calc (GiriSurvey.Sqr p 2 : ℂ)
        = (((2 : ℂ) - GiriSurvey.chi2 p (2 : ZMod p))
              * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2) + ((p : ℂ) - 1) / 4 := h'
      _ = ((p : ℂ) - 1) / 4 + ((2 : ℂ) - GiriSurvey.chi2 p (2 : ZMod p))
              * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by ring
  rw [hAcast, hBval, hN]
  unfold h2
  ring

-- ============================================================
-- §9. THM 2 (19) В ОБЩЕЙ ФОРМЕ: СЛОЙ ДИСКРЕТНОГО ЛОГА
-- ============================================================

/-- `S_j` (Thm 2 (19) обзора): сумма цифр периода `b_j/p` в базе `b` по нечётным
индексам; `b_j = g^{2j}`, так что `a_k = θ_b(g^{2j}·b^{k−1})` (формула (18)) и
`S_j = Σ_{m<d/2} θ_b(g^{2j}·b^{2m})` (`θ_b` периодична mod p, так что классы
`b_j·b^{k−1}` берутся «как есть»). -/
def Sj (p b g d j : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (d / 2), GiriSurvey.theta p b (g ^ (2 * j) * b ^ (2 * m))

/-- `θ_b` периодична по `k mod p`. -/
lemma theta_mod (p b k : ℕ) : GiriSurvey.theta p b k = GiriSurvey.theta p b (k % p) := by
  unfold GiriSurvey.theta
  rw [Nat.mod_mod]

/-- `(x : ZMod p) ≠ 0 ⟹ x % p ∈ [1, p−1]` (обобщение `pow_mod_mem_Icc`). -/
lemma mod_mem_Icc (p x : ℕ) [Fact p.Prime] (hx : (x : ZMod p) ≠ 0) :
    x % p ∈ Finset.Icc 1 (p - 1) := by
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hne : x % p ≠ 0 := by
    intro hz
    apply hx
    rw [← GiriSurvey.zmod_mod_natCast p x, hz]
    norm_num
  refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, ?_⟩
  have := Nat.mod_lt x hp0
  omega

/-- **Инъективность слоя дискретного лога** (Thm 2): для первообразного `g` и `b`
порядка `d` (`2·(d/2) = d`, `d·e = p−1`) отображение `(j,m) ↦ g^{2j}·b^{2m} mod p`
инъективно на `j < e`, `m < d/2`. Ключ: возведение в степень `d/2` убивает `b^{2m}`
(`(b^d)^m = 1`) и даёт `g^{j·d}`, т.е. `(g^d)^j` порядка `e`. -/
lemma pair_inj_two (p g b d e : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1)
    (hb : orderOf (b : ZMod p) = d) (hd2 : 2 * (d / 2) = d) (he : d * e = p - 1)
    (hgd : ¬ p ∣ g) (hbd : ¬ p ∣ b) :
    ∀ j1 < e, ∀ m1 < d / 2, ∀ j2 < e, ∀ m2 < d / 2,
      (g ^ (2 * j1) * b ^ (2 * m1)) % p = (g ^ (2 * j2) * b ^ (2 * m2)) % p →
        j1 = j2 ∧ m1 = m2 := by
  have hg0 : (g : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p g hgd
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at he
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    · exact h
  intro j1 hj1 m1 hm1 j2 hj2 m2 hm2 heq
  have hcast : (g : ZMod p) ^ (2 * j1) * (b : ZMod p) ^ (2 * m1)
      = (g : ZMod p) ^ (2 * j2) * (b : ZMod p) ^ (2 * m2) := by
    have h1 : (((g ^ (2 * j1) * b ^ (2 * m1)) % p : ℕ) : ZMod p)
        = (g : ZMod p) ^ (2 * j1) * (b : ZMod p) ^ (2 * m1) := by
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have h2 : (((g ^ (2 * j2) * b ^ (2 * m2)) % p : ℕ) : ZMod p)
        = (g : ZMod p) ^ (2 * j2) * (b : ZMod p) ^ (2 * m2) := by
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    rw [← h1, heq, h2]
  have hb_d : (b : ZMod p) ^ d = 1 := by
    rw [← hb]
    exact pow_orderOf_eq_one _
  have hpow_eq : (g : ZMod p) ^ (j1 * d) = (g : ZMod p) ^ (j2 * d) := by
    have h := congrArg (fun t : ZMod p => t ^ (d / 2)) hcast
    have hb1 : (b : ZMod p) ^ (m1 * d) = 1 := by
      rw [pow_mul', hb_d, one_pow]
    have hb2 : (b : ZMod p) ^ (m2 * d) = 1 := by
      rw [pow_mul', hb_d, one_pow]
    have hL : ((g : ZMod p) ^ (2 * j1) * (b : ZMod p) ^ (2 * m1)) ^ (d / 2)
        = (g : ZMod p) ^ (j1 * d) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have e1 : 2 * j1 * (d / 2) = j1 * d := by
        calc 2 * j1 * (d / 2) = j1 * (2 * (d / 2)) := by ring
          _ = j1 * d := by rw [hd2]
      have e2 : 2 * m1 * (d / 2) = m1 * d := by
        calc 2 * m1 * (d / 2) = m1 * (2 * (d / 2)) := by ring
          _ = m1 * d := by rw [hd2]
      rw [e1, e2, hb1, mul_one]
    have hR : ((g : ZMod p) ^ (2 * j2) * (b : ZMod p) ^ (2 * m2)) ^ (d / 2)
        = (g : ZMod p) ^ (j2 * d) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have e1 : 2 * j2 * (d / 2) = j2 * d := by
        calc 2 * j2 * (d / 2) = j2 * (2 * (d / 2)) := by ring
          _ = j2 * d := by rw [hd2]
      have e2 : 2 * m2 * (d / 2) = m2 * d := by
        calc 2 * m2 * (d / 2) = m2 * (2 * (d / 2)) := by ring
          _ = m2 * d := by rw [hd2]
      rw [e1, e2, hb2, mul_one]
    rw [hL, hR] at h
    exact h
  have hj : j1 = j2 := by
    rcases le_total j1 j2 with hle | hle
    · have hd_pow : (g : ZMod p) ^ ((j2 - j1) * d) = 1 := by
        have hfac : (g : ZMod p) ^ (j2 * d)
            = (g : ZMod p) ^ (j1 * d) * (g : ZMod p) ^ ((j2 - j1) * d) := by
          rw [← pow_add]
          congr 1
          have h1 : j1 + (j2 - j1) = j2 := by omega
          calc j2 * d = (j1 + (j2 - j1)) * d := by rw [h1]
            _ = j1 * d + (j2 - j1) * d := Nat.add_mul _ _ _
        rw [hfac] at hpow_eq
        have h1 : (g : ZMod p) ^ (j1 * d) * (g : ZMod p) ^ ((j2 - j1) * d)
            = (g : ZMod p) ^ (j1 * d) * 1 := by
          rw [mul_one]
          exact hpow_eq.symm
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hg0 (j1 * d)) h1
      have hdvd : (p - 1) ∣ (j2 - j1) * d := by
        rw [← hg]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have he_dvd : e ∣ j2 - j1 := by
        rw [← he] at hdvd
        rw [Nat.mul_comm (j2 - j1) d] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hdpos).mp hdvd
      have hzero : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt he_dvd (by omega)
      omega
    · have hd_pow : (g : ZMod p) ^ ((j1 - j2) * d) = 1 := by
        have hfac : (g : ZMod p) ^ (j1 * d)
            = (g : ZMod p) ^ (j2 * d) * (g : ZMod p) ^ ((j1 - j2) * d) := by
          rw [← pow_add]
          congr 1
          have h1 : j2 + (j1 - j2) = j1 := by omega
          calc j1 * d = (j2 + (j1 - j2)) * d := by rw [h1]
            _ = j2 * d + (j1 - j2) * d := Nat.add_mul _ _ _
        rw [hfac] at hpow_eq
        have h1 : (g : ZMod p) ^ (j2 * d) * (g : ZMod p) ^ ((j1 - j2) * d)
            = (g : ZMod p) ^ (j2 * d) * 1 := by
          rw [mul_one]
          exact hpow_eq
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hg0 (j2 * d)) h1
      have hdvd : (p - 1) ∣ (j1 - j2) * d := by
        rw [← hg]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have he_dvd : e ∣ j1 - j2 := by
        rw [← he] at hdvd
        rw [Nat.mul_comm (j1 - j2) d] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hdpos).mp hdvd
      have hzero : j1 - j2 = 0 := Nat.eq_zero_of_dvd_of_lt he_dvd (by omega)
      omega
  have hm : m1 = m2 := by
    have hb_eq : (b : ZMod p) ^ (2 * m1) = (b : ZMod p) ^ (2 * m2) := by
      have hthis := hcast
      rw [hj] at hthis
      exact mul_left_cancel₀ (zmod_pow_ne_zero p hg0 (2 * j2)) hthis
    rcases le_total m1 m2 with hle | hle
    · have hd_pow : (b : ZMod p) ^ (2 * (m2 - m1)) = 1 := by
        have hfac : (b : ZMod p) ^ (2 * m2)
            = (b : ZMod p) ^ (2 * m1) * (b : ZMod p) ^ (2 * (m2 - m1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hb_eq
        have h1 : (b : ZMod p) ^ (2 * m1) * (b : ZMod p) ^ (2 * (m2 - m1))
            = (b : ZMod p) ^ (2 * m1) * 1 := by
          rw [mul_one]
          exact hb_eq.symm
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (2 * m1)) h1
      have hdvd : d ∣ 2 * (m2 - m1) := by
        rw [← hb]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have hdvd2 : d / 2 ∣ m2 - m1 := by
        rw [hd2.symm] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd
      have hzero : m2 - m1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
      omega
    · have hd_pow : (b : ZMod p) ^ (2 * (m1 - m2)) = 1 := by
        have hfac : (b : ZMod p) ^ (2 * m1)
            = (b : ZMod p) ^ (2 * m2) * (b : ZMod p) ^ (2 * (m1 - m2)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hb_eq
        have h1 : (b : ZMod p) ^ (2 * m2) * (b : ZMod p) ^ (2 * (m1 - m2))
            = (b : ZMod p) ^ (2 * m2) * 1 := by
          rw [mul_one]
          exact hb_eq
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hb0 (2 * m2)) h1
      have hdvd : d ∣ 2 * (m1 - m2) := by
        rw [← hb]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have hdvd2 : d / 2 ∣ m1 - m2 := by
        rw [hd2.symm] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd
      have hzero : m1 - m2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
      omega
  exact ⟨hj, hm⟩

/-- **Thm 2, слой реиндексации**: `Σ_j S_j = S_QR` — сумма (по нечётным индексам)
цифр периодов `b_j/p`, `b_j = g^{2j}` (`j = 0,…,(p−1)/d−1`), равна сумме `θ_b`
по квадратичным вычетам. Биективность `(j,m) ↦ g^{2j}·b^{2m} mod p` на QR:
инъективность — `pair_inj_two`, мощности `e·(d/2) = (p−1)/2 = |QR|`. -/
lemma sum_Sj_eq_Sqr (p b g d : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hg : orderOf (g : ZMod p) = p - 1) (hb : orderOf (b : ZMod p) = d)
    (hd2 : 2 * (d / 2) = d) (hgd : ¬ p ∣ g) (hbd : ¬ p ∣ b)
    (hchi_b : GiriSurvey.chi2 p (b : ZMod p) = -1) :
    (∑ j ∈ Finset.range ((p - 1) / d), Sj p b g d j) = GiriSurvey.Sqr p b := by
  classical
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hg0 : (g : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p g hgd
  have hdvd : d ∣ p - 1 := by
    rw [← hb]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hb0)
  have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hdvd
  set φ : ℕ × ℕ → ℕ := fun w => (g ^ (2 * w.1) * b ^ (2 * w.2)) % p with hφ
  set Pd : Finset (ℕ × ℕ) :=
    Finset.range ((p - 1) / d) ×ˢ Finset.range (d / 2) with hPd
  set QR : Finset ℕ :=
    (Finset.Icc 1 (p - 1)).filter (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)
    with hQR
  have hinj : Set.InjOn φ ↑Pd := by
    intro w hw w' hw' heqw
    rcases Finset.mem_product.mp hw with ⟨hw1, hw2⟩
    rcases Finset.mem_product.mp hw' with ⟨hw1', hw2'⟩
    rcases Finset.mem_range.mp hw1 with hj1
    rcases Finset.mem_range.mp hw2 with hm1
    rcases Finset.mem_range.mp hw1' with hj2
    rcases Finset.mem_range.mp hw2' with hm2
    have h := pair_inj_two p g b d ((p - 1) / d) hg hb hd2 hmul hgd hbd
      w.1 hj1 w.2 hm1 w'.1 hj2 w'.2 hm2 heqw
    exact Prod.ext h.1 h.2
  have hmem : ∀ w ∈ Pd, φ w ∈ QR := by
    intro w _
    have hχ : GiriSurvey.chi2 p (φ w : ZMod p) = 1 := by
      change GiriSurvey.chi2 p ((((g ^ (2 * w.1) * b ^ (2 * w.2)) % p : ℕ) : ZMod p)) = 1
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, map_mul,
        chi2_pow p (g : ZMod p) (2 * w.1), chi2_pow p (b : ZMod p) (2 * w.2), hchi_b]
      have hgsq : GiriSurvey.chi2 p (g : ZMod p) * GiriSurvey.chi2 p (g : ZMod p) = 1 :=
        GiriSurvey.chi2_sq p hg0
      have hg2 : GiriSurvey.chi2 p (g : ZMod p) ^ (2 * w.1) = 1 := by
        rw [pow_mul]
        have h2 : GiriSurvey.chi2 p (g : ZMod p) ^ 2 = 1 := by
          rw [pow_two]
          exact hgsq
        rw [h2, one_pow]
      have hb2 : (-1 : ℂ) ^ (2 * w.2) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hg2, hb2, mul_one]
    refine Finset.mem_filter.mpr ⟨?_, hχ⟩
    change (((g ^ (2 * w.1) * b ^ (2 * w.2)) % p : ℕ)) ∈ Finset.Icc 1 (p - 1)
    exact mod_mem_Icc p (g ^ (2 * w.1) * b ^ (2 * w.2)) (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      exact mul_ne_zero (zmod_pow_ne_zero p hg0 (2 * w.1))
        (zmod_pow_ne_zero p hb0 (2 * w.2)))
  have hcard_img : (Pd.image φ).card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj, hPd, Finset.card_product, Finset.card_range,
      Finset.card_range]
    have h1 : 2 * (((p - 1) / d) * (d / 2)) = p - 1 := by
      calc 2 * (((p - 1) / d) * (d / 2)) = (2 * (d / 2)) * ((p - 1) / d) := by ring
        _ = d * ((p - 1) / d) := by rw [hd2]
        _ = p - 1 := hmul
    omega
  have himg : Pd.image φ = QR := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      exact hmem w hw
    · rw [hQR, card_qr p hp4, hcard_img]
  have hsum_pairs : (∑ w ∈ Pd, GiriSurvey.theta p b (g ^ (2 * w.1) * b ^ (2 * w.2)))
      = ∑ y ∈ QR, GiriSurvey.theta p b y := by
    have h1 : (∑ w ∈ Pd, GiriSurvey.theta p b (g ^ (2 * w.1) * b ^ (2 * w.2)))
        = ∑ w ∈ Pd, GiriSurvey.theta p b (φ w) :=
      Finset.sum_congr rfl (fun w _ => theta_mod p b (g ^ (2 * w.1) * b ^ (2 * w.2)))
    rw [h1, ← Finset.sum_image (f := fun y => GiriSurvey.theta p b y) hinj, himg]
  have hpair : (∑ j ∈ Finset.range ((p - 1) / d), Sj p b g d j)
      = ∑ w ∈ Pd, GiriSurvey.theta p b (g ^ (2 * w.1) * b ^ (2 * w.2)) := by
    have h1 : (∑ x ∈ Finset.range ((p - 1) / d) ×ˢ Finset.range (d / 2),
            GiriSurvey.theta p b (g ^ (2 * x.1) * b ^ (2 * x.2)))
        = ∑ j ∈ Finset.range ((p - 1) / d), Sj p b g d j := by
      rw [Finset.sum_product (Finset.range ((p - 1) / d)) (Finset.range (d / 2))
        (fun x : ℕ × ℕ => GiriSurvey.theta p b (g ^ (2 * x.1) * b ^ (2 * x.2)))]
      apply Finset.sum_congr rfl
      intro j _
      unfold Sj
      rfl
    rw [hPd, ← h1]
  rw [hpair, hsum_pairs]
  show (∑ y ∈ QR, GiriSurvey.theta p b y)
      = ∑ k ∈ (Finset.Icc 1 (p - 1)).filter
          (fun k : ℕ => GiriSurvey.chi2 p (k : ZMod p) = 1), GiriSurvey.theta p b k
  rw [hQR]

/-- ⭐ **Theorem 2 (19) обзора, общая форма**: для простого `p ≡ 3 (mod 4)`, `p > 3`,
квадратичного невычета `b ≥ 2` (`χ₂(b) = −1`), первообразного корня `g` и
`d = ord_p(b)`: сумма `S_0 + … + S_{(p−1)/d − 1}` сумм цифр (по нечётным индексам)
периодов `b_j/p`, `b_j = g^{2j}`, равна
`(b−1)(p−1)/4 − (b+1)h₂⁻/2`. -/
theorem thm2_general (p b g d : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hb2 : 2 ≤ b) (hbd : ¬ p ∣ b) (hgd : ¬ p ∣ g)
    (hchi_b : GiriSurvey.chi2 p (b : ZMod p) = -1)
    (hg : orderOf (g : ZMod p) = p - 1) (hb : orderOf (b : ZMod p) = d) :
    ((∑ j ∈ Finset.range ((p - 1) / d), Sj p b g d j : ℕ) : ℂ)
      = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 - ((b : ℂ) + 1) * h2 p / 2 := by
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hdvd : d ∣ p - 1 := by
    rw [← hb]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hb0)
  have hd2 : 2 * (d / 2) = d := by
    have hnot : ¬ Odd d := by
      intro hodd
      obtain ⟨t, ht⟩ := hodd
      have hpow : (b : ZMod p) ^ (2 * (t + 1)) = (b : ZMod p) := by
        have hthis : 2 * (t + 1) = d + 1 := by omega
        rw [hthis, pow_succ, ← hb, pow_orderOf_eq_one, one_mul]
      have hchi1 : GiriSurvey.chi2 p (b : ZMod p) = 1 := by
        calc GiriSurvey.chi2 p (b : ZMod p)
            = GiriSurvey.chi2 p ((b : ZMod p) ^ (2 * (t + 1))) := by rw [hpow]
          _ = GiriSurvey.chi2 p (b : ZMod p) ^ (2 * (t + 1)) :=
                chi2_pow p (b : ZMod p) (2 * (t + 1))
          _ = 1 := by
                rw [pow_mul, hchi_b]
                norm_num
      rw [hchi1] at hchi_b
      norm_num at hchi_b
    have h1 : d % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one d with h | h
      · exact h
      · exfalso
        have h3 := Nat.div_add_mod d 2
        exact hnot ⟨d / 2, by omega⟩
    have h2 := Nat.div_add_mod d 2
    omega
  have hsum := sum_Sj_eq_Sqr p b g d hp4 hp hg hb hd2 hgd hbd hchi_b
  rw [hsum]
  have hdev := GiriSurvey.giri_q2_deviation p b hbd
  rw [hchi_b] at hdev
  have hB : (GiriSurvey.Sqr p b : ℂ)
      = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4
        + ((b : ℂ) + 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by
    rw [sub_eq_iff_eq_add] at hdev
    calc (GiriSurvey.Sqr p b : ℂ)
        = (((b : ℂ) - (-1)) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2)
            + ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 := hdev
      _ = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4
            + ((b : ℂ) + 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by ring
  rw [hB]
  unfold h2
  ring

-- ============================================================
-- §10. THM 3 (21) В ОБЩЕЙ ФОРМЕ: b — КВАДРАТИЧНЫЙ ВЫЧЕТ
-- ============================================================

/-- `T_j` (Thm 3 (21) обзора): сумма ВСЕХ цифр периода `b_j/p` в базе `b`;
`b_j = g^{2j}`, `a_k = θ_b(g^{2j}·b^{k−1})`, `k = 1,…,d`. -/
def Tj (p b g d j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range d, GiriSurvey.theta p b (g ^ (2 * j) * b ^ k)

/-- **Инъективность слоя дискретного лога** (Thm 3): для первообразного `g` и
квадратичного вычета `b` порядка `d` отображение `(j,k) ↦ g^{2j}·b^k mod p`
инъективно на `j < (p−1)/(2d)`, `k < d`. Ключ: возведение в степень `d` зануляет
`b^k` (`(b^d)^k = 1`) и даёт `g^{2d·j} = (g^{2d})^j`, причём `2d·e = p−1`,
`e = (p−1)/(2d)`. -/
lemma pair_inj_three (p g b d : ℕ) [Fact p.Prime] (hg : orderOf (g : ZMod p) = p - 1)
    (hb : orderOf (b : ZMod p) = d) (hdvd2 : 2 * d ∣ p - 1)
    (hgd : ¬ p ∣ g) (hbd : ¬ p ∣ b) :
    ∀ j1 < (p - 1) / (2 * d), ∀ k1 < d, ∀ j2 < (p - 1) / (2 * d), ∀ k2 < d,
      (g ^ (2 * j1) * b ^ k1) % p = (g ^ (2 * j2) * b ^ k2) % p → j1 = j2 ∧ k1 = k2 := by
  have hg0 : (g : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p g hgd
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hdpos : 0 < d := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h2d : 0 < 2 * d := Nat.pos_of_dvd_of_pos hdvd2 (by omega)
    omega
  have he : 2 * d * ((p - 1) / (2 * d)) = p - 1 := Nat.mul_div_cancel' hdvd2
  intro j1 hj1 k1 hk1 j2 hj2 k2 hk2 heq
  have hcast : (g : ZMod p) ^ (2 * j1) * (b : ZMod p) ^ k1
      = (g : ZMod p) ^ (2 * j2) * (b : ZMod p) ^ k2 := by
    have h1 : (((g ^ (2 * j1) * b ^ k1) % p : ℕ) : ZMod p)
        = (g : ZMod p) ^ (2 * j1) * (b : ZMod p) ^ k1 := by
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have h2 : (((g ^ (2 * j2) * b ^ k2) % p : ℕ) : ZMod p)
        = (g : ZMod p) ^ (2 * j2) * (b : ZMod p) ^ k2 := by
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    rw [← h1, heq, h2]
  have hb_d : (b : ZMod p) ^ d = 1 := by
    rw [← hb]
    exact pow_orderOf_eq_one _
  have hpow_eq : (g : ZMod p) ^ (2 * d * j1) = (g : ZMod p) ^ (2 * d * j2) := by
    have h := congrArg (fun t : ZMod p => t ^ d) hcast
    have hb1 : (b : ZMod p) ^ (k1 * d) = 1 := by
      rw [pow_mul', hb_d, one_pow]
    have hb2 : (b : ZMod p) ^ (k2 * d) = 1 := by
      rw [pow_mul', hb_d, one_pow]
    have hL : ((g : ZMod p) ^ (2 * j1) * (b : ZMod p) ^ k1) ^ d
        = (g : ZMod p) ^ (2 * d * j1) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have e1 : 2 * j1 * d = 2 * d * j1 := by ring
      rw [e1, hb1, mul_one]
    have hR : ((g : ZMod p) ^ (2 * j2) * (b : ZMod p) ^ k2) ^ d
        = (g : ZMod p) ^ (2 * d * j2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have e1 : 2 * j2 * d = 2 * d * j2 := by ring
      rw [e1, hb2, mul_one]
    rw [hL, hR] at h
    exact h
  have hj : j1 = j2 := by
    rcases le_total j1 j2 with hle | hle
    · have hd_pow : (g : ZMod p) ^ (2 * d * (j2 - j1)) = 1 := by
        have hfac : (g : ZMod p) ^ (2 * d * j2)
            = (g : ZMod p) ^ (2 * d * j1) * (g : ZMod p) ^ (2 * d * (j2 - j1)) := by
          rw [← pow_add]
          congr 1
          have h1 : j1 + (j2 - j1) = j2 := by omega
          calc 2 * d * j2 = 2 * d * (j1 + (j2 - j1)) := by rw [h1]
            _ = 2 * d * j1 + 2 * d * (j2 - j1) := Nat.mul_add _ _ _
        rw [hfac] at hpow_eq
        have h1 : (g : ZMod p) ^ (2 * d * j1) * (g : ZMod p) ^ (2 * d * (j2 - j1))
            = (g : ZMod p) ^ (2 * d * j1) * 1 := by
          rw [mul_one]
          exact hpow_eq.symm
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hg0 (2 * d * j1)) h1
      have hdd : (p - 1) ∣ 2 * d * (j2 - j1) := by
        rw [← hg]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have he_dvd : (p - 1) / (2 * d) ∣ j2 - j1 := by
        rw [← he] at hdd
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2 * d)).mp hdd
      have hzero : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt he_dvd (by omega)
      omega
    · have hd_pow : (g : ZMod p) ^ (2 * d * (j1 - j2)) = 1 := by
        have hfac : (g : ZMod p) ^ (2 * d * j1)
            = (g : ZMod p) ^ (2 * d * j2) * (g : ZMod p) ^ (2 * d * (j1 - j2)) := by
          rw [← pow_add]
          congr 1
          have h1 : j2 + (j1 - j2) = j1 := by omega
          calc 2 * d * j1 = 2 * d * (j2 + (j1 - j2)) := by rw [h1]
            _ = 2 * d * j2 + 2 * d * (j1 - j2) := Nat.mul_add _ _ _
        rw [hfac] at hpow_eq
        have h1 : (g : ZMod p) ^ (2 * d * j2) * (g : ZMod p) ^ (2 * d * (j1 - j2))
            = (g : ZMod p) ^ (2 * d * j2) * 1 := by
          rw [mul_one]
          exact hpow_eq
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hg0 (2 * d * j2)) h1
      have hdd : (p - 1) ∣ 2 * d * (j1 - j2) := by
        rw [← hg]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have he_dvd : (p - 1) / (2 * d) ∣ j1 - j2 := by
        rw [← he] at hdd
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2 * d)).mp hdd
      have hzero : j1 - j2 = 0 := Nat.eq_zero_of_dvd_of_lt he_dvd (by omega)
      omega
  have hk : k1 = k2 := by
    have hb_eq : (b : ZMod p) ^ k1 = (b : ZMod p) ^ k2 := by
      have hthis := hcast
      rw [hj] at hthis
      exact mul_left_cancel₀ (zmod_pow_ne_zero p hg0 (2 * j2)) hthis
    rcases le_total k1 k2 with hle | hle
    · have hd_pow : (b : ZMod p) ^ (k2 - k1) = 1 := by
        have hfac : (b : ZMod p) ^ k2
            = (b : ZMod p) ^ k1 * (b : ZMod p) ^ (k2 - k1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hb_eq
        have h1 : (b : ZMod p) ^ k1 * (b : ZMod p) ^ (k2 - k1)
            = (b : ZMod p) ^ k1 * 1 := by
          rw [mul_one]
          exact hb_eq.symm
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hb0 k1) h1
      have hdd : d ∣ k2 - k1 := by
        rw [← hb]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have hzero : k2 - k1 = 0 := Nat.eq_zero_of_dvd_of_lt hdd (by omega)
      omega
    · have hd_pow : (b : ZMod p) ^ (k1 - k2) = 1 := by
        have hfac : (b : ZMod p) ^ k1
            = (b : ZMod p) ^ k2 * (b : ZMod p) ^ (k1 - k2) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hfac] at hb_eq
        have h1 : (b : ZMod p) ^ k2 * (b : ZMod p) ^ (k1 - k2)
            = (b : ZMod p) ^ k2 * 1 := by
          rw [mul_one]
          exact hb_eq
        exact mul_left_cancel₀ (zmod_pow_ne_zero p hb0 k2) h1
      have hdd : d ∣ k1 - k2 := by
        rw [← hb]
        exact orderOf_dvd_iff_pow_eq_one.mpr hd_pow
      have hzero : k1 - k2 = 0 := Nat.eq_zero_of_dvd_of_lt hdd (by omega)
      omega
  exact ⟨hj, hk⟩

/-- **Thm 3, слой реиндексации**: `Σ_j T_j = S_QR` — сумма всех цифр периодов
`b_j/p`, `b_j = g^{2j}` (`j = 0,…,(p−1)/(2d)−1`), равна сумме `θ_b` по
квадратичным вычетам. Биективность `(j,k) ↦ g^{2j}·b^k mod p` на QR. -/
lemma sum_Tj_eq_Sqr (p b g d : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hg : orderOf (g : ZMod p) = p - 1) (hb : orderOf (b : ZMod p) = d)
    (hdvd2 : 2 * d ∣ p - 1) (hgd : ¬ p ∣ g) (hbd : ¬ p ∣ b)
    (hchi_b : GiriSurvey.chi2 p (b : ZMod p) = 1) :
    (∑ j ∈ Finset.range ((p - 1) / (2 * d)), Tj p b g d j) = GiriSurvey.Sqr p b := by
  classical
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hg0 : (g : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p g hgd
  have he : 2 * d * ((p - 1) / (2 * d)) = p - 1 := Nat.mul_div_cancel' hdvd2
  set φ : ℕ × ℕ → ℕ := fun w => (g ^ (2 * w.1) * b ^ w.2) % p with hφ
  set Pd : Finset (ℕ × ℕ) :=
    Finset.range ((p - 1) / (2 * d)) ×ˢ Finset.range d with hPd
  set QR : Finset ℕ :=
    (Finset.Icc 1 (p - 1)).filter (fun y : ℕ => GiriSurvey.chi2 p (y : ZMod p) = 1)
    with hQR
  have hinj : Set.InjOn φ ↑Pd := by
    intro w hw w' hw' heqw
    rcases Finset.mem_product.mp hw with ⟨hw1, hw2⟩
    rcases Finset.mem_product.mp hw' with ⟨hw1', hw2'⟩
    rcases Finset.mem_range.mp hw1 with hj1
    rcases Finset.mem_range.mp hw2 with hk1
    rcases Finset.mem_range.mp hw1' with hj2
    rcases Finset.mem_range.mp hw2' with hk2
    have h := pair_inj_three p g b d hg hb hdvd2 hgd hbd
      w.1 hj1 w.2 hk1 w'.1 hj2 w'.2 hk2 heqw
    exact Prod.ext h.1 h.2
  have hmem : ∀ w ∈ Pd, φ w ∈ QR := by
    intro w _
    have hχ : GiriSurvey.chi2 p (φ w : ZMod p) = 1 := by
      change GiriSurvey.chi2 p ((((g ^ (2 * w.1) * b ^ w.2) % p : ℕ) : ZMod p)) = 1
      rw [GiriSurvey.zmod_mod_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, map_mul,
        chi2_pow p (g : ZMod p) (2 * w.1), chi2_pow p (b : ZMod p) w.2, hchi_b]
      have hgsq : GiriSurvey.chi2 p (g : ZMod p) * GiriSurvey.chi2 p (g : ZMod p) = 1 :=
        GiriSurvey.chi2_sq p hg0
      have hg2 : GiriSurvey.chi2 p (g : ZMod p) ^ (2 * w.1) = 1 := by
        rw [pow_mul]
        have h2 : GiriSurvey.chi2 p (g : ZMod p) ^ 2 = 1 := by
          rw [pow_two]
          exact hgsq
        rw [h2, one_pow]
      rw [hg2, one_pow, mul_one]
    refine Finset.mem_filter.mpr ⟨?_, hχ⟩
    change (((g ^ (2 * w.1) * b ^ w.2) % p : ℕ)) ∈ Finset.Icc 1 (p - 1)
    exact mod_mem_Icc p (g ^ (2 * w.1) * b ^ w.2) (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      exact mul_ne_zero (zmod_pow_ne_zero p hg0 (2 * w.1))
        (zmod_pow_ne_zero p hb0 w.2))
  have hcard_img : (Pd.image φ).card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj, hPd, Finset.card_product, Finset.card_range,
      Finset.card_range]
    have h1 : 2 * (((p - 1) / (2 * d)) * d) = p - 1 := by
      calc 2 * (((p - 1) / (2 * d)) * d) = (2 * d) * ((p - 1) / (2 * d)) := by ring
        _ = p - 1 := he
    omega
  have himg : Pd.image φ = QR := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      exact hmem w hw
    · rw [hQR, card_qr p hp4, hcard_img]
  have hsum_pairs : (∑ w ∈ Pd, GiriSurvey.theta p b (g ^ (2 * w.1) * b ^ w.2))
      = ∑ y ∈ QR, GiriSurvey.theta p b y := by
    have h1 : (∑ w ∈ Pd, GiriSurvey.theta p b (g ^ (2 * w.1) * b ^ w.2))
        = ∑ w ∈ Pd, GiriSurvey.theta p b (φ w) :=
      Finset.sum_congr rfl (fun w _ => theta_mod p b (g ^ (2 * w.1) * b ^ w.2))
    rw [h1, ← Finset.sum_image (f := fun y => GiriSurvey.theta p b y) hinj, himg]
  have hpair : (∑ j ∈ Finset.range ((p - 1) / (2 * d)), Tj p b g d j)
      = ∑ w ∈ Pd, GiriSurvey.theta p b (g ^ (2 * w.1) * b ^ w.2) := by
    have h1 : (∑ x ∈ Finset.range ((p - 1) / (2 * d)) ×ˢ Finset.range d,
            GiriSurvey.theta p b (g ^ (2 * x.1) * b ^ x.2))
        = ∑ j ∈ Finset.range ((p - 1) / (2 * d)), Tj p b g d j := by
      rw [Finset.sum_product (Finset.range ((p - 1) / (2 * d))) (Finset.range d)
        (fun x : ℕ × ℕ => GiriSurvey.theta p b (g ^ (2 * x.1) * b ^ x.2))]
      apply Finset.sum_congr rfl
      intro j _
      unfold Tj
      rfl
    rw [hPd, ← h1]
  rw [hpair, hsum_pairs]
  show (∑ y ∈ QR, GiriSurvey.theta p b y)
      = ∑ k ∈ (Finset.Icc 1 (p - 1)).filter
          (fun k : ℕ => GiriSurvey.chi2 p (k : ZMod p) = 1), GiriSurvey.theta p b k
  rw [hQR]

/-- ⭐ **Theorem 3 (21) обзора, общая форма**: для простого `p ≡ 3 (mod 4)`, `p > 3`,
квадратичного вычета `b ≥ 2` (`χ₂(b) = 1`), первообразного корня `g` и
`d = ord_p(b)`: сумма `S_0 + … + S_{(p−1)/(2d) − 1}` сумм ВСЕХ цифр периодов
`b_j/p`, `b_j = g^{2j}`, равна `(b−1)(p−1)/4 − (b−1)h₂⁻/2`. -/
theorem thm3_general (p b g d : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp : 3 < p)
    (hb2 : 2 ≤ b) (hbd : ¬ p ∣ b) (hgd : ¬ p ∣ g)
    (hchi_b : GiriSurvey.chi2 p (b : ZMod p) = 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hb : orderOf (b : ZMod p) = d) :
    ((∑ j ∈ Finset.range ((p - 1) / (2 * d)), Tj p b g d j : ℕ) : ℂ)
      = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 - ((b : ℂ) - 1) * h2 p / 2 := by
  have hp2 : p ≠ 2 := by omega
  have hb0 : (b : ZMod p) ≠ 0 := GiriSurvey.zmod_natCast_ne_zero p b hbd
  have hbm : (b : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hpp : p / 2 = (p - 1) / 2 := by omega
    have h := hchi_b
    rw [GiriSurvey.chi2_apply, quadraticChar_eq_pow_of_char_ne_two hF hb0, hcard, hpp] at h
    by_contra hne
    rw [if_neg hne] at h
    norm_num at h
  have hdvd_half : d ∣ (p - 1) / 2 := by
    rw [← hb]
    exact orderOf_dvd_iff_pow_eq_one.mpr hbm
  have hpd2 : 2 * ((p - 1) / 2) = p - 1 := by
    have hpodd : p % 2 = 1 := by
      rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨t, ht⟩
      omega
    omega
  have hdvd2 : 2 * d ∣ p - 1 := by
    obtain ⟨m, hm⟩ := hdvd_half
    refine ⟨m, ?_⟩
    calc p - 1 = 2 * ((p - 1) / 2) := hpd2.symm
      _ = 2 * (d * m) := by rw [hm]
      _ = 2 * d * m := by ring
  have hsum := sum_Tj_eq_Sqr p b g d hp4 hp hg hb hdvd2 hgd hbd hchi_b
  rw [hsum]
  have hdev := GiriSurvey.giri_q2_deviation p b hbd
  rw [hchi_b] at hdev
  have hB : (GiriSurvey.Sqr p b : ℂ)
      = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4
        + ((b : ℂ) - 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by
    rw [sub_eq_iff_eq_add] at hdev
    calc (GiriSurvey.Sqr p b : ℂ)
        = (((b : ℂ) - 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2)
            + ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 := hdev
      _ = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4
            + ((b : ℂ) - 1) * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by ring
  rw [hB]
  unfold h2
  ring

end GiriSurvey2
