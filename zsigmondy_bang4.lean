import Mathlib
import zsigmondy_bang_pilot
import zsigmondy_bang2
import zsigmondy_bang3

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 4: `n = p * q` (классификация порядков + оценки)

Продолжение компонент 1–3 (`zsigmondy_bang_pilot`, `zsigmondy_bang2`,
`zsigmondy_bang3`). Компонента 3 закрыла **все простые степени** `n = p ^ k`.
Здесь закрывается следующий качественно новый класс — **произведения двух
различных простых** `n = p * q` (все `a ≥ 2`, единственное исключение —
`(a, n) = (2, 6)`, классика Банга):

* §1 — вспомогательные леммы: нечётность геометрической суммы с нечётным
  числом слагаемых; LTE-обёртка `v_p(x ^ n - 1) = v_p(x - 1) + v_p(n)`;
  классификация делителей `r * s` (coprime-трюк); числовое ядро оценок;
* §2 — **главная лемма** `exists_primitivePrimeDivisor_mul_lt` для `r < s`:
  `U = ∑_{i<s} (a^r)^i`, `U * (a^r - 1) = a^(r*s) - 1`. От противного: если у
  `a^(r*s) - 1` нет примитивного делителя, то каждый простой `t ∣ U` имеет
  `ord_t(a) ∈ {1, r, s}` (порядок делит `r*s`, но не равен `r*s`), а
  LTE-вычисления дают `U ∣ (a^s - 1) * s`; с другой стороны `U ≥ a^(r(s-1))`,
  и числовое неравенство `s * a^s ≤ a^(r(s-1))` даёт противоречие;
* §3 — **главная теорема** `exists_primitivePrimeDivisor_mul` для любых
  различных простых `p`, `q` (исключение `(a, p*q) = (2, 6)`), и объединение
  с компонентой 3: все `n`, являющиеся простой степенью или произведением
  двух различных простых (то есть все `n` с `Ω(n) ≤ 2`);
* §4 — витрины: 9 свидетелей (`n = 6, 10, 14, 15, 21, 22, 35`), демонстрации
  нового механизма (значения `U`, порядки `e = r`, `e = s`, оценки `v_t`),
  следствия `bang_six, bang_ten, bang_fourteen, bang_fifteen, bang_twentyone,
  bang_twentytwo, bang_thirtyfive`;
* §5 — честный статус (комментарий).

Отчёт: `ath/research/zsigmondy_pr4_report.md`.
-/

namespace ZsigmondyBang4

open ZsigmondyBang ZsigmondyBang2

-- ============================================================
-- §1. ВСПОМОГАТЕЛЬНЫЕ ЛЕММЫ: ЧЁТНОСТЬ, LTE, ДЕЛИТЕЛИ ПРОИЗВЕДЕНИЯ
-- ============================================================

/-- Геометрическая сумма `∑_{i<s} x ^ i` с **нечётным** числом слагаемых `s`
нечётна (при любом `x`): чётное `x` оставляет в сумме mod 2 только `i = 0`,
а нечётное `x` даёт `s` нечётных слагаемых. -/
lemma odd_geom_sum {x s : ℕ} (hs : Odd s) : Odd (∑ i ∈ Finset.range s, x ^ i) := by
  rw [← ZMod.natCast_eq_one_iff_odd]
  rw [Nat.cast_sum]
  rcases Nat.even_or_odd x with hx | hx
  · have hx0 : (x : ZMod 2) = 0 := hx.natCast_zmod_two
    have hterm : ∀ i ∈ Finset.range s, ((x ^ i : ℕ) : ZMod 2) = if i = 0 then 1 else 0 := by
      intro i _
      rw [Nat.cast_pow, hx0]
      by_cases hi : i = 0
      · subst hi; simp
      · rw [zero_pow hi]
        simp [hi]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_eq_single (0 : ℕ)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h0
      exact absurd (Finset.mem_range.mpr hs.pos) h0
  · have hx1 : (x : ZMod 2) = 1 := hx.natCast_zmod_two
    calc ∑ i ∈ Finset.range s, ((x ^ i : ℕ) : ZMod 2)
        = ∑ i ∈ Finset.range s, (1 : ZMod 2) :=
          Finset.sum_congr rfl fun i _ => by rw [Nat.cast_pow, hx1, one_pow]
      _ = (s : ZMod 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ = 1 := hs.natCast_zmod_two

/-- **LTE-обёртка с произвольным показателем**: для нечётного простого `p`,
`1 < x`, `p ∣ x - 1` и `n ≠ 0`:
`v_p(x ^ n - 1) = v_p(x - 1) + v_p(n)` (mathlib `padicValNat.pow_sub_pow`). -/
lemma padicValNat_pow_sub_one_of_dvd_sub_one {p x n : ℕ} [Fact p.Prime] (hp : Odd p)
    (hx : 1 < x) (hpx : p ∣ x - 1) (hn : n ≠ 0) :
    padicValNat p (x ^ n - 1) = padicValNat p (x - 1) + padicValNat p n := by
  have hpx' : ¬ p ∣ x := by
    intro h
    have h1 : p ∣ x - (x - 1) := Nat.dvd_sub h hpx
    rw [Nat.sub_sub_self (by omega : 1 ≤ x)] at h1
    exact (Fact.out (p := p.Prime)).not_dvd_one h1
  have h := padicValNat.pow_sub_pow (y := 1) hp hx hpx hpx' (n := n) hn
  simpa using h

/-- **Классификация при делении на простое**: если `e ∣ r * s`, но `e ∤ r`
(`s` — простое), то `s ∣ e`. (Coprime-трюк: `s` взаимно просто с `e`, поэтому
из `s ∣ e * k` следует `s ∣ k`.) -/
lemma dvd_of_dvd_mul_prime_of_not_dvd {e r s : ℕ} (hs : s.Prime) (h : e ∣ r * s)
    (he : ¬ e ∣ r) : s ∣ e := by
  by_contra hse
  obtain ⟨k, hk⟩ := h
  have hcop : Nat.Coprime s e := (hs.coprime_iff_not_dvd).mpr hse
  have hsk : s ∣ k := hcop.dvd_of_dvd_mul_left (by rw [← hk]; exact dvd_mul_left s r)
  obtain ⟨m, hm⟩ := hsk
  refine he ?_
  refine ⟨m, ?_⟩
  have h2 : r * s = e * m * s := by rw [hk, hm]; ring
  exact mul_right_cancel₀ hs.ne_zero h2

/-- Числовое ядро оценок: `s ≤ 2 ^ (s - 2)` при `s ≥ 4`. -/
lemma self_le_two_pow_sub_two : ∀ s : ℕ, 4 ≤ s → s ≤ 2 ^ (s - 2) := by
  intro s
  induction s with
  | zero => omega
  | succ s ih =>
    intro hs
    by_cases h4 : 4 ≤ s
    · have ih' : s ≤ 2 ^ (s - 2) := ih h4
      have h1 : s + 1 ≤ 2 * s := by omega
      have h2 : 2 * s ≤ 2 * 2 ^ (s - 2) := Nat.mul_le_mul_left 2 ih'
      have h3 : 2 * 2 ^ (s - 2) = 2 ^ (s - 1) := by
        rw [mul_comm, ← pow_succ]
        congr 1
        omega
      have h5 : s - 1 = s + 1 - 2 := by omega
      calc s + 1 ≤ 2 * s := h1
        _ ≤ 2 * 2 ^ (s - 2) := h2
        _ = 2 ^ (s - 1) := h3
        _ = 2 ^ (s + 1 - 2) := by rw [h5]
    · have h3 : s = 3 := by omega
      subst h3
      norm_num

/-- **Числовое ядро главной леммы**: для различных простых `r < s`, `a ≥ 2`
и любого `a ≥ 2` (кроме исключения `(a, r, s) = (2, 2, 3)`) имеем
`s * a ^ s ≤ a ^ (r * (s - 1))`. Эквивалентно `s ≤ a ^ (r * (s - 1) - s)`. -/
lemma s_mul_pow_le_pow_of_prime_lt {a r s : ℕ} (ha : 2 ≤ a) (hr : r.Prime) (hs : s.Prime)
    (hrs : r < s) (hexc : ¬ (a = 2 ∧ r = 2 ∧ s = 3)) :
    s * a ^ s ≤ a ^ (r * (s - 1)) := by
  have hr2 : 2 ≤ r := hr.two_le
  have hs2 : 2 ≤ s := by omega
  have hs0 : s ≠ 0 := by omega
  have hss : s ≤ r * (s - 1) := by
    calc s ≤ 2 * (s - 1) := by omega
      _ ≤ r * (s - 1) := Nat.mul_le_mul_right (s - 1) hr2
  have key : s ≤ a ^ (r * (s - 1) - s) := by
    rcases hr.eq_two_or_odd' with h2 | hodd
    · -- r = 2: нужно s ≤ a ^ (s - 2)
      subst h2
      rw [show 2 * (s - 1) - s = s - 2 by omega]
      rcases eq_or_lt_of_le ha with h2a | h3a
      · -- a = 2: исключение только (2,2,3), поэтому s ≥ 5
        subst h2a
        have hs3 : s ≠ 3 := fun h3 => hexc ⟨rfl, rfl, h3⟩
        have hs5 : 5 ≤ s := by
          rcases hs.eq_two_or_odd' with h2s | hodd
          · omega
          · obtain ⟨k, hk⟩ := hodd
            omega
        exact self_le_two_pow_sub_two s (by omega)
      · -- a ≥ 3
        have h3 : 3 ≤ a := by omega
        by_cases hs3 : s = 3
        · subst hs3
          simpa using h3
        · have hs5 : 5 ≤ s := by
            rcases hs.eq_two_or_odd' with h2s | hodd
            · omega
            · obtain ⟨k, hk⟩ := hodd
              omega
          calc s ≤ 2 ^ (s - 2) := self_le_two_pow_sub_two s (by omega)
            _ ≤ a ^ (s - 2) := Nat.pow_le_pow_left ha _
    · -- r ≥ 3 (нечётное): показатель r*(s-1) - s ≥ s + 1, значит
      -- s ≤ 2^(s+1) ≤ 2^(r*(s-1)-s) ≤ a^(...)
      have hr3 : 3 ≤ r := by
        rcases lt_or_eq_of_le hr2 with h | h
        · omega
        · obtain ⟨k, hk⟩ := hodd
          omega
      have hs5 : 5 ≤ s := by
        rcases hs.eq_two_or_odd' with h2s | hodd
        · omega
        · obtain ⟨k, hk⟩ := hodd
          omega
      have hE : s + 1 ≤ r * (s - 1) - s := by
        have h1 : 2 * s + 1 ≤ r * (s - 1) :=
          le_trans (by omega : 2 * s + 1 ≤ 3 * (s - 1))
            (Nat.mul_le_mul_right (s - 1) hr3)
        omega
      calc s ≤ 2 ^ (s + 1) := by
            have : s < 2 ^ (s + 1) := lt_of_lt_of_le s.lt_two_pow_self
              (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : s ≤ s + 1))
            omega
        _ ≤ 2 ^ (r * (s - 1) - s) := Nat.pow_le_pow_right (by norm_num : 0 < 2) hE
        _ ≤ a ^ (r * (s - 1) - s) := Nat.pow_le_pow_left ha _
  calc s * a ^ s ≤ a ^ (r * (s - 1) - s) * a ^ s := Nat.mul_le_mul_right _ key
    _ = a ^ (r * (s - 1) - s + s) := (pow_add a _ s).symm
    _ = a ^ (r * (s - 1)) := by rw [Nat.sub_add_cancel hss]

-- ============================================================
-- §2. ГЛАВНАЯ ЛЕММА: n = r * s ДЛЯ РАЗЛИЧНЫХ ПРОСТЫХ r < s
-- ============================================================

/-- **Банг для `n = r * s`** (`r < s` — простые, т.е. включая `r = 2`), все
`a ≥ 2`, кроме исключения `(a, r, s) = (2, 2, 3)` (то есть `(a, n) = (2, 6)`).

Схема (новая по сравнению с компонентой 3). Пусть `U = ∑_{i<s} (a^r)^i`, так
что `U * (a^r - 1) = a^(r*s) - 1` и `U ≥ a^(r(s-1))`. Если у `a^(r*s) - 1`
нет примитивного делителя, то для каждого простого `t ∣ U` порядок
`e = ord_t(a)` делит `r*s` и не равен `r*s`; разбор `t ∣ a - 1` /
`t ∣ a^r - 1` / иначе (с использованием `t ∤ a^r - 1 ⟹ s ∣ e` и теоремы
Ферма для `t = r`) даёт `v_t(U) ≤ v_t((a^s - 1) * s)`, то есть
`U ∣ (a^s - 1) * s`. Тогда
`a^(r(s-1)) ≤ U ≤ (a^s - 1) * s < s * a^s ≤ a^(r(s-1))` — противоречие
(последнее неравенство — числовая лемма §1; она ломается ровно при
`(a, r, s) = (2, 2, 3)`). -/
theorem exists_primitivePrimeDivisor_mul_lt {a r s : ℕ} (ha : 2 ≤ a) (hr : r.Prime)
    (hs : s.Prime) (hrs : r < s) (hexc : ¬ (a = 2 ∧ r = 2 ∧ s = 3)) :
    ∃ d, IsPrimitivePrimeDivisor a (r * s) d := by
  by_contra hno
  have hno' : ∀ d : ℕ, ¬ IsPrimitivePrimeDivisor a (r * s) d := fun d hd => hno ⟨d, hd⟩
  have ha1 : 1 ≤ a := by omega
  have hr2 : 2 ≤ r := hr.two_le
  have hrpos : 0 < r := hr.pos
  have hspos : 0 < s := hs.pos
  have hs2 : 2 ≤ s := by omega
  have hsodd : Odd s := hs.odd_of_ne_two (by omega)
  have hn1 : 1 ≤ r * s := Nat.mul_pos hrpos hspos
  have hn0 : r * s ≠ 0 := ne_of_gt (Nat.mul_pos hrpos hspos)
  have har2 : 2 ≤ a ^ r := by
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ r := Nat.pow_le_pow_right (by omega : 0 < a) hr.one_le
  have har1 : 1 ≤ a ^ r := by omega
  have harne : a ^ r - 1 ≠ 0 := by omega
  have has2 : 2 ≤ a ^ s := by
    calc 2 ≤ a := ha
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ s := Nat.pow_le_pow_right (by omega : 0 < a) hs.one_le
  have hasne : a ^ s - 1 ≠ 0 := by omega
  set U : ℕ := ∑ i ∈ Finset.range s, (a ^ r) ^ i with hU
  have hU0 : U ≠ 0 := by
    rw [hU]
    exact ne_of_gt (ZsigmondyBang3.geom_sum_pos (x := a ^ r) (by omega))
  have hUodd : Odd U := by
    rw [hU]
    exact odd_geom_sum hsodd
  have hW : U * (a ^ r - 1) = a ^ (r * s) - 1 := by
    rw [hU]
    have h := geom_sum_mul_of_one_le (x := a ^ r) (by omega : 1 ≤ a ^ r) s
    rw [← pow_mul] at h
    exact h
  -- Ключевая делимость: U ∣ (a^s - 1) * s
  have hU_dvd : U ∣ (a ^ s - 1) * s := by
    refine (Nat.factorization_le_iff_dvd hU0 (mul_ne_zero hasne (by omega : s ≠ 0))).mp ?_
    rw [Finsupp.le_def]
    intro t
    rw [Nat.factorization_mul hasne (by omega : s ≠ 0), Finsupp.add_apply]
    by_cases ht : t.Prime
    · rw [Nat.factorization_def U ht, Nat.factorization_def (a ^ s - 1) ht,
        Nat.factorization_def s ht]
      by_cases htU : t ∣ U
      · haveI : Fact t.Prime := ⟨ht⟩
        have htodd : Odd t := by
          rcases ht.eq_two_or_odd' with h2 | hodd
          · exfalso
            rw [h2] at htU
            exact (Nat.not_even_iff_odd.mpr hUodd) (even_iff_two_dvd.mpr htU)
          · exact hodd
        have htW : t ∣ a ^ (r * s) - 1 := by
          rw [← hW]
          exact dvd_mul_of_dvd_left htU (a ^ r - 1)
        have hta : ¬ t ∣ a := by
          intro hta
          have h1 : t ∣ a ^ (r * s) := hta.trans (dvd_pow_self a (by omega : r * s ≠ 0))
          have h2 : t ∣ a ^ (r * s) - (a ^ (r * s) - 1) := Nat.dvd_sub h1 htW
          rw [Nat.sub_sub_self (one_le_pow_of_one_le ha1)] at h2
          exact ht.not_dvd_one h2
        have hmul := padicValNat.mul (p := t) hU0 harne
        rw [hW] at hmul
        by_cases h1 : t ∣ a - 1
        · -- случай e = 1: v_t(U) = v_t(s)
          have hA := padicValNat_pow_sub_one_of_dvd_sub_one (p := t) htodd ha h1 (n := r * s) hn0
          have hB := padicValNat_pow_sub_one_of_dvd_sub_one (p := t) htodd ha h1 (n := r)
            (by omega : r ≠ 0)
          have hrs' : padicValNat t (r * s) = padicValNat t r + padicValNat t s :=
            padicValNat.mul (ne_of_gt hrpos) (ne_of_gt hspos)
          omega
        · by_cases h2 : t ∣ a ^ r - 1
          · -- случай e = r: v_t(U) = v_t(s)
            have hL := padicValNat.pow_sub_pow (p := t) htodd (x := a ^ r) (y := 1)
              (by omega : 1 < a ^ r) h2 (by
                intro h
                have h3 : t ∣ a ^ r - (a ^ r - 1) := Nat.dvd_sub h h2
                rw [Nat.sub_sub_self har1] at h3
                exact ht.not_dvd_one h3)
              (n := s) (by omega : s ≠ 0)
            have hL' : padicValNat t (a ^ (r * s) - 1) =
                padicValNat t (a ^ r - 1) + padicValNat t s := by
              have h := hL
              rw [← pow_mul, one_pow] at h
              exact h
            omega
          · -- случай e = s (основной): v_t(U) = v_t(a^s - 1)
            have he_dvd : orderOf (a : ZMod t) ∣ r * s :=
              orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_dvd_sub_one ha1 htW)
            have henr : ¬ orderOf (a : ZMod t) ∣ r := fun her =>
              h2 (dvd_sub_one_of_orderOf_dvd ha1 her)
            have hse : s ∣ orderOf (a : ZMod t) :=
              dvd_of_dvd_mul_prime_of_not_dvd hs he_dvd henr
            obtain ⟨f, hf⟩ := hse
            have hfr : f ∣ r := by
              have hm : s * f ∣ r * s := by rw [← hf]; exact he_dvd
              rw [mul_comm r s] at hm
              exact (Nat.mul_dvd_mul_iff_left hspos).mp hm
            have he_eq_s : orderOf (a : ZMod t) = s := by
              rcases (Nat.dvd_prime hr).mp hfr with hf1 | hfr'
              · rw [hf1, mul_one] at hf
                exact hf
              · exfalso
                have heq : orderOf (a : ZMod t) = r * s := by rw [hf, hfr', mul_comm]
                exact hno' t (isPrimitivePrimeDivisor_of_orderOf ha1 hn1 ht heq)
            have htr : t ≠ r := by
              intro htr
              have hne0 : (a : ZMod t) ≠ 0 := fun h0 =>
                hta ((ZMod.natCast_eq_zero_iff a t).mp h0)
              have hF : (a : ZMod t) ^ (t - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
              have hdvd : orderOf (a : ZMod t) ∣ t - 1 :=
                orderOf_dvd_iff_pow_eq_one.mpr hF
              have hsdvd : s ∣ t - 1 := he_eq_s ▸ hdvd
              have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt ht.one_lt) hsdvd
              omega
            have hts : t ∣ a ^ s - 1 :=
              dvd_sub_one_of_orderOf_dvd ha1 (by rw [he_eq_s])
            have hL := padicValNat.pow_sub_pow (p := t) htodd (x := a ^ s) (y := 1)
              (by omega : 1 < a ^ s) hts (by
                intro h
                have h3 : t ∣ a ^ s - (a ^ s - 1) := Nat.dvd_sub h hts
                rw [Nat.sub_sub_self (one_le_pow_of_one_le ha1)] at h3
                exact ht.not_dvd_one h3)
              (n := r) (ne_of_gt hrpos)
            have hL' : padicValNat t (a ^ (r * s) - 1) =
                padicValNat t (a ^ s - 1) + padicValNat t r := by
              have h := hL
              rw [← pow_mul, one_pow] at h
              rwa [mul_comm s r] at h
            have hxr0 : padicValNat t (a ^ r - 1) = 0 := padicValNat.eq_zero_of_not_dvd h2
            have hvr0 : padicValNat t r = 0 :=
              padicValNat.eq_zero_of_not_dvd (by
                rw [Nat.prime_dvd_prime_iff_eq ht hr]
                exact htr)
            omega
      · rw [padicValNat.eq_zero_of_not_dvd htU]
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ ht]
      omega
  have hU_le : U ≤ (a ^ s - 1) * s :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hU_dvd
  have hU_ge : a ^ (r * (s - 1)) ≤ U := by
    have hmem : s - 1 ∈ Finset.range s := Finset.mem_range.mpr (by omega)
    rw [hU]
    calc a ^ (r * (s - 1)) = (a ^ r) ^ (s - 1) := pow_mul a r (s - 1)
      _ ≤ ∑ i ∈ Finset.range s, (a ^ r) ^ i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem
  have hnum : s * a ^ s ≤ a ^ (r * (s - 1)) :=
    s_mul_pow_le_pow_of_prime_lt ha hr hs hrs hexc
  have hlt : (a ^ s - 1) * s < s * a ^ s := by
    have h1 : a ^ s - 1 < a ^ s := by omega
    calc (a ^ s - 1) * s = s * (a ^ s - 1) := mul_comm _ _
      _ < s * a ^ s := mul_lt_mul_of_pos_left h1 hspos
  exact absurd (lt_of_le_of_lt (le_trans hU_ge hU_le) hlt) (not_lt.mpr hnum)

-- ============================================================
-- §3. ГЛАВНАЯ ТЕОРЕМА: n = p * q ДЛЯ ЛЮБЫХ РАЗЛИЧНЫХ ПРОСТЫХ
-- ============================================================

/-- **Банг для `n = p * q`** (различные простые), для всех `a ≥ 2`,
с единственным исключением `(a, n) = (2, 6)`. -/
theorem exists_primitivePrimeDivisor_mul {a p q : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hexc : ¬ (a = 2 ∧ p * q = 6)) :
    ∃ d, IsPrimitivePrimeDivisor a (p * q) d := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hexc' : ¬ (a = 2 ∧ p = 2 ∧ q = 3) := by
      rintro ⟨h1, h2, h3⟩
      exact hexc ⟨h1, by rw [h2, h3]⟩
    exact exists_primitivePrimeDivisor_mul_lt ha hp hq hlt hexc'
  · have hexc' : ¬ (a = 2 ∧ q = 2 ∧ p = 3) := by
      rintro ⟨h1, h2, h3⟩
      exact hexc ⟨h1, by rw [h2, h3]⟩
    have h := exists_primitivePrimeDivisor_mul_lt (a := a) (r := q) (s := p) ha hq hp hgt hexc'
    simpa [mul_comm] using h

/-- **Объединение компонент 3 и 4**: для всех `n`, являющихся простой степенью
`p ^ k` (`k ≥ 1`) или произведением двух различных простых `p * q`
(то есть всех `n` с `Ω(n) ≤ 2`), число `a ^ n - 1` имеет примитивный простой
делитель при всех `a ≥ 2`, с точными классическими исключениями. -/
theorem exists_primitivePrimeDivisor_of_prime_pow_or_mul {a n : ℕ} (ha : 2 ≤ a)
    (h : (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p ^ k ∧ ¬ (p = 2 ∧ k = 1 ∧ ∃ j, a + 1 = 2 ^ j)) ∨
         (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q ∧ ¬ (a = 2 ∧ n = 6))) :
    ∃ d, IsPrimitivePrimeDivisor a n d := by
  rcases h with ⟨p, k, hp, hk, rfl, hexc⟩ | ⟨p, q, hp, hq, hpq, rfl, hexc⟩
  · exact ZsigmondyBang3.exists_primitivePrimeDivisor_of_prime_pow ha hp hk hexc
  · exact exists_primitivePrimeDivisor_mul ha hp hq hpq hexc

-- ============================================================
-- §4. ВИТРИНЫ
-- ============================================================

/-- (3, 6): q = 7 (3⁶ − 1 = 728 = 2³ · 7 · 13; ord_7(3) = 6). Новый класс
`n = 2 * 3` (исключение только при `a = 2`). -/
theorem witness_three_six_seven : IsPrimitivePrimeDivisor 3 6 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 10): q = 11 (2¹⁰ − 1 = 1023 = 3 · 11 · 31; ord_11(2) = 10). -/
theorem witness_two_ten_eleven : IsPrimitivePrimeDivisor 2 10 11 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (3, 10): q = 61 (3¹⁰ − 1 = 59048 = 2³ · 11² · 61; ord_61(3) = 10). -/
theorem witness_three_ten_sixtyone : IsPrimitivePrimeDivisor 3 10 61 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 14): q = 43 (2¹⁴ − 1 = 16383 = 3 · 43 · 127; ord_43(2) = 14). -/
theorem witness_two_fourteen_fortythree : IsPrimitivePrimeDivisor 2 14 43 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 15): q = 151 (2¹⁵ − 1 = 32767 = 7 · 31 · 151; ord_151(2) = 15). -/
theorem witness_two_fifteen_onehundredfiftyone : IsPrimitivePrimeDivisor 2 15 151 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm1 hmlt
  interval_cases m <;> norm_num

/-- (2, 21): q = 337 (2²¹ − 1 = 7² · 127 · 337). Примитивность проверена по
делителям `21` — критерий `isPrimitiveDivisor_iff_forall_dvd`. -/
theorem witness_two_twentyone_337 : IsPrimitivePrimeDivisor 2 21 337 := by
  refine ⟨by norm_num, ?_⟩
  rw [isPrimitiveDivisor_iff_forall_dvd (by norm_num : 1 ≤ (2 : ℕ))]
  refine ⟨by norm_num, ?_⟩
  intro m hm hm1 hmlt
  have hmle : m ≤ 21 := Nat.le_of_dvd (by norm_num) hm
  interval_cases m <;> norm_num

/-- (2, 22): q = 683 (2²² − 1 = 3 · 23 · 89 · 683). По делителям `22`. -/
theorem witness_two_twentytwo_683 : IsPrimitivePrimeDivisor 2 22 683 := by
  refine ⟨by norm_num, ?_⟩
  rw [isPrimitiveDivisor_iff_forall_dvd (by norm_num : 1 ≤ (2 : ℕ))]
  refine ⟨by norm_num, ?_⟩
  intro m hm hm1 hmlt
  have hmle : m ≤ 22 := Nat.le_of_dvd (by norm_num) hm
  interval_cases m <;> norm_num

/-- (2, 35): q = 71 (2³⁵ − 1 = 31 · 71 · 127 · 122921). По делителям `35`. -/
theorem witness_two_thirtyfive_seventyone : IsPrimitivePrimeDivisor 2 35 71 := by
  refine ⟨by norm_num, ?_⟩
  rw [isPrimitiveDivisor_iff_forall_dvd (by norm_num : 1 ≤ (2 : ℕ))]
  refine ⟨by norm_num, ?_⟩
  intro m hm hm1 hmlt
  have hmle : m ≤ 35 := Nat.le_of_dvd (by norm_num) hm
  interval_cases m <;> norm_num

/-- (5, 15): q = 181 (5¹⁵ − 1 = 2² · 11 · 31 · 71 · 181 · 1741). По делителям `15`. -/
theorem witness_five_fifteen_onehundredeightyone : IsPrimitivePrimeDivisor 5 15 181 := by
  refine ⟨by norm_num, ?_⟩
  rw [isPrimitiveDivisor_iff_forall_dvd (by norm_num : 1 ≤ (5 : ℕ))]
  refine ⟨by norm_num, ?_⟩
  intro m hm hm1 hmlt
  have hmle : m ≤ 15 := Nat.le_of_dvd (by norm_num) hm
  interval_cases m <;> norm_num

-- ---- Демонстрации нового механизма ----

/-- Значение `U` для `(a, r, s) = (2, 3, 5)`: `∑_{i<5} (2³)^i = 4681 = 31 · 151`. -/
theorem demo_U_two_three_five : (∑ i ∈ Finset.range 5, ((2 : ℕ) ^ 3) ^ i) = 4681 := by
  norm_num [Finset.sum_range_succ]

/-- Значение `U` для `(a, r, s) = (2, 3, 7)`: `∑_{i<7} (2³)^i = 299593 = 7 · 127 · 337`. -/
theorem demo_U_two_three_seven : (∑ i ∈ Finset.range 7, ((2 : ℕ) ^ 3) ^ i) = 299593 := by
  norm_num [Finset.sum_range_succ]

/-- Числовое ядро в действии (`r = 3`, `s = 5`): `5 · 2⁵ = 160 ≤ 2¹² = 2^(3·4)`. -/
theorem demo_numeric_three_five : 5 * 2 ^ 5 ≤ 2 ^ (3 * (5 - 1)) := by norm_num

/-- Числовое ядро в действии (`r = 2`, `s = 5`): `5 · 2⁵ ≤ 2⁸ = 2^(2·4)`. -/
theorem demo_numeric_two_five : 5 * 2 ^ 5 ≤ 2 ^ (2 * (5 - 1)) := by norm_num

/-- Почему исключение `(a, r, s) = (2, 2, 3)` (то есть `(a, n) = (2, 6)`)
неизбежно: числовое неравенство ломается (`24 > 16`). -/
theorem demo_exception_numeric : ¬ (3 * 2 ^ 3 ≤ 2 ^ (2 * (3 - 1))) := by norm_num

/-- Порядковый случай `e = r`: `ord_7(2) = 3` и `7 ∣ U(2,3,7)`, причём
`v_7(U) = 1 = v_7(s)`. -/
theorem demo_order_two_zmod_seven : orderOf (2 : ZMod 7) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- Порядковый случай `e = s`: `ord_31(2) = 5` и `31 ∣ U(2,3,5) = 4681`,
причём `v_31(U) = 1 = v_31(a⁵ − 1)` (тут `a⁵ − 1 = 31`). -/
theorem demo_order_two_zmod_thirtyone : orderOf (2 : ZMod 31) = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- LTE-связка в действии: `v_31(2⁵ − 1) = 1`. -/
theorem demo_v_thirtyone_pow_five :
    padicValNat 31 (2 ^ 5 - 1) = 1 := by
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  rw [show (2 : ℕ) ^ 5 - 1 = 31 by norm_num]
  exact padicValNat.self (by norm_num : 1 < 31)

/-- Мультипликативность в действии: `v_7(U(2,3,7)) = 1` (299593 = 7 · 42799,
причём `7² ∤ 299593`). -/
theorem demo_v_seven_U :
    padicValNat 7 (∑ i ∈ Finset.range 7, ((2 : ℕ) ^ 3) ^ i) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hsum : (∑ i ∈ Finset.range 7, ((2 : ℕ) ^ 3) ^ i) = 299593 :=
    demo_U_two_three_seven
  rw [hsum]
  have h1 : 7 ^ 1 ∣ (299593 : ℕ) := by norm_num
  have h2 : ¬ 7 ^ 2 ∣ (299593 : ℕ) := by norm_num
  have hne : (299593 : ℕ) ≠ 0 := by norm_num
  have h3 : 1 ≤ padicValNat 7 299593 := (padicValNat_dvd_iff_le hne).mp h1
  have h4 : ¬ 2 ≤ padicValNat 7 299593 := fun h => h2 ((padicValNat_dvd_iff_le hne).mpr h)
  omega

-- ---- Порядковые следствия и следствия главной теоремы ----

/-- Мост в действии: `ord_11(2) = 10` (свидетель (2, 10, 11)). -/
theorem orderOf_two_zmod_eleven : orderOf (2 : ZMod 11) = 10 :=
  orderOf_eq_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_ten_eleven

/-- `11 ≡ 1 [MOD 10]` — структура Зигмонди. -/
theorem modEq_eleven : 11 ≡ 1 [MOD 10] :=
  modEq_one_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_ten_eleven

/-- `¬ 11 ∣ 10`: примитивный простой делитель не делит `n`. -/
theorem not_dvd_eleven_ten : ¬ 11 ∣ 10 :=
  not_dvd_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_ten_eleven

/-- `Nat.Coprime 2 11`. -/
theorem coprime_two_eleven : Nat.Coprime 2 11 :=
  coprime_of_isPrimitivePrimeDivisor (by norm_num) (by norm_num) witness_two_ten_eleven

/-- Главная теорема в действии: `n = 6 = 2 · 3`, все `a ≥ 3`
(при `a = 2` это классическое исключение `(2, 6)`). -/
theorem bang_six (a : ℕ) (ha : 3 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 6 q := by
  have h := exists_primitivePrimeDivisor_mul (a := a) (p := 2) (q := 3) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨h1, -⟩; omega)
  simpa using h

/-- Главная теорема в действии: `n = 10 = 2 · 5`. -/
theorem bang_ten (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 10 q := by
  have h := exists_primitivePrimeDivisor_mul (a := a) (p := 2) (q := 5) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h2⟩; norm_num at h2)
  simpa using h

/-- Главная теорема в действии: `n = 14 = 2 · 7`. -/
theorem bang_fourteen (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 14 q := by
  have h := exists_primitivePrimeDivisor_mul (a := a) (p := 2) (q := 7) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h2⟩; norm_num at h2)
  simpa using h

/-- Главная теорема в действии: `n = 15 = 3 · 5`. -/
theorem bang_fifteen (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 15 q := by
  have h := exists_primitivePrimeDivisor_mul (a := a) (p := 3) (q := 5) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h2⟩; norm_num at h2)
  simpa using h

/-- Главная теорема в действии: `n = 21 = 3 · 7`. -/
theorem bang_twentyone (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 21 q := by
  have h := exists_primitivePrimeDivisor_mul (a := a) (p := 3) (q := 7) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h2⟩; norm_num at h2)
  simpa using h

/-- Главная теорема в действии: `n = 22 = 2 · 11`. -/
theorem bang_twentytwo (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 22 q := by
  have h := exists_primitivePrimeDivisor_mul (a := a) (p := 2) (q := 11) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h2⟩; norm_num at h2)
  simpa using h

/-- Главная теорема в действии: `n = 35 = 5 · 7`. -/
theorem bang_thirtyfive (a : ℕ) (ha : 2 ≤ a) : ∃ q, IsPrimitivePrimeDivisor a 35 q := by
  have h := exists_primitivePrimeDivisor_mul (a := a) (p := 5) (q := 7) ha
    (by norm_num) (by norm_num) (by norm_num) (by rintro ⟨-, h2⟩; norm_num at h2)
  simpa using h

-- ============================================================
-- §5. ЧЕСТНЫЙ СТАТУС (после компонента 4)
-- ============================================================

/-
Закрыто для b = 1 (BangStatement):
* n = 2 — обе стороны (пилот; исключение a + 1 = 2 ^ k);
* n = 3, n = 4 (пилот);
* n = 2 ^ k, k ≥ 2 (компонента 2);
* n = p — нечётное простое (компонента 2); n = p ^ k — все k ≥ 1 (компонента 3);
* n = p * q — различные простые p, q — ЭТОТ ФАЙЛ; исключение (a, n) = (2, 6);
  комбинированно (компоненты 2–4): все n с Ω(n) ≤ 2;
  новое семейство значений: 6 (a ≥ 3), 10, 14, 15, 21, 22, 26, 33, 34, 35, 38,
  39, 46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86, 87, 91, 93, 94, 95, …
  (квадратичные 4, 9, 25, 49, … уже закрыты компонентами 2–3).

Осталось (план ath/research/zsigmondy_pr_report.md, Ш1–Ш5):
* n = p^k * q (k ≥ 2) и n = p * q * r (три и более различных простых) —
  ядро (циклотомика / гомогенизация / показатели / сборка Биркгофа–Вандивера);
* новый инструмент этого файла (классификация e = ord_t(a) через деление
  r * s + LTE-оценки + числовое неравенство) напрямую обобщается на p^k * q:
  для U = ∑_{i<p} (a^(p^(k-1) q))^i все простые t ∣ U имеют e = p^k (или
  t = p, v = 1), откуда U ∣ p·q·(a^(p^k) − 1) и нужна оценка a^E ≥ p·q,
  E = p^(k-1)((p−1)q − p) — черновик Ш3b для следующей волны.
-/

end ZsigmondyBang4
