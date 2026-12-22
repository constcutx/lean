import Mathlib

/-!
# giri_freq.lean — GIRI-FREQ: частотные формулы Girstmair (arXiv:2606.04512)

Формализация структурной части статьи K. Girstmair, «Digit frequencies and class
numbers», arXiv:2606.04512v1 (§2–§3): определения и полностью доказуемые теоремы о
частотах цифр периода 1/p в базе b (случай полупериода ord_p(b) = (p−1)/2, когда
подгруппа ⟨b⟩ совпадает с множеством квадратичных вычетов Q mod p).

## Формулы статьи, формализованные здесь

* χ(r) = (r/p) — квадратичный характер (символ Лежандра), `GiriFreq.chi`;
* I_k = (kp/b, (k+1)p/b) — интервал k-й цифры; точка r ∈ I_k задаётся без делений:
  k·p < b·r < (k+1)·p (`GiriFreq.inI`);
* (3)  δ_{b,k} = |Q∩I_k| − |N∩I_k|                 — `delta`;
* (4)  n_{b,k} = ½(|ℤ∩I_k| + δ_{b,k})              — `ncount_formula` (в ℤ: 2n = z+δ);
* (5)  δ_{b,k} = γ_{b,k+1} − γ_{b,k}                — `delta_eq_gamma_diff`;
* (γ)  γ_{b,k} = Σ_{1≤r≤kp/b} χ(r)                  — `gamma`;
* (6)  γ_{b,k} = γ_{b/d,k/d}, d | (b,k)             — `gamma_dvd`, `gamma_dvd_gcd`;
* γ_{b,0} = 0, γ_{b,b} = 0                         — `gamma_zero`, `gamma_self`;
* Σ_{k<b} δ_{b,k} = 0                              — `sum_delta_zero`;
* симметрии отражения r ↦ p−r (Midу-структура; ср. [Gir25] Th1/Th2, [Gir26b] §4):
  - (p ≡ 3 mod 4)  δ_{b,b−1−k} = −δ_{b,k},  n_{b,b−1−k} = n_{b,k} − δ_{b,k};
  - (p ≡ 1 mod 4)  δ_{b,b−1−k} = δ_{b,k},   n_{b,b−1−k} = n_{b,k};
  - z_{b,b−1−k} = z_{b,k}, q_{b,b−1−k} = a_{b,k} при p ≡ 3 (mod 4).

## Что НЕ формализовано (осознанно)

Глубокие формулы §2–§3: (7) γ_{b,k} = −B_χ + (χ(b)/φ(b))Σ_{ψ∈X_b} ψ̄(−kp)B_{χψ},
её версии (8), (9) для чётных/нечётных ψ, приведение (10)
B_{χψ} = Π_{q|b}(1−χψ_f(q))B_{χψ_f} и классификация «class number case»
(Theorem 1 статьи) требуют теории характеров Дирихле mod b, обобщённых чисел
Бернулли B_{χψ} и входной теоремы [SUZ95, Eq. (6)] — отдельный, существенно
более тяжёлый слой. Здесь формализован структурный «скелет» δ/γ/n (и
определение B-стороны, `BchiSum` = p·B_χ), на который эти формулы опираются.
Численно (7)–(10) подтверждены в ath/research/girstmair_b24_check.md
(0 расхождений на 2715 простых p < 10⁵, b = 24).

Все утверждения проверены численно (python) на всех простых 5 ≤ p < 200,
2 ≤ b < 25, p ∤ b: формулы (4), (5), отражение и симметрии — 0 расхождений.
0 sorry/axiom/admit.
-/

noncomputable section

open scoped BigOperators

namespace GiriFreq

set_option linter.style.haveILetI false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ (§2 статьи)
-- ============================================================

/-- χ(r) = (r/p) — квадратичный характер (символ Лежандра), значения в ℤ. -/
def chi (p : ℕ) [Fact p.Prime] (r : ℕ) : ℤ := legendreSym p (r : ℤ)

/-- r — целая точка интервала I_k = (kp/b, (k+1)p/b); сравнения без делений. -/
abbrev inI (p b k r : ℕ) : Prop := k * p < b * r ∧ b * r < (k + 1) * p

/-- Целые точки I_k ∩ {1,...,p−1}. -/
def IC (p b k : ℕ) : Finset ℕ := (Finset.Icc 1 (p - 1)).filter (fun r => inI p b k r)

/-- z_k = |ℤ ∩ I_k| (число целых точек интервала). -/
def zcount (p b k : ℕ) : ℕ := (IC p b k).card

/-- q_k = |Q ∩ I_k| — квадратичные вычеты в I_k. -/
def qcount (p b k : ℕ) [Fact p.Prime] : ℕ := ((IC p b k).filter (fun r => chi p r = 1)).card

/-- a_k = |N ∩ I_k| — квадратичные невычеты в I_k. -/
def acount (p b k : ℕ) [Fact p.Prime] : ℕ := ((IC p b k).filter (fun r => chi p r = -1)).card

/-- n_{b,k} := q_k — частота цифры k (случай ⟨b⟩ = Q: ord_p(b) = (p−1)/2). -/
def ncount (p b k : ℕ) [Fact p.Prime] : ℕ := qcount p b k

/-- δ_{b,k} = |Q∩I_k| − |N∩I_k| — формула (3) статьи. -/
def delta (p b k : ℕ) [Fact p.Prime] : ℤ := (qcount p b k : ℤ) - (acount p b k : ℤ)

/-- γ_{b,k} = Σ_{1 ≤ r ≤ kp/b} χ(r) — формула (γ) статьи (§2). -/
def gamma (p b k : ℕ) [Fact p.Prime] : ℤ := ∑ r ∈ Finset.Icc 1 (k * p / b), chi p r

/-- p·B_χ = Σ_{1≤r≤p−1} r·χ(r) (SUZ: B_χ = (1/p)·Σ jχ(j)). -/
def BchiSum (p : ℕ) [Fact p.Prime] : ℤ := ∑ r ∈ Finset.Icc 1 (p - 1), chi p r * (r : ℤ)

/-- Распаковка IC: r ∈ I_k ∩ {1,...,p−1}. -/
lemma mem_IC_iff (p b k r : ℕ) :
    r ∈ IC p b k ↔ r ∈ Finset.Icc 1 (p - 1) ∧ inI p b k r := by
  unfold IC
  exact Finset.mem_filter

/-- Верхняя граница точки r ∈ IC: r ≤ p−1. -/
lemma IC_le (p b k r : ℕ) (hr : r ∈ IC p b k) : r ≤ p - 1 :=
  (Finset.mem_Icc.mp ((mem_IC_iff p b k r).mp hr).1).2

-- ============================================================
-- 2. ДИХОТОМИЯ χ = ±1 И РАЗБИЕНИЕ ФИЛЬТРОВ
-- ============================================================

/-- χ(r) = ±1 для 1 ≤ r < p (p простое). -/
lemma chi_dichotomy (p : ℕ) [Fact p.Prime] {r : ℕ} (h1 : 1 ≤ r) (h2 : r < p) :
    chi p r = 1 ∨ chi p r = -1 := by
  have hz : ((r : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]
    intro h
    have hd : p ∣ r := (CharP.cast_eq_zero_iff (ZMod p) p r).mp h
    have hle := Nat.le_of_dvd h1 hd
    omega
  exact legendreSym.eq_one_or_neg_one (p := p) hz

/-- Дихотомия на подмножестве {1,...,p−1}. -/
lemma chi_dichotomy_mem (p : ℕ) [Fact p.Prime] {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 (p - 1)) :
    ∀ r ∈ s, chi p r = 1 ∨ chi p r = -1 := by
  intro r hr
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hs hr)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact chi_dichotomy p h1 (by omega)

/-- Инъективность r ↦ (r : ZMod p) на {1,...,p−1}. -/
lemma natCast_inj_on_Icc (p : ℕ) [Fact p.Prime] {x y : ℕ}
    (hx : x ∈ Finset.Icc 1 (p - 1)) (hy : y ∈ Finset.Icc 1 (p - 1))
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  obtain ⟨_, hx2⟩ := Finset.mem_Icc.mp hx
  obtain ⟨_, hy2⟩ := Finset.mem_Icc.mp hy
  rcases le_total x y with hle | hle
  · have hcast : ((y - x : ℕ) : ZMod p) = 0 := by
      have h1 : (y : ZMod p) = (x : ZMod p) + ((y - x : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hle]
      have h2 : (x : ZMod p) + ((y - x : ℕ) : ZMod p) = (x : ZMod p) + 0 := by
        rw [← h1, h, add_zero]
      exact add_left_cancel h2
    have hd : p ∣ y - x := (CharP.cast_eq_zero_iff (ZMod p) p (y - x)).mp hcast
    have hlt : y - x < p := by omega
    have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  · have hcast : ((x - y : ℕ) : ZMod p) = 0 := by
      have h1 : (x : ZMod p) = (y : ZMod p) + ((x - y : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hle]
      have h2 : (y : ZMod p) + ((x - y : ℕ) : ZMod p) = (y : ZMod p) + 0 := by
        rw [← h1, h, add_zero]
      exact add_left_cancel h2
    have hd : p ∣ x - y := (CharP.cast_eq_zero_iff (ZMod p) p (x - y)).mp hcast
    have hlt : x - y < p := by omega
    have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega

/-- |s| = |{χ=1}| + |{χ=−1}|, если χ = ±1 на s. -/
lemma card_split_filter (p : ℕ) [Fact p.Prime] {s : Finset ℕ}
    (hs : ∀ r ∈ s, chi p r = 1 ∨ chi p r = -1) :
    s.card = (s.filter (fun r => chi p r = 1)).card
      + (s.filter (fun r => chi p r = -1)).card := by
  have hunion : s.filter (fun r => chi p r = 1) ∪ s.filter (fun r => chi p r = -1) = s := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      rcases hs r hr with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
  have hdisj : Disjoint (s.filter (fun r => chi p r = 1))
      (s.filter (fun r => chi p r = -1)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    rw [h1] at h2
    norm_num at h2
  calc s.card
      = (s.filter (fun r => chi p r = 1) ∪ s.filter (fun r => chi p r = -1)).card :=
        congrArg Finset.card hunion.symm
    _ = (s.filter (fun r => chi p r = 1)).card
        + (s.filter (fun r => chi p r = -1)).card := Finset.card_union_of_disjoint hdisj

/-- Σ_{r∈s} χ(r) = |{χ=1}| − |{χ=−1}|, если χ = ±1 на s. -/
lemma sum_chi_partition (p : ℕ) [Fact p.Prime] {s : Finset ℕ}
    (hs : ∀ r ∈ s, chi p r = 1 ∨ chi p r = -1) :
    ∑ r ∈ s, chi p r
      = ((s.filter (fun r => chi p r = 1)).card : ℤ)
        - ((s.filter (fun r => chi p r = -1)).card : ℤ) := by
  have hcongr : ∀ r ∈ s, chi p r
      = (if chi p r = 1 then (1 : ℤ) else 0)
        + (if chi p r = -1 then (-1 : ℤ) else 0) := by
    intro r hr
    rcases hs r hr with h | h <;> simp [h]
  have h1 : (∑ r ∈ s, (if chi p r = 1 then (1 : ℤ) else 0))
      = ((s.filter (fun r => chi p r = 1)).card : ℤ) := by
    rw [← Finset.sum_filter (s := s) (p := fun r => chi p r = 1) (f := fun _ => (1 : ℤ))]
    simp
  have h2 : (∑ r ∈ s, (if chi p r = -1 then (-1 : ℤ) else 0))
      = -((s.filter (fun r => chi p r = -1)).card : ℤ) := by
    rw [← Finset.sum_filter (s := s) (p := fun r => chi p r = -1) (f := fun _ => (-1 : ℤ))]
    simp
  calc ∑ r ∈ s, chi p r
      = ∑ r ∈ s, ((if chi p r = 1 then (1 : ℤ) else 0)
          + (if chi p r = -1 then (-1 : ℤ) else 0)) := Finset.sum_congr rfl hcongr
    _ = (∑ r ∈ s, (if chi p r = 1 then (1 : ℤ) else 0))
        + (∑ r ∈ s, (if chi p r = -1 then (-1 : ℤ) else 0)) := Finset.sum_add_distrib
    _ = ((s.filter (fun r => chi p r = 1)).card : ℤ)
        - ((s.filter (fun r => chi p r = -1)).card : ℤ) := by
        rw [h1, h2]
        ring

-- ============================================================
-- 3. ФОРМУЛА (4): n = ½(z + δ) В ЦЕЛЫХ ЧИСЛАХ
-- ============================================================

/-- z_k = q_k + a_k: Q и N разбивают все целые точки. -/
lemma card_IC_split (p b k : ℕ) [Fact p.Prime] :
    zcount p b k = qcount p b k + acount p b k :=
  card_split_filter p (chi_dichotomy_mem p (fun r hr => (mem_IC_iff p b k r).mp hr |>.1))

/-- **(4)**: 2·n_{b,k} = z_k + δ_{b,k} (в ℤ; т.е. n_{b,k} = ½(z+δ)). -/
theorem ncount_formula (p b k : ℕ) [Fact p.Prime] :
    2 * (ncount p b k : ℤ) = (zcount p b k : ℤ) + delta p b k := by
  have h := card_IC_split p b k
  have hz : (zcount p b k : ℤ) = (qcount p b k : ℤ) + (acount p b k : ℤ) := by
    exact_mod_cast h
  show 2 * (qcount p b k : ℤ)
      = (zcount p b k : ℤ) + ((qcount p b k : ℤ) - (acount p b k : ℤ))
  rw [hz]
  ring

-- ============================================================
-- 4. ФОРМУЛА (5): δ = γ_{k+1} − γ_k
-- ============================================================

/-- Σ_{IC} χ(r) = δ_{b,k}. -/
lemma sum_chi_IC (p b k : ℕ) [Fact p.Prime] :
    ∑ r ∈ IC p b k, chi p r = delta p b k :=
  sum_chi_partition p (chi_dichotomy_mem p (fun r hr => (mem_IC_iff p b k r).mp hr |>.1))

/-- Телескоп: Σ_{r∈Icc (n1+1) n2} f = Σ_{r∈Icc 1 n2} f − Σ_{r∈Icc 1 n1} f (n1 ≤ n2). -/
lemma sum_Icc_sub (f : ℕ → ℤ) {n1 n2 : ℕ} (h : n1 ≤ n2) :
    ∑ r ∈ Finset.Icc (n1 + 1) n2, f r
      = (∑ r ∈ Finset.Icc 1 n2, f r) - (∑ r ∈ Finset.Icc 1 n1, f r) := by
  induction n2, h using Nat.le_induction with
  | base => simp
  | succ n _hn ih =>
      rw [Finset.sum_Icc_succ_top (show n1 + 1 ≤ n + 1 by omega)]
      rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
      rw [ih]
      ring

/-- χ(p) = 0. -/
lemma chi_self (p : ℕ) [Fact p.Prime] : chi p p = 0 := by
  unfold chi
  rw [legendreSym.mod p (p : ℤ), Int.emod_self, legendreSym.at_zero]

/-- Случай k+1 < b: IC_{b,k} = Icc (kp/b + 1) ((k+1)p/b) (правая граница не целая). -/
lemma IC_eq_Icc_of_lt (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (hkb : k + 1 < b) :
    IC p b k = Finset.Icc (k * p / b + 1) ((k + 1) * p / b) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 0 < p := by omega
  have hcop : b.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpb).symm
  have hnd : ¬ b ∣ (k + 1) * p := by
    intro hd
    have hdk : b ∣ k + 1 := hcop.dvd_of_dvd_mul_right hd
    have hpos : 0 < k + 1 := by omega
    have hle := Nat.le_of_dvd hpos hdk
    omega
  ext r
  simp only [IC, inI, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, hin1, hin2⟩
    refine ⟨?_, ?_⟩
    · have h1' : k * p < r * b := by
        have := hin1
        rwa [mul_comm b r] at this
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hb).mpr h1')
    · apply (Nat.le_div_iff_mul_le hb).mpr
      have h2' : r * b ≤ (k + 1) * p := by
        have := hin2
        rw [mul_comm b r] at this
        exact le_of_lt this
      exact h2'
  · rintro ⟨hrlo, hrhi⟩
    have hrlo' : k * p / b < r := Nat.lt_of_succ_le hrlo
    have h1 : k * p < b * r := by
      have := (Nat.div_lt_iff_lt_mul hb).mp hrlo'
      rwa [mul_comm r b] at this
    have hle : r * b ≤ (k + 1) * p := (Nat.le_div_iff_mul_le hb).mp hrhi
    have hle' : b * r ≤ (k + 1) * p := by
      rwa [mul_comm r b] at hle
    have hne : b * r ≠ (k + 1) * p := by
      intro heq
      exact hnd ⟨r, heq.symm⟩
    have h2 : b * r < (k + 1) * p := lt_of_le_of_ne hle' hne
    have hdiv_lt : (k + 1) * p / b < p := by
      rw [Nat.div_lt_iff_lt_mul hb]
      calc (k + 1) * p < b * p := Nat.mul_lt_mul_of_pos_right hkb hp1
        _ = p * b := by ring
    have hrlt : r < p := lt_of_le_of_lt hrhi hdiv_lt
    have hr1 : 1 ≤ r := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hrlo
    have hrp : r ≤ p - 1 := by omega
    exact ⟨⟨hr1, hrp⟩, h1, h2⟩

/-- Случай k+1 = b: IC_{b,k} = Icc (kp/b + 1) (p−1) (правый конец p исключён). -/
lemma IC_eq_Icc_of_eq (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) (hk : k + 1 = b) :
    IC p b k = Finset.Icc (k * p / b + 1) (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  ext r
  simp only [IC, inI, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, hin1, _hin2⟩
    refine ⟨?_, hr2⟩
    have h1' : k * p < r * b := by
      have := hin1
      rwa [mul_comm b r] at this
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hb).mpr h1')
  · rintro ⟨hrlo, hrhi⟩
    have hr1 : 1 ≤ r := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hrlo
    have hrp : r < p := by omega
    have hrlo' : k * p / b < r := Nat.lt_of_succ_le hrlo
    have h1 : k * p < b * r := by
      have := (Nat.div_lt_iff_lt_mul hb).mp hrlo'
      rwa [mul_comm r b] at this
    have h2 : b * r < (k + 1) * p := by
      rw [hk]
      nlinarith [hrp, hb]
    exact ⟨⟨hr1, hrhi⟩, h1, h2⟩

/-- **(5)**: δ_{b,k} = γ_{b,k+1} − γ_{b,k} (для k+1 ≤ b). -/
theorem delta_eq_gamma_diff (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (hk : k + 1 ≤ b) :
    delta p b k = gamma p b (k + 1) - gamma p b k := by
  have hp1 : 0 < p := (Fact.out : p.Prime).pos
  have hle : k * p / b ≤ (k + 1) * p / b :=
    Nat.div_le_div_right (Nat.mul_le_mul_right p (by omega : k ≤ k + 1))
  have hsum := sum_Icc_sub (chi p) hle
  rw [← sum_chi_IC p b k]
  rcases lt_or_eq_of_le hk with hlt | heq
  · rw [IC_eq_Icc_of_lt p b k hb hpb hlt]
    exact hsum
  · rw [IC_eq_Icc_of_eq p b k hb heq]
    have htop : (k + 1) * p / b = p := by
      rw [heq]
      exact Nat.mul_div_cancel_left p hb
    have hidx : Finset.Icc (k * p / b + 1) ((k + 1) * p / b)
        = Finset.Icc (k * p / b + 1) p := by
      rw [htop]
    rw [hidx] at hsum
    have hsum' : ∑ r ∈ Finset.Icc (k * p / b + 1) p, chi p r
        = gamma p b (k + 1) - gamma p b k := hsum
    rw [← hsum']
    have hkp : k * p / b < p := by
      rw [Nat.div_lt_iff_lt_mul hb]
      calc k * p < b * p := Nat.mul_lt_mul_of_pos_right (by omega : k < b) hp1
        _ = p * b := by ring
    have hsplit : ∑ r ∈ Finset.Icc (k * p / b + 1) p, chi p r
        = (∑ r ∈ Finset.Icc (k * p / b + 1) (p - 1), chi p r) + chi p p := by
      have hle1 : k * p / b + 1 ≤ (p - 1) + 1 := by
        rw [show p - 1 + 1 = p by omega]
        exact Nat.succ_le_of_lt hkp
      have h := Finset.sum_Icc_succ_top (a := k * p / b + 1) (b := p - 1) hle1 (chi p)
      rwa [show p - 1 + 1 = p by omega] at h
    rw [hsplit, chi_self p, add_zero]

-- ============================================================
-- 5. НУЛИ γ: γ_{b,0} = 0, γ_{b,b} = 0
-- ============================================================

/-- γ_{b,0} = 0. -/
lemma gamma_zero (p b : ℕ) [Fact p.Prime] : gamma p b 0 = 0 := by
  unfold gamma
  simp

/-- Мост: Σ_{r∈Icc 1 (p−1)} χ(r) = Σ_{a : ZMod p} quadraticChar a. -/
lemma sum_Icc_chi_eq_zmod (p : ℕ) [Fact p.Prime] :
    ∑ r ∈ Finset.Icc 1 (p - 1), chi p r
      = ∑ a : ZMod p, quadraticChar (ZMod p) a := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have himg : (Finset.Icc 1 (p - 1)).image (fun r : ℕ => (r : ZMod p))
      = Finset.univ.filter (fun a : ZMod p => a ≠ 0) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      intro hzero
      have hd : p ∣ r := (CharP.cast_eq_zero_iff (ZMod p) p r).mp hzero
      have hle := Nat.le_of_dvd h1 hd
      omega
    · intro ha
      refine ⟨a.val, ⟨?_, ?_⟩, ?_⟩
      · exact Nat.pos_of_ne_zero (fun hv => ha ((ZMod.val_eq_zero a).mp hv))
      · have hlt := ZMod.val_lt a
        omega
      · exact ZMod.natCast_zmod_val a
  calc ∑ r ∈ Finset.Icc 1 (p - 1), chi p r
      = ∑ r ∈ Finset.Icc 1 (p - 1), quadraticChar (ZMod p) ((r : ℕ) : ZMod p) := by
        apply Finset.sum_congr rfl
        intro r _
        show quadraticChar (ZMod p) (((r : ℤ)) : ZMod p)
            = quadraticChar (ZMod p) ((r : ℕ) : ZMod p)
        norm_cast
    _ = ∑ a ∈ (Finset.Icc 1 (p - 1)).image (fun r : ℕ => (r : ZMod p)),
            quadraticChar (ZMod p) a := by
        rw [← Finset.sum_image]
        intro x hx y hy hxy
        exact natCast_inj_on_Icc p hx hy hxy
    _ = ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
            quadraticChar (ZMod p) a := by
        rw [himg]
    _ = ∑ a : ZMod p, quadraticChar (ZMod p) a := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = 0
        · rw [ha, if_neg (by simp : ¬ (0 : ZMod p) ≠ 0)]
          exact (MulChar.map_nonunit (quadraticChar (ZMod p))
            (by simp : ¬ IsUnit (0 : ZMod p))).symm
        · simp [ha]

/-- Σ_{1≤r≤p−1} χ(r) = 0 (сумма квадратичного характера по полному периоду). -/
theorem chi_sum_Icc_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ r ∈ Finset.Icc 1 (p - 1), chi p r = 0 := by
  rw [sum_Icc_chi_eq_zmod p]
  exact quadraticChar_sum_zero (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)

/-- γ_{b,b} = 0. -/
theorem gamma_self (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b) :
    gamma p b b = 0 := by
  have hp1 : 0 < p := (Fact.out : p.Prime).pos
  unfold gamma
  rw [Nat.mul_div_cancel_left p hb]
  have hstep : ∑ r ∈ Finset.Icc 1 p, chi p r
      = (∑ r ∈ Finset.Icc 1 (p - 1), chi p r) + chi p p := by
    have h := Finset.sum_Icc_succ_top (a := 1) (b := p - 1) (by omega) (chi p)
    rwa [show p - 1 + 1 = p by omega] at h
  rw [hstep, chi_sum_Icc_zero p hp2, chi_self p, zero_add]

-- ============================================================
-- 6. СУММА δ: Σ_{k<b} δ_{b,k} = 0
-- ============================================================

/-- **(г)**: Σ_{k=0}^{b−1} δ_{b,k} = 0. -/
theorem sum_delta_zero (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hpb : ¬ p ∣ b) :
    ∑ k ∈ Finset.range b, delta p b k = 0 := by
  have hstep : ∀ k ∈ Finset.range b, delta p b k = gamma p b (k + 1) - gamma p b k := by
    intro k hk
    exact delta_eq_gamma_diff p b k hb hpb (by have := Finset.mem_range.mp hk; omega)
  calc ∑ k ∈ Finset.range b, delta p b k
      = ∑ k ∈ Finset.range b, (gamma p b (k + 1) - gamma p b k) :=
        Finset.sum_congr rfl hstep
    _ = gamma p b b - gamma p b 0 := Finset.sum_range_sub (fun k => gamma p b k) b
    _ = 0 := by rw [gamma_self p b hp2 hb, gamma_zero p b]; ring

-- ============================================================
-- 7. ФОРМУЛА (6): γ_{b,k} = γ_{b/d,k/d}
-- ============================================================

/-- **(6)**: d | b, d | k ⟹ γ_{b,k} = γ_{b/d,k/d}. -/
theorem gamma_dvd (p b k d : ℕ) [Fact p.Prime] (hb : 0 < b) (hd0 : 0 < d)
    (hdb : d ∣ b) (hdk : d ∣ k) :
    gamma p b k = gamma p (b / d) (k / d) := by
  obtain ⟨b', rfl⟩ := hdb
  obtain ⟨k', rfl⟩ := hdk
  have h1 : (d * b') / d = b' := Nat.mul_div_cancel_left b' hd0
  have h2 : (d * k') / d = k' := Nat.mul_div_cancel_left k' hd0
  rw [h1, h2]
  unfold gamma
  rw [show (d * k') * p / (d * b') = k' * p / b' by
    rw [show (d * k') * p = d * (k' * p) by ring]
    exact Nat.mul_div_mul_left (k' * p) b' hd0]

/-- (6) при d = НОД(b,k). -/
theorem gamma_dvd_gcd (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) :
    gamma p b k = gamma p (b / b.gcd k) (k / b.gcd k) := by
  have hg0 : 0 < b.gcd k := Nat.pos_of_ne_zero (fun h => by
    have hd := Nat.gcd_dvd_left b k
    rw [h] at hd
    exact absurd (Nat.eq_zero_of_zero_dvd hd) (Nat.pos_iff_ne_zero.mp hb))
  exact gamma_dvd p b k (b.gcd k) hb hg0 (Nat.gcd_dvd_left b k) (Nat.gcd_dvd_right b k)

-- ============================================================
-- 8. ОТРАЖЕНИЕ r ↦ p − r: χ(p−r) = χ₄(p)·χ(r)
-- ============================================================

/-- χ(p−r) = χ₄(p)·χ(r) при r ≤ p. -/
lemma chi_compl (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {r : ℕ} (hr : r ≤ p) :
    chi p (p - r) = ZMod.χ₄ p * chi p r := by
  have hZ : (((p - r : ℕ) : ℤ) : ZMod p) = Int.cast (-(r : ℤ)) := by
    rw [Int.cast_natCast, Nat.cast_sub hr]
    rw [show Int.cast (-(r : ℤ)) = -(((r : ℤ)) : ZMod p) by exact Int.cast_neg (r : ℤ)]
    rw [Int.cast_natCast, ZMod.natCast_self p]
    simp
  have h1 : legendreSym p ((p - r : ℕ) : ℤ) = legendreSym p (-(r : ℤ)) :=
    congrArg (quadraticChar (ZMod p)) hZ
  unfold chi
  rw [h1, legendreSym.at_neg hp2 (r : ℤ)]

/-- Отражение интервалов: r ∈ I_k ⟺ p−r ∈ I_{b−1−k}. -/
lemma inI_compl (p b k r : ℕ) (hb : 0 < b) (hk : k ≤ b - 1) (hr : r ≤ p) :
    inI p b (b - 1 - k) (p - r) ↔ inI p b k r := by
  have hsum1 : (b - 1 - k) * p + (k + 1) * p = b * p := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hsum3 : (b - 1 - k + 1) * p + k * p = b * p := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hsum2 : b * (p - r) + b * r = b * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  unfold inI
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have hkey : (b - 1 - k + 1) * p + k * p
          < (b - 1 - k + 1) * p + b * r := by
        rw [hsum3]
        have hh := Nat.add_lt_add_right h2 (b * r)
        rwa [hsum2] at hh
      exact (Nat.add_lt_add_iff_left).mp hkey
    · have hkey : (b - 1 - k) * p + b * r < (b - 1 - k) * p + (k + 1) * p := by
        rw [hsum1]
        have hh := Nat.add_lt_add_right h1 (b * r)
        rwa [hsum2] at hh
      exact (Nat.add_lt_add_iff_left).mp hkey
  · rintro ⟨h1, h2⟩
    constructor
    · have hkey : (b - 1 - k) * p + b * r < b * (p - r) + b * r := by
        rw [hsum2, ← hsum1]
        exact Nat.add_lt_add_left h2 _
      exact (Nat.add_lt_add_iff_right).mp hkey
    · have hkey : b * (p - r) + b * r < (b - 1 - k + 1) * p + b * r := by
        rw [hsum2, ← hsum3]
        exact Nat.add_lt_add_left h1 _
      exact (Nat.add_lt_add_iff_right).mp hkey

/-- Отражение множеств точек: (IC k).image (p−·) = IC (b−1−k). -/
lemma IC_compl (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) (hk : k ≤ b - 1) :
    (IC p b k).image (fun r => p - r) = IC p b (b - 1 - k) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  ext r'
  simp only [IC, inI, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨r, ⟨⟨hr1, hr2⟩, hin1, hin2⟩, hval⟩
    rw [← hval]
    exact ⟨⟨by omega, by omega⟩,
      (inI_compl p b k r hb hk (by omega)).mpr ⟨hin1, hin2⟩⟩
  · rintro ⟨⟨hr1, hr2⟩, hin1, hin2⟩
    refine ⟨p - r', ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have hsub := inI_compl p b k (p - r') hb hk (by omega)
    rw [show p - (p - r') = r' by omega] at hsub
    exact hsub.mp ⟨hin1, hin2⟩

/-- z_{b,b−1−k} = z_{b,k}: отражение сохраняет число целых точек. -/
lemma zcount_compl (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) (hk : k ≤ b - 1) :
    zcount p b (b - 1 - k) = zcount p b k := by
  have hIC := IC_compl p b k hb hk
  have hcard : ((IC p b k).image (fun r => p - r)).card = (IC p b k).card := by
    apply Finset.card_image_of_injOn
    intro r1 hr1 r2 hr2 heq
    have h1 : r1 ≤ p - 1 := IC_le p b k r1 (SetLike.mem_coe.mp hr1)
    have h2 : r2 ≤ p - 1 := IC_le p b k r2 (SetLike.mem_coe.mp hr2)
    have hle1 : r1 ≤ p := by omega
    have hle2 : r2 ≤ p := by omega
    calc r1 = p - (p - r1) := (Nat.sub_sub_self hle1).symm
      _ = p - (p - r2) := by rw [show p - r1 = p - r2 from heq]
      _ = r2 := Nat.sub_sub_self hle2
  show (IC p b (b - 1 - k)).card = (IC p b k).card
  rw [← hIC, hcard]

-- ============================================================
-- 9. СИММЕТРИИ ФИЛЬТРОВ ПО ЗНАЧЕНИЮ χ
-- ============================================================

/-- (p ≡ 3 mod 4) отражение меняет знак χ: |{χ=c}| в IC(b−1−k) = |{χ=−c}| в IC(k). -/
lemma count_filter_compl_three (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hk : k ≤ b - 1) (hp4 : p % 4 = 3) (c : ℤ) :
    ((IC p b (b - 1 - k)).filter (fun r => chi p r = c)).card
      = ((IC p b k).filter (fun r => chi p r = -c)).card := by
  have hIC := IC_compl p b k hb hk
  have hchi : ∀ r ∈ IC p b k, chi p (p - r) = -chi p r := by
    intro r hr
    have hrle : r ≤ p := by
      have := IC_le p b k r hr
      omega
    rw [chi_compl p hp2 hrle, ZMod.χ₄_nat_three_mod_four hp4]
    ring
  calc ((IC p b (b - 1 - k)).filter (fun r => chi p r = c)).card
      = (((IC p b k).image (fun r => p - r)).filter (fun r => chi p r = c)).card := by
        rw [hIC]
    _ = (((IC p b k).filter (fun r => chi p (p - r) = c)).image
            (fun r => p - r)).card := by
        rw [Finset.filter_image]
    _ = ((IC p b k).filter (fun r => chi p (p - r) = c)).card := by
        apply Finset.card_image_of_injOn
        intro r1 hr1 r2 hr2 heq
        have h1 : r1 ≤ p - 1 := IC_le p b k r1 (Finset.mem_filter.mp hr1).1
        have h2 : r2 ≤ p - 1 := IC_le p b k r2 (Finset.mem_filter.mp hr2).1
        have hle1 : r1 ≤ p := by omega
        have hle2 : r2 ≤ p := by omega
        calc r1 = p - (p - r1) := (Nat.sub_sub_self hle1).symm
          _ = p - (p - r2) := by rw [show p - r1 = p - r2 from heq]
          _ = r2 := Nat.sub_sub_self hle2
    _ = ((IC p b k).filter (fun r => chi p r = -c)).card := by
        congr 1
        apply Finset.filter_congr
        intro r hr
        rw [hchi r hr]
        exact neg_eq_iff_eq_neg

/-- (p ≡ 1 mod 4) отражение сохраняет χ: |{χ=c}| не меняется. -/
lemma count_filter_compl_one (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hk : k ≤ b - 1) (hp4 : p % 4 = 1) (c : ℤ) :
    ((IC p b (b - 1 - k)).filter (fun r => chi p r = c)).card
      = ((IC p b k).filter (fun r => chi p r = c)).card := by
  have hIC := IC_compl p b k hb hk
  have hchi : ∀ r ∈ IC p b k, chi p (p - r) = chi p r := by
    intro r hr
    have hrle : r ≤ p := by
      have := IC_le p b k r hr
      omega
    rw [chi_compl p hp2 hrle, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
  calc ((IC p b (b - 1 - k)).filter (fun r => chi p r = c)).card
      = (((IC p b k).image (fun r => p - r)).filter (fun r => chi p r = c)).card := by
        rw [hIC]
    _ = (((IC p b k).filter (fun r => chi p (p - r) = c)).image
            (fun r => p - r)).card := by
        rw [Finset.filter_image]
    _ = ((IC p b k).filter (fun r => chi p (p - r) = c)).card := by
        apply Finset.card_image_of_injOn
        intro r1 hr1 r2 hr2 heq
        have h1 : r1 ≤ p - 1 := IC_le p b k r1 (Finset.mem_filter.mp hr1).1
        have h2 : r2 ≤ p - 1 := IC_le p b k r2 (Finset.mem_filter.mp hr2).1
        have hle1 : r1 ≤ p := by omega
        have hle2 : r2 ≤ p := by omega
        calc r1 = p - (p - r1) := (Nat.sub_sub_self hle1).symm
          _ = p - (p - r2) := by rw [show p - r1 = p - r2 from heq]
          _ = r2 := Nat.sub_sub_self hle2
    _ = ((IC p b k).filter (fun r => chi p r = c)).card := by
        congr 1
        apply Finset.filter_congr
        intro r hr
        rw [hchi r hr]

-- ============================================================
-- 10. ГЛАВНЫЕ СИММЕТРИИ δ И n (§4 статьи; данные b=5, b=24)
-- ============================================================

/-- (p ≡ 3 mod 4) АНТИСИММЕТРИЯ δ: δ_{b,b−1−k} = −δ_{b,k}. -/
theorem delta_compl_three (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hk : k ≤ b - 1) (hp4 : p % 4 = 3) :
    delta p b (b - 1 - k) = -delta p b k := by
  have h1 : qcount p b (b - 1 - k) = acount p b k :=
    count_filter_compl_three p b k hp2 hb hk hp4 1
  have h2 : acount p b (b - 1 - k) = qcount p b k :=
    count_filter_compl_three p b k hp2 hb hk hp4 (-1)
  unfold delta
  rw [h1, h2]
  ring

/-- (p ≡ 1 mod 4) СИММЕТРИЯ δ: δ_{b,b−1−k} = δ_{b,k}. -/
theorem delta_compl_one (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hk : k ≤ b - 1) (hp4 : p % 4 = 1) :
    delta p b (b - 1 - k) = delta p b k := by
  have h1 : qcount p b (b - 1 - k) = qcount p b k :=
    count_filter_compl_one p b k hp2 hb hk hp4 1
  have h2 : acount p b (b - 1 - k) = acount p b k :=
    count_filter_compl_one p b k hp2 hb hk hp4 (-1)
  unfold delta
  rw [h1, h2]

/-- (p ≡ 3 mod 4) n_{b,b−1−k} = n_{b,k} − δ_{b,k} (ср. [Gir25, Th1]: n_{9−k} = n_k − δ_k). -/
theorem ncount_compl_three (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hk : k ≤ b - 1) (hp4 : p % 4 = 3) :
    (ncount p b (b - 1 - k) : ℤ) = (ncount p b k : ℤ) - delta p b k := by
  have h1 : (ncount p b (b - 1 - k) : ℤ)
      = (zcount p b k : ℤ) - (ncount p b k : ℤ) := by
    have ha : ncount p b (b - 1 - k) = acount p b k :=
      count_filter_compl_three p b k hp2 hb hk hp4 1
    have hsplit : zcount p b k = qcount p b k + acount p b k := card_IC_split p b k
    rw [ha]
    have hcast : (acount p b k : ℤ) = (zcount p b k : ℤ) - (qcount p b k : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hsplit
      push_cast at this
      linarith
    exact hcast
  have h2 := ncount_formula p b k
  linarith

/-- (p ≡ 1 mod 4) n_{b,b−1−k} = n_{b,k} — симметрия частот (§4 статьи). -/
theorem ncount_compl_one (p b k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hk : k ≤ b - 1) (hp4 : p % 4 = 1) :
    ncount p b (b - 1 - k) = ncount p b k := by
  show qcount p b (b - 1 - k) = qcount p b k
  exact count_filter_compl_one p b k hp2 hb hk hp4 1

end GiriFreq
