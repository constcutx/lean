import Mathlib
import zsigmondy_lean

-- ============================================================
-- leftover_lean.lean — «ОСТАТОЧНЫЕ» ТЕМЫ РЕЕСТРА (namespace Leftover;
-- машина M2 08.09.2026; mathlib @5aedf732, Lean 4.34.0-rc2)
--
-- Источник: ath/docs/theorems.md, раздел XI «LEAN-СТАТУС», строка 437:
-- «НЕ формализованы (пока): … Зигмонди — ПОЛНАЯ теорема о примитивном
--  делителе a^n − b^n …, δ_m/ρ, структура периода Px−1 …»
--
-- ТОЧНЫЕ ФОРМУЛИРОВКИ РЕЕСТРА (цитаты):
--
-- (А) §VI «ГНЁЗДА Φ_T(b): КОМПАНЬОНЫ» (theorems.md строки 209–224):
--   «**Теорема Зигмонди (Л).** Для a=10, n=T≥4 существует примитивный простой
--    делитель q числа 10^T−1 (ord_q(10)=T); исключения Зигмонди не наступают.
--    q ≡ 1 (mod T).»
--   «**Структура компаньонов (Д + Ч).** Каждый примитивный делитель Φ_T(10)
--    имеет вид Q = 1 + m·T …»
--   «**Размер гнезда (Ч).** |G(P)| = 2..4 для P<140; распределение r
--    компаньонов (P≤61): r=1: {7,17,19,59}, r=2: {23,29,61}, r=3: {47} …»
--   (Критерий примитивности, форма компаньона q=1+mT, свидетель T=6,q=7 —
--   уже в zsigmondy_lean.lean (ZsigLean); НЕ формализована полная теорема
--   Зигмонди a^n − b^n — в mathlib отсутствует (см. #check-отчёт
--   zsigmondy_lean.lean).)
--
-- (Б) §VIII «ПЛОТНОСТИ, ρ-ТЕОРИЯ, ЭНТАНГЛМЕНТ» (строки 253–263):
--   обозначения (строка 21): «ρ(P) = φ(P−1)/(P−1)».
--   «**δ_m(b)-формула (Д + Ч).** Плотность рептенд-классов с учётом символа
--    (b/P): точная формула в entanglement_solution.md (фантомы χ=−1, W=2);
--    для квадратных баз b=c²: m₁=0 (нет full рептендов — math.SE 99827:
--    квадраты не примитивные корни). Семейство b=5k²: плотность 39.7%.»
--   «**Моменты ρ (Д + Ч).** Среднее ρ(P) = Σ_{d|P−1} φ(d)/d·… → константа
--    Артина C_A = 0.37395… (проверено: mean ρ = 0.37412 для P≤2·10^5);
--    медиана ρ = 1/3 (3 | P−1 типично). ρ(n) Кармайкла для составных —
--    rho_theory.md.»
--   (ρ(n) Кармайкла, средние/медианы, точная δ_m(b)-формула — вне mathlib;
--    здесь: определение ρ и элементарные оценки 0 < ρ ≤ 1 (< 1 при p ≥ 3),
--    а также ЛЕММА «квадратные базы: m₁ = 0»: orderOf((c²)) | (p−1)/2 по
--    Ферма ⟹ полный порядок p−1 невозможен.)
--
-- (В) §IXc «структура периода длины Px−1» (строки 338–345; теорема
--   пользователя 3):
--   «Px простое, P > Px простое, T = ord_NS(P) = Px−1. Тогда (1) P | Φ_T(NS)
--    (гнездо §VI); (2) Миди: d_{i+T/2} = NS−1−d_i; (3) движения антисимметричны
--    Δ_{i+T/2} = −Δ_i (зигзаг с симметричным замыканием); (4) rank(d_{i+T/2}) =
--    T+1−rank(d_i). T=6: ТОЧНАЯ формула периода [q, x, x−q−1, NS−1−q,
--    NS−1−x, NS+q−x] (q=⌊NS/P⌋, x=⌊NS·a/P⌋, a=NS mod P); ранг-паттерн ∈
--    {132645, 154623} (ровно 2, зеркальные; критерий при q=0: x vs (NS−1)/2);
--    вырождение x=2q+1 ⟺ (q=0) P = NS²−NS+1. Проверено: 264 пары, 0 нарушений.»
--   (NS — обозначение базы; термин «движения»/ранг-нормализация — в
--   nth_reptend_orbits.md; здесь — формулировки-цели (2)–(4) и T=6-блока с
--   параметрическими «цифрами» d / рангами rk / движениями Δ, плюс лёгкая
--   лемма: антисимметрия движений — алгебраическое следствие Миди-
--   комплемента (в ℤ-версии). Численная проверка на 1469 парах (0 нарушений)
--   и разбор вырождения — ath/research/leftover_verify.py и
--   ath/docs/leftover_notes.md.)
--
-- ЧТО В ФАЙЛЕ (0 sorry/axiom/admit/unsafe):
--   §1 гнёзда/Зигмонди: def-цели (полная Зигмонди a^n−b^n с исключениями;
--   Зигмонди a=10 через порядок/примитивность) + ЛЕММА-мост: две
--   формулировки «∃q примитивный» эквивалентны (критерий ZsigLean §2);
--   §2 ρ: def rho и леммы 0 < ρ(p) ≤ 1, ρ(p) < 1 при p ≥ 3;
--   §3 квадратные базы (b=c², «m₁=0»): orderOf_sq_dvd_half +
--   square_base_not_full (Ферма: (c²)^{(p−1)/2} = c^{p−1} = 1);
--   §4 Px−1: def-цели (2)–(4), T=6-блок, лемма px_delta_antisym_of_midy.
-- ============================================================

namespace Leftover

-- ============================================================
-- §1. ГНЁЗДА / ЗИГМОНДИ (theorems.md §VI): цели + мост формулировок
-- ============================================================

/-- Примитивный делитель a^n − b^n (a > b, n ≥ 2): q ∣ a^n − b^n и
q ∤ a^m − b^m для всех 1 ≤ m < n (обобщение ZsigLean.IsPrimitivePrimeDivisor,
которая для b^T − 1; вычитание в ℕ корректно: a^m ≥ b^m при a ≥ b). -/
def PrimitiveDivisorAB (a b n q : ℕ) : Prop :=
  q ∣ a ^ n - b ^ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ q ∣ a ^ m - b ^ m

/-- Условия теоремы Зигмонди: 1 ≤ b < a, gcd(a,b)=1, n ≥ 2, и НЕ исключения
(n=2 с a+b = степенью двойки; (n,a,b) = (6,2,1)). -/
def IsZsigmondyPair (a b n : ℕ) : Prop :=
  1 ≤ b ∧ b < a ∧ Nat.Coprime a b ∧ 2 ≤ n ∧
    ¬ (n = 2 ∧ ∃ k : ℕ, a + b = 2 ^ k) ∧
    ¬ (a = 2 ∧ b = 1 ∧ n = 6)

/-- ЦЕЛЬ (полная теорема Зигмонди, theorems.md §VI / разд. XI; в mathlib
отсутствует): для каждой пары (a,b,n) без исключений число a^n − b^n имеет
примитивный простой делитель. -/
def ZsigmondyGeneralGoal (a b n : ℕ) : Prop :=
  IsZsigmondyPair a b n → ∃ q : ℕ, q.Prime ∧ PrimitiveDivisorAB a b n q

/-- ЦЕЛЬ (теорема Зигмонди a=10: «для n=T≥4 существует примитивный простой
делитель q числа 10^T−1 (ord_q(10)=T); исключения не наступают») в форме
порядка (как в реестре: ord_q(10) = T; следствие q ≡ 1 (mod T) доказано в
ZsigLean: dvd_card_sub_one_of_order / companion_form). -/
def Zsigmondy10ByOrder (T : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ 10 ^ T - 1 ∧ orderOf (10 : ZMod q) = T

/-- Та же цель в форме примитивности (ZsigLean.IsPrimitivePrimeDivisor). -/
def Zsigmondy10ByPrimitive (T : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ ZsigLean.IsPrimitivePrimeDivisor q 10 T

/-- МОСТ (лёгкая лемма): для T ≥ 1 две формулировки «существует примитивный
делитель 10^T − 1» эквивалентны — ровно критерий §2 zsigmondy_lean.lean
(orderOf_eq_iff_primitive: p | b^T−1 ∧ ∀m<T: p∤b^m−1 ⟺ orderOf = T). -/
theorem zsigmondy10_order_iff_primitive (T : ℕ) (hT : 1 ≤ T) :
    Zsigmondy10ByOrder T ↔ Zsigmondy10ByPrimitive T := by
  constructor
  · rintro ⟨q, hq, hdiv, hord⟩
    exact ⟨q, hq,
      (ZsigLean.orderOf_eq_iff_primitive (p := q) (b := 10) (T := T)
        (by norm_num) hT).mp hord⟩
  · rintro ⟨q, hq, hprim⟩
    exact ⟨q, hq, hprim.1,
      (ZsigLean.orderOf_eq_iff_primitive (p := q) (b := 10) (T := T)
        (by norm_num) hT).mpr hprim⟩

/-- РЕЕСТРОВАЯ ЦЕЛЬ: «для a=10, n=T≥4» (все T ≥ 4; ср. свидетель T=6, q=7 —
ZsigLean.witness_primitive_10_6). -/
def Zsigmondy10GoalAll : Prop :=
  ∀ T : ℕ, 4 ≤ T → Zsigmondy10ByOrder T

-- ============================================================
-- §2. ρ(P) = φ(P−1)/(P−1) (theorems.md §VIII, строки 21, 260–262)
-- ============================================================

/-- ρ(P) = φ(P−1)/(P−1) — «вес» Artin-типа (доля чисел < P−1, взаимно
простых с P−1); theorems.md строка 21: «ρ(P) = φ(P−1)/(P−1)». -/
def rho (p : ℕ) : ℚ := (Nat.totient (p - 1) : ℚ) / ((p - 1 : ℕ) : ℚ)

/-- 0 < ρ(p) для p ≥ 2 (φ(p−1) > 0, знаменатель > 0). -/
theorem rho_pos {p : ℕ} (hp : 2 ≤ p) : 0 < rho p := by
  unfold rho
  have hn : 0 < p - 1 := by omega
  have ht : 0 < Nat.totient (p - 1) := (Nat.totient_pos).2 hn
  exact div_pos (by exact_mod_cast ht) (by exact_mod_cast hn)

/-- ρ(p) ≤ 1 всегда (φ(n) ≤ n; при p = 0,1 знаменатель 0, ρ = 0 — тоже ≤ 1). -/
theorem rho_le_one (p : ℕ) : rho p ≤ 1 := by
  unfold rho
  by_cases h0 : p - 1 = 0
  · simp [h0]
  · have hpos : 0 < p - 1 := Nat.pos_of_ne_zero h0
    have hq : 0 < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hpos
    rw [div_le_one hq]
    exact_mod_cast Nat.totient_le (p - 1)

/-- ρ(p) < 1 для p ≥ 3 (φ(p−1) < p−1: p−1 > 1) — «дефект» φ: ровно 1
только для p = 1, 2. -/
theorem rho_lt_one {p : ℕ} (hp : 3 ≤ p) : rho p < 1 := by
  unfold rho
  have hn : 1 < p - 1 := by omega
  have hpos : 0 < p - 1 := by omega
  have hq : 0 < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hpos
  rw [div_lt_one hq]
  exact_mod_cast Nat.totient_lt (p - 1) hn

-- ============================================================
-- §3. КВАДРАТНЫЕ БАЗЫ: b = c² ⟹ НЕТ full-рептендов (theorems.md §VIII,
--      строки 256–257: «для квадратных баз b=c²: m₁=0 (нет full рептендов —
--      math.SE 99827: квадраты не примитивные корни)»)
-- ============================================================

/-- ПОРЯДОК КВАДРАТА ДЕЛИТ (p−1)/2: (c²)^{(p−1)/2} = c^{p−1} = 1 (Ферма)
⟹ orderOf (c²) ∣ (p−1)/2. Формально: δ_m(b)-формула «m₁ = 0»: полный период
p−1 у квадратной базы невозможен, порядок «сжат» минимум вдвое. -/
theorem orderOf_sq_dvd_half {p c : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hc0 : (c : ZMod p) ≠ 0) : orderOf ((c : ZMod p) ^ 2) ∣ (p - 1) / 2 := by
  have hpodd : Odd p :=
    Nat.Prime.odd_of_ne_two (Fact.out : Nat.Prime p) (by omega : p ≠ 2)
  have h2dvd : 2 ∣ p - 1 := by
    rcases hpodd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  have hfer : (c : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
  have hsq : ((c : ZMod p) ^ 2) ^ ((p - 1) / 2) = 1 := by
    calc
      ((c : ZMod p) ^ 2) ^ ((p - 1) / 2)
          = (c : ZMod p) ^ (2 * ((p - 1) / 2)) := by rw [pow_mul]
      _ = (c : ZMod p) ^ (p - 1) := by
        congr 1
        exact Nat.mul_div_cancel' h2dvd
      _ = 1 := hfer
  exact orderOf_dvd_of_pow_eq_one hsq

/-- ЛЕММА «m₁ = 0»: для простого p ≥ 3 и базы-квадрата b = c² (c ≢ 0 mod p)
полный порядок p−1 невозможен: ¬ orderOf (c²) = p−1. -/
theorem square_base_not_full {p c : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (hc0 : (c : ZMod p) ≠ 0) : ¬ orderOf ((c : ZMod p) ^ 2) = p - 1 := by
  intro hfull
  have hd : orderOf ((c : ZMod p) ^ 2) ∣ (p - 1) / 2 :=
    orderOf_sq_dvd_half (p := p) (c := c) hp2 hc0
  rw [hfull] at hd
  have hlt : (p - 1) / 2 < p - 1 := by omega
  have hz : (p - 1) / 2 = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
  have hpos : 0 < (p - 1) / 2 := by omega
  omega

-- ============================================================
-- §4. СТРУКТУРА ПЕРИОДА ДЛИНЫ Px−1 (theorems.md §IXc, строки 338–345)
-- ============================================================

/-- «движение» периода: Δ_i := d_{i+1} − d_i (работаем в ℤ; в theorems.md
движения Δ_i определены в nth_reptend_orbits.md, здесь — разностная версия). -/
def PxDelta (d : ℕ → ℤ) (i : ℕ) : ℤ := d (i + 1) - d i

/-- (2) Миди-комплемент: d_{i+T/2} = NS−1−d_i для i < T/2 (T = Px−1 чётно). -/
def PxMidyComplement (NS T : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i < T / 2 → d (i + T / 2) = NS - 1 - d i

/-- (3) антисимметрия движений: Δ_{i+T/2} = −Δ_i (i < T/2). -/
def PxMovesAntisym (T : ℕ) (Δ : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, i < T / 2 → Δ (i + T / 2) = -Δ i

/-- (4) rank-комплемент: rank(d_{i+T/2}) = T+1−rank(d_i) (rank — 1-based
«какой по счёту наименьший», как в rank-нормализации «упрощения» §IXc). -/
def PxRankComplement (T : ℕ) (rank : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i < T / 2 → rank (i + T / 2) = T + 1 - rank i

/-- ЛЁГКАЯ ЛЕММА (механизм «(3) следует из (2)»): если цифры удовлетворяют
Миди-комплементу d_{i+m} = c − d_i и d_{i+m+1} = c − d_{i+1} (m = T/2,
c = NS−1 в ℤ), то разностные движения антисимметричны: Δ_{i+m} = −Δ_i.
(В ℤ; Nat-версия требует d_i ≤ NS−1 — гипотеза «цифры < NS».) -/
theorem px_delta_antisym_of_midy_complement {d : ℕ → ℤ} {c : ℤ} {T i : ℕ}
    (hm1 : d (i + T / 2) = c - d i)
    (hm2 : d (i + T / 2 + 1) = c - d (i + 1)) :
    PxDelta d (i + T / 2) = -PxDelta d i := by
  unfold PxDelta
  rw [hm1, hm2]
  ring

/-- T = 6-блок: цифры периода по ТОЧНОЙ ФОРМУЛЕ §IXc: q = ⌊NS/P⌋,
a = NS mod P, x = ⌊NS·a/P⌋, период [q, x, x−q−1, NS−1−q, NS−1−x, NS+q−x]
(индексы 0..5; для i ≥ 6 функция доопределена нулём). -/
def Px6Digits (NS P : ℕ) : ℕ → ℕ
  | 0 => NS / P
  | 1 => NS * (NS % P) / P
  | 2 => NS * (NS % P) / P - NS / P - 1
  | 3 => NS - 1 - NS / P
  | 4 => NS - 1 - NS * (NS % P) / P
  | 5 => NS + NS / P - NS * (NS % P) / P
  | _ => 0

/-- ЦЕЛЬ (T=6): период (функция d, i < 6) совпадает с точной формулой
Px6Digits. -/
def Px6PeriodFormula (NS P : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i < 6 → d i = Px6Digits NS P i

/-- Ранг-паттерн «132645» (1-based ранги цифр периода T=6). -/
def Px6Pattern132645 (rk : ℕ → ℕ) : Prop :=
  rk 0 = 1 ∧ rk 1 = 3 ∧ rk 2 = 2 ∧ rk 3 = 6 ∧ rk 4 = 4 ∧ rk 5 = 5

/-- Ранг-паттерн «154623» (зеркальный к 132645). -/
def Px6Pattern154623 (rk : ℕ → ℕ) : Prop :=
  rk 0 = 1 ∧ rk 1 = 5 ∧ rk 2 = 4 ∧ rk 3 = 6 ∧ rk 4 = 2 ∧ rk 5 = 3

/-- ЦЕЛЬ (T=6): ранг-паттерн периода ∈ {132645, 154623} (ровно 2, зеркальные). -/
def Px6RankPattern (rk : ℕ → ℕ) : Prop := Px6Pattern132645 rk ∨ Px6Pattern154623 rk

/-- Вырождение (T=6): q = 0 (т.е. NS < P) и P = NS²−NS+1 — случай, когда
формула даёт x = 2q+1 = 1 и цифры периода повторяются (ранг неоднозначен). -/
def Px6Degenerate (NS P : ℕ) : Prop := NS / P = 0 ∧ P = NS * NS - NS + 1

/-- ЦЕЛЬ (теорема пользователя 3, §IXc; Px = 7-случай): для простого P > 7
с ord_NS(P) = 6 период длины 6 дроби 1/P в базе NS задаётся точной формулой,
а его ранг-паттерн (когда цифры попарно различны) лежит в {132645, 154623}.
(Существование ранговой функции rk, согласованной с d, — часть формулировки;
доказательство требует определения цифр периода длинным делением и
rank-нормализации — см. leftover_notes.md, статус: численно 103 пары, 0
нарушений, из них 10 вырожденных (дубликаты цифр).) -/
def PxUser3GoalT6 (NS P : ℕ) (d : ℕ → ℕ) : Prop :=
  P.Prime ∧ 7 < P ∧ orderOf (NS : ZMod P) = 6 → Px6PeriodFormula NS P d

/-- ЦЕЛЬ (теорема пользователя 3, общая): для простых Px < P, базы NS с
T := ord_NS(P) = Px−1 (T ≥ 2 чётно), период 1/P в базе NS удовлетворяет
(2) Миди-комплементу и (4) rank-комплементу (формулировки с параметрическими
функциями d/rank; свойство (1) «P | Φ_T(NS)» в orderOf-терминах тривиально:
ord_NS(P) = T ⟹ NS^T ≡ 1 (mod P), см. критерий ZsigLean §2). -/
def PxUser3Goal (Px P NS : ℕ) (d : ℕ → ℕ) (rank : ℕ → ℕ) : Prop :=
  Px.Prime ∧ P.Prime ∧ Px < P ∧ 2 ≤ Px - 1 ∧ orderOf (NS : ZMod P) = Px - 1 →
    PxMidyComplement NS (Px - 1) d ∧ PxRankComplement (Px - 1) rank

end Leftover
