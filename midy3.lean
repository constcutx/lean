import Mathlib

-- ============================================================
-- midy3.lean — m₃(3) И ИСКЛЮЧЕНИЕ N = 7 (план LEANIFY §23, агент A9).
-- ============================================================
-- ТОЧНЫЙ СМЫСЛ m₃ (сверено с ath/research/MIDY_M3.md и скриптом
-- ath/research/midy_m3_exceptions.py; формула (1) отчёта):
--
--   Пусть N ∈ M₃(b) («9-свойство» для трёх блоков): gcd(N,b) = 1,
--   e = ord_N(b) = orderOf (b : ZMod N) делится на 3, m = e/3 и
--   N ∣ (b^e − 1)/(b^m − 1) = b^{2m} + b^m + 1.
--   Тогда сумма трёх m-значных блоков периода x/N равна
--   m₃(x)·(b^m − 1), где множитель Миди-3 равен
--
--       m₃(x) = ( x + (x·u mod N) + (x·u² mod N) ) / N,   u = b^m mod N,
--
--   и лежит в {1, 2} (сумма вычетов делится на N: 1+u+u² ≡ 0 (mod N)).
--   Блоки периода — целые части ⌊b^m·r/N⌋ от вычетов r ∈ {x, xu, xu²}.
--
-- РЕЕСТР (план LEANIFY §23): «m₃(3) ≠ 1: 4121 случай, 0 нарушений
-- (базы 2..12); единственное исключение — N = 7». Т.е. для ВСЕХ пар
-- N ∈ M₃(b), b = 2..12, N ≤ 5000 (4121 пара): m₃(3) = 1, кроме N = 7,
-- где m₃(3) = 2 (3/7 в базе 10: 42+85+71 = 198 = 2·99).
-- ВНИМАНИЕ: строка ТЗ «для N=7: m₃(3)=1; для выборки: m₃(3)≠1»
-- перепутана местами — по данным и отчёту MIDY_M3.md исключение именно
-- N = 7 и именно со значением m₃(3) = 2 ≠ 1 (см. ath/research/
-- midy3_report.md). Здесь формализовано верное утверждение.
--
-- ЧТО ДОКАЗАНО (без sorry/axiom/native_decide):
--   §2  арифметическое ядро: a² % N = N−1−a и (k·a²) % N = (kN − (k·a)%N − k) % N
--       при N ∣ a²+a+1;
--   §3  m₃(1) = 1 и m₃(2) = 1 (при N ≥ 4, 2 ≤ a < N, N ∣ a²+a+1);
--   §4  КРИТЕРИЙ: m₃(3) = 2 ⟺ N−2 ≤ (3a)%N ⟺ 3a ≡ −2 или −1 (mod N);
--       m₃(3) = 1 в остальных случаях;
--   §5  ГЛАВНАЯ ТЕОРЕМА: m₃(3) ≠ 1 ⟺ N = 7 (при N ≥ 4, a < N,
--       N ∣ a²+a+1; ключ: 9(a²+a+1) = (3a+1)(3a+2) + 7);
--   §6  мост к M₃(b): для N ∈ M₃(b) вычет u = b^{ord/3} mod N
--       удовлетворяет N ∣ u²+u+1, т.е. m3base попадает в §4–§5;
--   §7–§8 витрины: N = 7 во всех базах b ≡ 2,3,4,5 (mod 7) (b = 2,3,4,5,
--       9,10,11,12) даёт m₃(3) = 2; выборка малых N из питон-данных
--       (основания 2, 4, 10: N = 13, 19, 21, 31, 37, 39) даёт m₃(3) = 1;
--       базовые 6, 8 не дают исключения (3 ∤ ord_7(6) = 2, ord_7(8) = 1);
--   §9  блочные витрины (непосредственная арифметика блоков): 42+85+71 =
--       198 = 2·99 (исключение 3/7), 14+28+57 = 99, 07+69+23 = 99 и др.
-- ============================================================

set_option linter.style.haveILetI false

namespace Midy3

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- m₃(x) — множитель Миди-3 (число m-блочных «девяток» в сумме трёх
блоков периода x/N): m₃(x) = (x + (x·u mod N) + (x·u² mod N)) / N,
где u = b^m mod N — вычет третьего блока (m = ord_N(b)/3).
Для N ∈ M₃(b) значение равно целому множителю: сумма трёх m-значных
блоков периода x/N равна m₃(x)·(b^m − 1). -/
def m3 (N x u : ℕ) : ℕ := (x + (x * u) % N + (x * u ^ 2) % N) / N

/-- u = b^(ord_N(b)/3) mod N — вычет, с которого начинается третий блок. -/
noncomputable def m3u (N b : ℕ) : ℕ := b ^ (orderOf (b : ZMod N) / 3) % N

/-- m₃(x) для пары (N,b) ∈ M₃(b): подстановка u = m3u N b. -/
noncomputable def m3base (N b x : ℕ) : ℕ := m3 N x (m3u N b)

/-- N ∈ M₃(b) («9-свойство» для 3 блоков, Lewittes): 1 < N, gcd(N,b) = 1,
3 ∣ ord_N(b) и N ∣ b^{2m} + b^m + 1 при m = ord_N(b)/3 (эквивалентно
N ∣ (b^{3m}−1)/(b^m−1)). -/
def InM3 (N b : ℕ) : Prop :=
  1 < N ∧ Nat.Coprime N b ∧ 3 ∣ orderOf (b : ZMod N) ∧
    N ∣ b ^ (2 * (orderOf (b : ZMod N) / 3)) + b ^ (orderOf (b : ZMod N) / 3) + 1

/-- Сумма трёх m-значных блоков 3m-значного числа A:
A = B₃·b^{2m} + B₂·b^m + B₁ ↦ B₃ + B₂ + B₁. -/
def blockSum (b m A : ℕ) : ℕ := A / b ^ (2 * m) + (A / b ^ m) % b ^ m + A % b ^ m

-- ============================================================
-- §2. АРИФМЕТИЧЕСКОЕ ЯДРО
-- ============================================================

/-- Из N ∣ a²+a+1 (и a+1 ≤ N) следует a² % N = N−1−a: остатки 1, a, a²
в сумме дают N (это же — равенство m₃(1) = 1). -/
lemma sq_mod_eq (N a : ℕ) (ha : a + 1 ≤ N) (h : N ∣ a ^ 2 + a + 1) :
    a ^ 2 % N = N - 1 - a := by
  have hN : 0 < N := by omega
  have hsum : (a ^ 2 + (a + 1)) % N = 0 := by
    rw [show a ^ 2 + (a + 1) = a ^ 2 + a + 1 by ring]
    exact Nat.mod_eq_zero_of_dvd h
  have h2 : ((N - 1 - a) + (a + 1)) % N = 0 := by
    rw [show (N - 1 - a) + (a + 1) = N by omega]
    exact Nat.mod_self N
  have h1 : a ^ 2 + (a + 1) ≡ (N - 1 - a) + (a + 1) [MOD N] := by
    show (a ^ 2 + (a + 1)) % N = ((N - 1 - a) + (a + 1)) % N
    rw [hsum, h2]
  have h3 : a ^ 2 ≡ N - 1 - a [MOD N] := Nat.ModEq.add_right_cancel' (a + 1) h1
  have h4 : a ^ 2 % N = (N - 1 - a) % N := h3
  rwa [Nat.mod_eq_of_lt (by omega : N - 1 - a < N)] at h4

/-- Ключевое сравнение для степени k: из N ∣ a²+a+1 (k > 0, N > 0) следует
(k·a²) % N = (k·N − (k·a)%N − k) % N (так как k·a² ≡ −(k·a + k) (mod N)). -/
lemma k_sq_mod_eq (N a k : ℕ) (hk : 0 < k) (hN : 0 < N) (h : N ∣ a ^ 2 + a + 1) :
    (k * a ^ 2) % N = (k * N - (k * a) % N - k) % N := by
  have hA : (k * a ^ 2 + ((k * a) % N + k)) % N = 0 := by
    have hmod : (k * a ^ 2 + ((k * a) % N + k)) % N
        = (k * a ^ 2 + (k * a + k)) % N := by
      have h1 : (((k * a) % N + k)) % N = (k * a + k) % N := by
        rw [Nat.add_mod (k * a % N) k N, Nat.add_mod (k * a) k N, Nat.mod_mod]
      calc
        (k * a ^ 2 + ((k * a) % N + k)) % N
            = ((k * a ^ 2) % N + (((k * a) % N + k) % N)) % N := Nat.add_mod _ _ _
        _ = ((k * a ^ 2) % N + ((k * a + k) % N)) % N := by rw [h1]
        _ = (k * a ^ 2 + (k * a + k)) % N := (Nat.add_mod _ _ _).symm
    rw [hmod, show k * a ^ 2 + (k * a + k) = k * (a ^ 2 + a + 1) by ring]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h k)
  have hB : ((k * N - (k * a) % N - k) + ((k * a) % N + k)) % N = 0 := by
    have hs1 : (k * a) % N < N := Nat.mod_lt (k * a) hN
    have hle : (k * a) % N + k ≤ k * N := by nlinarith [hs1, hk, hN]
    have hs : (k * N - (k * a) % N - k) + ((k * a) % N + k) = k * N := by
      rw [Nat.sub_sub]
      exact Nat.sub_add_cancel hle
    rw [hs]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_left N k)
  have hmain : k * a ^ 2 + ((k * a) % N + k)
      ≡ (k * N - (k * a) % N - k) + ((k * a) % N + k) [MOD N] := by
    show (k * a ^ 2 + ((k * a) % N + k)) % N
        = ((k * N - (k * a) % N - k) + ((k * a) % N + k)) % N
    rw [hA, hB]
  exact Nat.ModEq.add_right_cancel' ((k * a) % N + k) hmain

-- ============================================================
-- §3. m₃(1) = 1 И m₃(2) = 1 (H6/H6' реестра, 0 нарушений)
-- ============================================================

/-- m₃(1) = 1: 1 + a + (N−1−a) = N (остаток a² равен N−1−a). -/
theorem m3_one_eq_one (N a : ℕ) (hN : 0 < N) (ha : a < N)
    (h : N ∣ a ^ 2 + a + 1) : m3 N 1 a = 1 := by
  have hs : a ^ 2 % N = N - 1 - a := sq_mod_eq N a (by omega) h
  unfold m3
  rw [one_mul, one_mul, Nat.mod_eq_of_lt ha, hs]
  have hsum : 1 + a + (N - 1 - a) = N := by omega
  rw [hsum, Nat.div_self hN]

/-- m₃(2) = 1 (N ≥ 4, N ∣ a²+a+1). Случай 2a ≡ −1 (mod N)
невозможен: он влечёт N | 3, т.е. N ≤ 3 < 4. (Гипотезы 2 ≤ a < N
сохранены для соответствия контексту M₃, в доказательстве не нужны.) -/
theorem m3_two_eq_one (N a : ℕ) (hN : 4 ≤ N) (_ha2 : 2 ≤ a) (_haN : a < N)
    (h : N ∣ a ^ 2 + a + 1) : m3 N 2 a = 1 := by
  have hN0 : 0 < N := by omega
  have hs := k_sq_mod_eq N a 2 (by norm_num) hN0 h
  have hlt : (2 * a) % N < N := Nat.mod_lt _ hN0
  rcases (by omega : (2 * a) % N ≤ N - 2 ∨ (2 * a) % N = N - 1) with h1 | h1
  · have hs2 : 2 * a ^ 2 % N = N - 2 - (2 * a) % N := by
      rw [hs]
      have key : (2 * N - (2 * a) % N - 2) % N = N - 2 - (2 * a) % N := by
        rw [Nat.mod_eq_sub_mod (by omega : N ≤ 2 * N - (2 * a) % N - 2)]
        rw [show 2 * N - (2 * a) % N - 2 - N = N - 2 - (2 * a) % N by omega]
        exact Nat.mod_eq_of_lt (by omega : N - 2 - (2 * a) % N < N)
      rw [key]
    unfold m3
    rw [hs2]
    have hsum : 2 + 2 * a % N + (N - 2 - 2 * a % N) = N := by omega
    rw [hsum, Nat.div_self hN0]
  · exfalso
    have h2a : N ∣ (2 * a) + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      obtain ⟨q, hq⟩ : ∃ q, 2 * a + 1 = N * q := by
        refine ⟨(2 * a) / N + 1, ?_⟩
        have hdiv := Nat.div_add_mod (2 * a) N
        rw [Nat.mul_succ]
        omega
      rw [hq]
      exact Nat.mul_mod_right N q
    have hsq : N ∣ (2 * a + 1) ^ 2 := by
      have := dvd_mul_of_dvd_left h2a (2 * a + 1)
      rwa [pow_two]
    have hsum4 : N ∣ (2 * a + 1) ^ 2 + 3 := by
      rw [show (2 * a + 1) ^ 2 + 3 = 4 * (a ^ 2 + a + 1) by ring]
      exact dvd_mul_of_dvd_right h 4
    have h3 : N ∣ 3 := by
      have hsub := Nat.dvd_sub hsum4 hsq
      rwa [show (2 * a + 1) ^ 2 + 3 - (2 * a + 1) ^ 2 = 3 by omega] at hsub
    have hle : N ≤ 3 := Nat.le_of_dvd (by norm_num) h3
    omega

-- ============================================================
-- §4. КРИТЕРИЙ m₃(3) (три случая по остатку s = (3a)%N)
-- ============================================================

/-- Три случая для m₃(3) при N ∣ a²+a+1, N ≥ 3: s = (3a)%N либо ≤ N−3
(тогда m₃(3) = 1), либо = N−2 или N−1 (тогда m₃(3) = 2). -/
lemma m3_three_cases (N a : ℕ) (hN : 3 ≤ N) (h : N ∣ a ^ 2 + a + 1) :
    ((3 * a) % N ≤ N - 3 ∧ m3 N 3 a = 1) ∨
    ((3 * a) % N = N - 2 ∧ m3 N 3 a = 2) ∨
    ((3 * a) % N = N - 1 ∧ m3 N 3 a = 2) := by
  have hN0 : 0 < N := by omega
  have hs := k_sq_mod_eq N a 3 (by norm_num) hN0 h
  have hlt : (3 * a) % N < N := Nat.mod_lt _ hN0
  rcases (by omega :
      (3 * a) % N ≤ N - 3 ∨ (3 * a) % N = N - 2 ∨ (3 * a) % N = N - 1) with
    h1 | h1 | h1
  · left
    refine ⟨h1, ?_⟩
    have hs2 : 3 * a ^ 2 % N = N - 3 - (3 * a) % N := by
      rw [hs]
      have key : (3 * N - (3 * a) % N - 3) % N = N - 3 - (3 * a) % N := by
        rw [Nat.mod_eq_sub_mod (by omega : N ≤ 3 * N - (3 * a) % N - 3)]
        rw [show 3 * N - (3 * a) % N - 3 - N = 2 * N - (3 * a) % N - 3 by omega]
        rw [Nat.mod_eq_sub_mod (by omega : N ≤ 2 * N - (3 * a) % N - 3)]
        rw [show 2 * N - (3 * a) % N - 3 - N = N - 3 - (3 * a) % N by omega]
        exact Nat.mod_eq_of_lt (by omega : N - 3 - (3 * a) % N < N)
      rw [key]
    unfold m3
    rw [hs2]
    have hsum : 3 + 3 * a % N + (N - 3 - 3 * a % N) = N := by omega
    rw [hsum, Nat.div_self hN0]
  · right; left
    refine ⟨h1, ?_⟩
    have hs2 : 3 * a ^ 2 % N = N - 1 := by
      rw [hs, h1]
      have key : (3 * N - (N - 2) - 3) % N = N - 1 := by
        rw [show 3 * N - (N - 2) - 3 = 2 * N - 1 by omega]
        rw [Nat.mod_eq_sub_mod (by omega : N ≤ 2 * N - 1)]
        rw [show 2 * N - 1 - N = N - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega : N - 1 < N)
      rw [key]
    unfold m3
    rw [hs2, h1]
    have hsum : 3 + (N - 2) + (N - 1) = 2 * N := by omega
    rw [hsum, Nat.mul_div_left 2 hN0]
  · right; right
    refine ⟨h1, ?_⟩
    have hs2 : 3 * a ^ 2 % N = N - 2 := by
      rw [hs, h1]
      have key : (3 * N - (N - 1) - 3) % N = N - 2 := by
        rw [show 3 * N - (N - 1) - 3 = 2 * N - 2 by omega]
        rw [Nat.mod_eq_sub_mod (by omega : N ≤ 2 * N - 2)]
        rw [show 2 * N - 2 - N = N - 2 by omega]
        exact Nat.mod_eq_of_lt (by omega : N - 2 < N)
      rw [key]
    unfold m3
    rw [hs2, h1]
    have hsum : 3 + (N - 1) + (N - 2) = 2 * N := by omega
    rw [hsum, Nat.mul_div_left 2 hN0]

/-- КРИТЕРИЙ: m₃(3) = 2 ⟺ N−2 ≤ (3a)%N (⟺ 3a ≡ −2 или −1 (mod N)). -/
theorem m3_three_eq_two_iff (N a : ℕ) (hN : 3 ≤ N) (h : N ∣ a ^ 2 + a + 1) :
    m3 N 3 a = 2 ↔ N - 2 ≤ (3 * a) % N := by
  rcases m3_three_cases N a hN h with ⟨h1, hm⟩ | ⟨h1, hm⟩ | ⟨h1, hm⟩
  · rw [hm]; constructor <;> intro hh <;> omega
  · rw [hm, h1]; constructor <;> intro hh <;> omega
  · rw [hm, h1]; constructor <;> intro hh <;> omega

/-- КРИТЕРИЙ (дополнение): m₃(3) = 1 ⟺ (3a)%N ≤ N−3. -/
theorem m3_three_eq_one_iff (N a : ℕ) (hN : 3 ≤ N) (h : N ∣ a ^ 2 + a + 1) :
    m3 N 3 a = 1 ↔ (3 * a) % N ≤ N - 3 := by
  rcases m3_three_cases N a hN h with ⟨h1, hm⟩ | ⟨h1, hm⟩ | ⟨h1, hm⟩
  · rw [hm]; constructor <;> intro hh <;> omega
  · rw [hm, h1]; constructor <;> intro hh <;> omega
  · rw [hm, h1]; constructor <;> intro hh <;> omega

-- ============================================================
-- §5. ГЛАВНАЯ ТЕОРЕМА: m₃(3) ≠ 1 ⟺ N = 7
-- ============================================================

/-- ГЛАВНАЯ ТЕОРЕМА (§23): при N ≥ 4, a < N, N ∣ a²+a+1:
m₃(3) ≠ 1 в точности при N = 7 (единственное исключение; там m₃(3) = 2).
Прямое направление: m₃(3) = 2 ⟹ 3a ≡ −1 или −2 (mod N) ⟹
9(a²+a+1) = (3a+1)(3a+2) + 7 ⟹ N | 7. Обратное: N = 7 ⟹ a ∈ {2,4} ⟹ 2. -/
theorem m3_three_ne_one_iff_seven (N a : ℕ) (hN : 4 ≤ N) (haN : a < N)
    (h : N ∣ a ^ 2 + a + 1) : m3 N 3 a ≠ 1 ↔ N = 7 := by
  constructor
  · intro hne
    by_cases hcrit : N - 2 ≤ (3 * a) % N
    · have hs : (3 * a) % N = N - 2 ∨ (3 * a) % N = N - 1 := by
        have := Nat.mod_lt (3 * a) (by omega : 0 < N)
        omega
      have hdvd : N ∣ 3 * a + 1 ∨ N ∣ 3 * a + 2 := by
        rcases hs with hs | hs
        · right
          rw [Nat.dvd_iff_mod_eq_zero]
          obtain ⟨q, hq⟩ : ∃ q, 3 * a + 2 = N * q := by
            refine ⟨(3 * a) / N + 1, ?_⟩
            have hdiv := Nat.div_add_mod (3 * a) N
            rw [Nat.mul_succ]
            omega
          rw [hq]
          exact Nat.mul_mod_right N q
        · left
          rw [Nat.dvd_iff_mod_eq_zero]
          obtain ⟨q, hq⟩ : ∃ q, 3 * a + 1 = N * q := by
            refine ⟨(3 * a) / N + 1, ?_⟩
            have hdiv := Nat.div_add_mod (3 * a) N
            rw [Nat.mul_succ]
            omega
          rw [hq]
          exact Nat.mul_mod_right N q
      have h7 : N ∣ 7 := by
        have h9 : N ∣ 9 * (a ^ 2 + a + 1) := dvd_mul_of_dvd_right h 9
        have h9' : N ∣ (3 * a + 1) * (3 * a + 2) + 7 := by
          rwa [show 9 * (a ^ 2 + a + 1) = (3 * a + 1) * (3 * a + 2) + 7 by ring] at h9
        have hprod : N ∣ (3 * a + 1) * (3 * a + 2) := by
          rcases hdvd with hd | hd
          · exact dvd_mul_of_dvd_left hd (3 * a + 2)
          · exact dvd_mul_of_dvd_right hd (3 * a + 1)
        have hsub := Nat.dvd_sub h9' hprod
        rwa [show (3 * a + 1) * (3 * a + 2) + 7 - (3 * a + 1) * (3 * a + 2) = 7 by omega]
          at hsub
      have hle : N ≤ 7 := Nat.le_of_dvd (by norm_num) h7
      have hcases : N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact absurd h7 (by norm_num)
      · exact absurd h7 (by norm_num)
      · exact absurd h7 (by norm_num)
      · rfl
    · have hm1 : m3 N 3 a = 1 :=
        (m3_three_eq_one_iff N a (by omega) h).mpr (by omega)
      exact absurd hm1 hne
  · intro hN7
    subst hN7
    have ha : a = 2 ∨ a = 4 := by
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · left; rfl
      · exact absurd h (by norm_num)
      · right; rfl
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
    rcases ha with rfl | rfl
    · show m3 7 3 2 ≠ 1
      norm_num [m3]
    · show m3 7 3 4 ≠ 1
      norm_num [m3]

/-- Для N = 7 и любого допустимого a (a < 7, 7 ∣ a²+a+1, т.е. a ∈ {2,4})
значение равно 2: m₃(3) = 2 в точности реализует исключение. -/
theorem m3_three_seven (a : ℕ) (ha : a < 7) (h : 7 ∣ a ^ 2 + a + 1) :
    m3 7 3 a = 2 := by
  have ha' : a = 2 ∨ a = 4 := by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · left; rfl
    · exact absurd h (by norm_num)
    · right; rfl
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  rcases ha' with rfl | rfl <;> norm_num [m3]

-- ============================================================
-- §6. МОСТ К M₃(b): вычет u = m3u N b удовлетворяет N ∣ u²+u+1
-- ============================================================

/-- Если N ∈ M₃(b) (N ∣ b^{2m}+b^m+1, m = ord/3), то вычет
u = m3u N b ≡ b^m (mod N) удовлетворяет N ∣ u²+u+1 — т.е. пара (N,u)
попадает под критерии §4–§5. -/
theorem dvd_sq_add_one_of_InM3 (N b : ℕ) (hm : InM3 N b) :
    N ∣ m3u N b ^ 2 + m3u N b + 1 := by
  obtain ⟨-, -, -, hdiv⟩ := hm
  set m := orderOf (b : ZMod N) / 3 with hmdef
  have h1 : m3u N b ≡ b ^ m [MOD N] := Nat.mod_modEq (b ^ m) N
  have h2 : m3u N b ^ 2 ≡ (b ^ m) ^ 2 [MOD N] := Nat.ModEq.pow 2 h1
  have h4 : (b ^ m) ^ 2 = b ^ (2 * m) := by
    rw [← pow_mul, Nat.mul_comm m 2]
  have h3 : m3u N b ^ 2 + m3u N b + 1 ≡ b ^ (2 * m) + b ^ m + 1 [MOD N] := by
    have h3' : m3u N b ^ 2 + m3u N b + 1 ≡ (b ^ m) ^ 2 + b ^ m + 1 [MOD N] :=
      Nat.ModEq.add (Nat.ModEq.add h2 h1) (Nat.ModEq.refl 1)
    rwa [h4] at h3'
  have h5 : (m3u N b ^ 2 + m3u N b + 1) % N = 0 := by
    rw [h3]
    exact Nat.mod_eq_zero_of_dvd hdiv
  exact Nat.dvd_of_mod_eq_zero h5

-- ============================================================
-- §7. ПОРЯДКИ ord_7(b), ординаты выборки (все — orderOf_eq_iff + decide)
-- ============================================================

/-- ord_7(2) = 3: 2³ = 8 ≡ 1, 2, 4 ≠ 1. -/
theorem ord_7_2 : orderOf ((2 : ℕ) : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(3) = 6: 3³ = 27 ≡ 6 = −1, 3⁶ ≡ 1; проверены все m < 6. -/
theorem ord_7_3 : orderOf ((3 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(4) = 3: 4³ = 64 ≡ 1, 4, 4² = 16 ≡ 2 ≠ 1. -/
theorem ord_7_4 : orderOf ((4 : ℕ) : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(5) = 6: 5³ = 125 ≡ 6 = −1, 5⁶ ≡ 1. -/
theorem ord_7_5 : orderOf ((5 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(6) = 2: 6 ≡ −1; 6 ≠ 1, 6² = 36 ≡ 1. 3 ∤ 2 ⟹ 7 ∉ M₃(6). -/
theorem ord_7_6 : orderOf ((6 : ℕ) : ZMod 7) = 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(8) = 1: 8 ≡ 1 (mod 7). 3 ∤ 1 ⟹ 7 ∉ M₃(8) (исключения нет). -/
theorem ord_7_8 : orderOf ((8 : ℕ) : ZMod 7) = 1 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 1)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  omega

/-- ord_7(9) = 3: 9 ≡ 2 (mod 7). -/
theorem ord_7_9 : orderOf ((9 : ℕ) : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(10) = 6: 10 ≡ 3 (mod 7). -/
theorem ord_7_10 : orderOf ((10 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(11) = 3: 11 ≡ 4 (mod 7). -/
theorem ord_7_11 : orderOf ((11 : ℕ) : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_7(12) = 6: 12 ≡ 5 (mod 7). -/
theorem ord_7_12 : orderOf ((12 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_13(10) = 6: 10 ≡ −3, (−3)³ = −27 ≡ −1 (mod 13). -/
theorem ord_13_10 : orderOf ((10 : ℕ) : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_13(2) = 12: 2⁶ = 64 ≡ −1 (mod 13). -/
theorem ord_13_2 : orderOf ((2 : ℕ) : ZMod 13) = 12 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 12)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_13(4) = 6: 4³ = 64 ≡ −1 (mod 13). -/
theorem ord_13_4 : orderOf ((4 : ℕ) : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_19(10) = 18. -/
theorem ord_19_10 : orderOf ((10 : ℕ) : ZMod 19) = 18 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_19(2) = 18: 2⁹ = 512 ≡ −1 (mod 19). -/
theorem ord_19_2 : orderOf ((2 : ℕ) : ZMod 19) = 18 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 18)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_19(4) = 9: 4³ = 64 ≡ 7, 4⁹ ≡ 1. -/
theorem ord_19_4 : orderOf ((4 : ℕ) : ZMod 19) = 9 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 9)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_21(10) = 6 (составное N = 21 = 3·7; 10³ = 1000 ≡ 13, 10⁶ ≡ 1). -/
theorem ord_21_10 : orderOf ((10 : ℕ) : ZMod 21) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_21(2) = 6: 2⁶ = 64 ≡ 1 (mod 21), 2³ = 8 ≠ 1. -/
theorem ord_21_2 : orderOf ((2 : ℕ) : ZMod 21) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_21(4) = 3: 4³ = 64 ≡ 1 (mod 21). -/
theorem ord_21_4 : orderOf ((4 : ℕ) : ZMod 21) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_31(10) = 15: 10⁵ = 100000 ≡ 25, 25³ = 15625 ≡ 1 (mod 31). -/
theorem ord_31_10 : orderOf ((10 : ℕ) : ZMod 31) = 15 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 15)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_37(10) = 3: 10³ = 1000 = 27·37 + 1 ≡ 1, 10, 100 ≠ 1. -/
theorem ord_37_10 : orderOf ((10 : ℕ) : ZMod 37) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

/-- ord_39(10) = 6: 10³ = 1000 ≡ 25 (mod 39), 10⁶ ≡ 1. -/
theorem ord_39_10 : orderOf ((10 : ℕ) : ZMod 39) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

-- ============================================================
-- §8. ВИТРИНЫ N = 7 (ИСКЛЮЧЕНИЕ): 7 ∈ M₃(b) ⟺ b ≡ 2,3,4,5 (mod 7)
-- ============================================================

theorem InM3_7_2 : InM3 7 2 := by
  unfold InM3
  rw [ord_7_2]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

theorem InM3_7_3 : InM3 7 3 := by
  unfold InM3
  rw [ord_7_3]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

theorem InM3_7_4 : InM3 7 4 := by
  unfold InM3
  rw [ord_7_4]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

theorem InM3_7_5 : InM3 7 5 := by
  unfold InM3
  rw [ord_7_5]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

theorem InM3_7_9 : InM3 7 9 := by
  unfold InM3
  rw [ord_7_9]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

theorem InM3_7_10 : InM3 7 10 := by
  unfold InM3
  rw [ord_7_10]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

theorem InM3_7_11 : InM3 7 11 := by
  unfold InM3
  rw [ord_7_11]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

theorem InM3_7_12 : InM3 7 12 := by
  unfold InM3
  rw [ord_7_12]
  refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩

/-- Базы 6 и 8 не дают исключения: 3 ∤ ord_7(6) = 2, 3 ∤ ord_7(8) = 1. -/
theorem not_InM3_7_6 : ¬ InM3 7 6 := by
  unfold InM3
  rintro ⟨-, -, h3, -⟩
  rw [ord_7_6] at h3
  exact absurd h3 (by norm_num)

theorem not_InM3_7_8 : ¬ InM3 7 8 := by
  unfold InM3
  rintro ⟨-, -, h3, -⟩
  rw [ord_7_8] at h3
  exact absurd h3 (by norm_num)

/-- ВИТРИНА-ИСКЛЮЧЕНИЕ (все 8 случаев реестра, b mod 7 ∈ {2,3,4,5}):
m₃(3) = 2 ≠ 1 для N = 7 в базах 2, 3, 4, 5, 9, 10, 11, 12. -/
theorem m3base_7_2 : m3base 7 2 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_2]
  norm_num [m3]

theorem m3base_7_3 : m3base 7 3 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_3]
  norm_num [m3]

theorem m3base_7_4 : m3base 7 4 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_4]
  norm_num [m3]

theorem m3base_7_5 : m3base 7 5 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_5]
  norm_num [m3]

theorem m3base_7_9 : m3base 7 9 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_9]
  norm_num [m3]

theorem m3base_7_10 : m3base 7 10 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_10]
  norm_num [m3]

theorem m3base_7_11 : m3base 7 11 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_11]
  norm_num [m3]

theorem m3base_7_12 : m3base 7 12 3 = 2 := by
  unfold m3base m3u
  rw [ord_7_12]
  norm_num [m3]

/-- Сводка исключения: m₃(3) = 2 во всех восьми базах b = 2,3,4,5,9,10,11,12. -/
theorem exception_seven_all_bases :
    m3base 7 2 3 = 2 ∧ m3base 7 3 3 = 2 ∧ m3base 7 4 3 = 2 ∧ m3base 7 5 3 = 2 ∧
    m3base 7 9 3 = 2 ∧ m3base 7 10 3 = 2 ∧ m3base 7 11 3 = 2 ∧ m3base 7 12 3 = 2 :=
  ⟨m3base_7_2, m3base_7_3, m3base_7_4, m3base_7_5,
   m3base_7_9, m3base_7_10, m3base_7_11, m3base_7_12⟩

-- ============================================================
-- §9. ВИТРИНЫ ВЫБОРКИ (малые N из питон-данных): m₃(3) = 1
-- ============================================================

/-- Значения u для витрин (из таблицы MIDY_M3.md). -/
theorem m3u_7_10 : m3u 7 10 = 2 := by
  unfold m3u
  rw [ord_7_10]
  norm_num

theorem m3u_13_10 : m3u 13 10 = 9 := by
  unfold m3u
  rw [ord_13_10]
  norm_num

theorem m3u_21_10 : m3u 21 10 = 16 := by
  unfold m3u
  rw [ord_21_10]
  norm_num

-- --- основание 10: N = 13, 19, 21, 31, 37, 39 ---

theorem m3base_13_10 : m3base 13 10 3 = 1 := by
  unfold m3base m3u
  rw [ord_13_10]
  norm_num [m3]

theorem m3base_19_10 : m3base 19 10 3 = 1 := by
  unfold m3base m3u
  rw [ord_19_10]
  norm_num [m3]

theorem m3base_21_10 : m3base 21 10 3 = 1 := by
  unfold m3base m3u
  rw [ord_21_10]
  norm_num [m3]

theorem m3base_31_10 : m3base 31 10 3 = 1 := by
  unfold m3base m3u
  rw [ord_31_10]
  norm_num [m3]

theorem m3base_37_10 : m3base 37 10 3 = 1 := by
  unfold m3base m3u
  rw [ord_37_10]
  norm_num [m3]

theorem m3base_39_10 : m3base 39 10 3 = 1 := by
  unfold m3base m3u
  rw [ord_39_10]
  norm_num [m3]

-- --- основание 2: N = 13, 19, 21 ---

theorem m3base_13_2 : m3base 13 2 3 = 1 := by
  unfold m3base m3u
  rw [ord_13_2]
  norm_num [m3]

theorem m3base_19_2 : m3base 19 2 3 = 1 := by
  unfold m3base m3u
  rw [ord_19_2]
  norm_num [m3]

theorem m3base_21_2 : m3base 21 2 3 = 1 := by
  unfold m3base m3u
  rw [ord_21_2]
  norm_num [m3]

-- --- основание 4: N = 13, 19, 21 ---

theorem m3base_13_4 : m3base 13 4 3 = 1 := by
  unfold m3base m3u
  rw [ord_13_4]
  norm_num [m3]

theorem m3base_19_4 : m3base 19 4 3 = 1 := by
  unfold m3base m3u
  rw [ord_19_4]
  norm_num [m3]

theorem m3base_21_4 : m3base 21 4 3 = 1 := by
  unfold m3base m3u
  rw [ord_21_4]
  norm_num [m3]

/-- Сводка выборки: m₃(3) = 1 для малых N (основания 10, 2, 4). -/
theorem sample_not_exception :
    m3base 13 10 3 = 1 ∧ m3base 19 10 3 = 1 ∧ m3base 21 10 3 = 1 ∧
    m3base 31 10 3 = 1 ∧ m3base 37 10 3 = 1 ∧ m3base 39 10 3 = 1 ∧
    m3base 13 2 3 = 1 ∧ m3base 19 2 3 = 1 ∧ m3base 21 2 3 = 1 ∧
    m3base 13 4 3 = 1 ∧ m3base 19 4 3 = 1 ∧ m3base 21 4 3 = 1 :=
  ⟨m3base_13_10, m3base_19_10, m3base_21_10, m3base_31_10, m3base_37_10,
   m3base_39_10, m3base_13_2, m3base_19_2, m3base_21_2, m3base_13_4,
   m3base_19_4, m3base_21_4⟩

/-- Витрина через ОБЩИЙ критерий §4: N = 13, u = 9 (= 10² mod 13) ⟹ m₃(3) = 1. -/
theorem m3_13_9 : m3 13 3 9 = 1 :=
  (m3_three_eq_one_iff 13 9 (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Исключение через ОБЩУЮ теорему §5: N = 7, u = 2 ⟹ m₃(3) = 2 ≠ 1. -/
theorem m3_7_2 : m3 7 3 2 ≠ 1 :=
  (m3_three_ne_one_iff_seven 7 2 (by norm_num) (by norm_num) (by norm_num)).mpr rfl

-- ============================================================
-- §10. БЛОЧНЫЕ ВИТРИНЫ (непосредственная арифметика блоков)
-- Период x/N в базе b записан 3m цифрами: A = x·(b^{3m}−1)/N;
-- blockSum разрезает A на три m-значных блока и складывает их.
-- ============================================================

/-- Период 3/7 в базе 10: A = 3·(10⁶−1)/7 = 428571 (0.428571 428571…). -/
theorem period_3_7 : 428571 = 3 * (10 ^ 6 - 1) / 7 := by norm_num

/-- Период 1/7 в базе 10: A = 142857 (0.142857 142857…). -/
theorem period_1_7 : 142857 = (10 ^ 6 - 1) / 7 := by norm_num

/-- Период 3/13 в базе 10: A = 3·(10⁶−1)/13 = 230769 (0.230769…). -/
theorem period_3_13 : 230769 = 3 * (10 ^ 6 - 1) / 13 := by norm_num

/-- ⭐ ИСКЛЮЧЕНИЕ В БЛОКАХ: 3/7 = 0.(428571), блоки по m = 2 цифры:
42 + 85 + 71 = 198 = 2·99 = 2·(10²−1), т.е. m₃(3) = 2 (а не 1). -/
theorem block_3_7 : blockSum 10 2 428571 = 2 * (10 ^ 2 - 1) := by
  norm_num [blockSum]

/-- Для сравнения 1/7: 14 + 28 + 57 = 99 = 1·99 (m₃(1) = 1). -/
theorem block_1_7 : blockSum 10 2 142857 = 10 ^ 2 - 1 := by
  norm_num [blockSum]

/-- 2/7: 28 + 57 + 14 = 99 (m₃(2) = 1). -/
theorem block_2_7 : blockSum 10 2 285714 = 10 ^ 2 - 1 := by
  norm_num [blockSum]

/-- 3/7 в базе 2 (m = 1): 3/7 = 0.(011)₂, блоки 0 + 1 + 1 = 2 = 2·(2−1). -/
theorem block_3_7_base2 : blockSum 2 1 3 = 2 * (2 ^ 1 - 1) := by
  norm_num [blockSum]

/-- N = 13 (не исключение): 1/13 = 0.(076923), блоки 07 + 69 + 23 = 99. -/
theorem block_1_13 : blockSum 10 2 76923 = 10 ^ 2 - 1 := by
  norm_num [blockSum]

/-- N = 13: 3/13 = 0.(230769), блоки 23 + 07 + 69 = 99 = 1·99 (m₃(3) = 1). -/
theorem block_3_13 : blockSum 10 2 230769 = 10 ^ 2 - 1 := by
  norm_num [blockSum]

/-- Дробные витрины (точные равенства в ℚ): 1/7 = 142857/999999,
3/7 = 428571/999999. -/
theorem frac_1_7 : (1 : ℚ) / 7 = 142857 / 999999 := by norm_num

theorem frac_3_7 : (3 : ℚ) / 7 = 428571 / 999999 := by norm_num

end Midy3
