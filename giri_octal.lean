import giri_freq

/-!
# giri_octal.lean — OCTAL-EXT: десятично-восьмеричное расширение GIRI-FREQ
(Girstmair, «On the decimal and octal digits of 1/p», arXiv:2510.07873v4, Th.1–Th.3;
mathlib @5aedf732; namespace `GiriOctal`; 0 sorry/axiom/admit; rc = 0)

## Что здесь формализовано (структурный скелет Th.1–Th.3 без чисел классов)

Импорт: `giri_freq` (наш файл; переиспользуются `chi/inI/IC/zcount/qcount/acount/`
`ncount/delta/gamma` и все теоремы §2–§4 статьи arXiv:2606.04512).

### §1–§2. Десятичная (b = 10) и восьмеричная (b = 8) сетки: специализации отражения

Отражение r ↦ p−r действует на интервалах I_k = (kp/b, (k+1)p/b) по закону
I_k ↦ I_{b−1−k} (это УЖЕ доказано в `giri_freq.inI_compl` для произвольной базы b).
Здесь перенесены следствия для b = 10 (9−k) и b = 8 (7−k) — ровно те индексы,
которые фигурируют в Th.1/Th.3 статьи (n_{9−k} = n_k − δ_k, n_{7−k} = n_k − δ_k):

* `IC_ten_compl`, `zcount_ten_compl`, `qcount_ten_compl_three`,
  `acount_ten_compl_three` (= биекция Q ∩ I_k ↔ N ∩ I_{9−k});
* `delta_ten_compl_three` (δ_{10,9−k} = −δ_{10,k}), `delta_ten_compl_one` (p ≡ 1 mod 4);
* `ncount_ten_compl_three` / `ncount_ten_compl_one` — структурные формы Th.1;
* восьмеричные аналоги `*_eight_*`: δ_{8,7−k} = −δ_{8,k}, n_{8,7−k} = n_{8,k} − δ_{8,k}.

### §3. Σδ = 0 для b = 10 и b = 8 (структурно, через отражение)

`sum_delta_ten_zero`, `sum_delta_eight_zero`: Σ_{k<b} δ_{b,k} = 0 при p ≡ 3 (mod 4) —
НОВОЕ доказательство (парная переиндексация k ↔ b−1−k), не требующее условия p ∤ b
(ср. общий `giri_freq.sum_delta_zero`, которому нужен входной γ-аппарат и p ∤ b).

### §4. Форма Лежандра (⌊·⌋): z_k и формула статьи для n_k

* `zcount_eq_floor`: z_{b,k} = ⌊(k+1)p/b⌋ − ⌊kp/b⌋ при k+1 < b (общая база);
* `zcount_last`: z_{b,b−1} = p−1−⌊(b−1)p/b⌋;
* `two_mul_ncount_ten/eight`: 2·n_{b,k} = (⌊(k+1)p/b⌋−⌊kp/b⌋) + δ_{b,k} в ℚ —
  в точности форма Th.1/Th.3 статьи (для b = 10, 8; k+1 < b).

### §5. Лемма о цифровом интервале и разбиение

* `inI_iff_div`: r ∈ I_k ⟺ ⌊b·r/p⌋ = k (для 1 ≤ r ≤ p−1, p ∤ b);
* `sum_zcount_eq`: Σ_{k<b} z_{b,k} = p−1 (интервалы заметают [1,p−1]);
* `two_mul_sum_qcount`: 2·Σ_{k<b} n_{b,k} = p−1 (из (4) + Σδ = 0) — это тождество
  Σ_{k} n_k = T = (p−1)/2, на котором стоит Satz 11 / MT Cor.2.

### §6. ДВЕ СЕТКИ: {kp/8} и {kp/10} через общее измельчение {kp/40}

`zcount_refine` (общая теорема): сетка {kp/b} — измельчение {kp/(b·d)}:
z_{b,k} = Σ_{t<d} z_{b·d, k·d+t} (при k+1 < b).
Следствия: `zcount_eight_refine` (8 → 40, d = 5) и `zcount_ten_refine` (10 → 40, d = 4):
обе «цифровые» сетки — грани общей сетки {kp/40}.

### §7. def-ЦЕЛИ класс-числовых ветвей Th.1/Th.2/Th.3 (числа классов не формализованы)

По образцу `param_final` («геометрические» def-цели) — ТОЧНЫЕ формулы статьи,
входящие ПОКА параметрами h₁, h₂ : ℚ (в приложениях h₁ = h(−p), h₂ = h(−5p) для
Th.1/Th.2 и h₂ = h(−2p) = h(−8p) для Th.3):

* `th1_delta_goal_3mod8`, `th1_delta_goal_7mod8` (Th.1: ord_p(10) = (p−1)/2);
* `th2_delta_goal_3mod8`, `th2_delta_goal_7mod8` (Th.2: 10 первообразный корень);
* `th3_delta_goal` (Th.3: ord_p(8) = (p−1)/2 ⇒ p ≡ 7 mod 8);
+ ЗАКРЫТЫЕ следствия (чистая линейная алгебра от целей):
`sum9_th1_3mod8` / `sum9_th1_7mod8`: Σ_{k<5}(9−2k)δ_k = 9h₁;
`sum11_th2_3mod8` / `sum11_th2_7mod8`: Σ_{k<5}(9−2k)δ_k = 11h₁;
`sum7_th3`: Σ_{k<4}(7−2k)δ_k = 7h₁;
`th3_consequences`: 4(n₁−n₆) = h₂ ∧ n₀+n₁−n₆−n₇ = h₁ (следствие статьи, Th.3) —
доказано из НАШЕЙ структурной теоремы n_{7−k} = n_k − δ_k и δ-профиля.

### §8. МОСТ К ПОЛУПЕРИОДНОМУ АППАРАТУ (wsh/witness_sumhalf)

Чистая алгебра: если n_{b−1−k} = n_k − δ_k, δ_{b−1−k} = −δ_k и Σ_k n_k = T, то
2·Σ_k k·n_k = (b−1)·T − Σ_{k<b/2}(b−1−2k)δ_k.  Это ровно тот механизм, который
превращает класс-числовой δ-профиль в формулу Сатца 11 для суммы цифр полупериода
(`witness_sumhalf`: S = (b−1)(T−h₋)/2 при p ≡ 3 mod 4). Здесь:
* `bridge_ten` (b = 10, T, S — абстрактные), `bridge_eight` (b = 8);
* `sum_ncount_ten` / `sum_ncount_eight`: Σ_{k<b} n_{b,k} = (p−1)/2 (БЕЗУСЛОВНО);
* `two_mul_sum_ncount_ten` / `two_mul_sum_ncount_eight` — БЕЗУСЛОВНЫЕ версии моста;
* `two_mul_sum_ncount_ten_of_goal3` — из def-цели Th.1 (ветвь 3 mod 8) получаем
  2·S = 9T − 9h₁ (S = Σ k·n_k — «цифровая» сумма полупериода, T = (p−1)/2).

## Численная верификация (перед Lean, python)

* `ath/research/girstmair_octal_check.py` (существующий скрипт, N = 2·10⁴:
  Th.1 — 438 простых, Th.2 — 434, Th.3 — 246; 0 расхождений) — независимые числа
  классов перебором приведённых форм + контрольные сверки по формуле Дирихле.
* Дополнительный независимый прогон (наш): h(D) по формуле Дирихле с символом
  Кронекера, энумерация интервалов напрямую:
  - Th.1 (обе ветви p mod 8) — 41 простое p < 1200: δ-профили, z-⌊·⌋-форма,
    отражение, Σ(9−2k)δ = 9h₁ — 0 расхождений;
  - Th.2 — 37 простых: δ-профили, позиции (нечётные ↔ Q, чётные ↔ N),
    n_k* = n_{9−k}, Σ(9−2k)δ = 11h₁ — 0 расхождений;
  - Th.3 — 22 простых: δ-профиль, Σ(7−2k)δ = 7h₁ — 0 расхождений;
  - общая полоса p < 3000: z-⌊·⌋-форма, отражение (δ_{b−1−k} = −δ_k,
    n_{b−1−k} = n_k − δ_k), измельчение сеток 8→40 и 10→40, мосты — 0 расхождений.

## План конвейера h(−5p) / h(−2p) (что осталось для БЕЗУСЛОВНЫХ def-целей)

1. Поле K_{5p} = ℚ(√−5p) (p ≡ 3 mod 4 ⟹ дискриминант −5p фундаментален, ≡ 1 mod 4);
   K_{2p} = ℚ(√−2p), дискриминант −8p. По образцу `ParamGround.KP` (ℚ(√−p)) —
   квадратичное поле через 2·ω−1, ω² = ω − c; `NumberField.classNumber`.
2. Явные формулы классов для вещественных квадратичных полей-мишеней и
   интервальные суммы Лежандра Берндта [Berndt76, Th. 7.1/8.1] — НЕ формализованы;
   именно они дают h(−p), h(−5p), h(−2p) в δ-профили §7 (ср. [Was82], [Hasse52]).
3. После (1)+(2): инстанцировать §7 при h₁ = (classNumber K_p : ℚ), h₂ = ... и
   получить безусловные Th.1–Th.3; затем §8 даст суммы цифр полупериода
   (стыковка с `WitnessSumHalf`/`wsh_sum_complement`).

Компиляция (cwd = ath/lean; olean giri_freq уже собран):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . giri_octal.lean
-/

noncomputable section

open scoped BigOperators

namespace GiriOctal

open GiriFreq

set_option linter.style.haveILetI false

-- ============================================================
-- §0. ПРОСТЫЕ p ∤ 10 / 8 / 40 ПРИ p ≡ 3 (mod 4)
-- ============================================================

/-- p ∤ 10 для простого p ≡ 3 (mod 4). -/
lemma prime_not_dvd_ten (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    ¬ p ∣ 10 := by
  intro hd
  have hd' : p ∣ 2 * 5 := by simpa using hd
  rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hd' with h | h
  · have hp : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num)).mp h
    exact hp2 hp
  · have hp : p = 5 :=
      (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num)).mp h
    rw [hp] at hp4
    norm_num at hp4

/-- p ∤ 8 для простого p ≠ 2. -/
lemma prime_not_dvd_eight (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ¬ p ∣ 8 := by
  intro hd
  have hd' : p ∣ 2 ^ 3 := by simpa using hd
  have h2 : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow (Fact.out : p.Prime) hd'
  have hp : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num)).mp h2
  exact hp2 hp

/-- p ∤ 40 для простого p ≡ 3 (mod 4) (p ≠ 2, p ≠ 5). -/
lemma prime_not_dvd_forty (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    ¬ p ∣ 40 := by
  intro hd
  have hd' : p ∣ 8 * 5 := by simpa using hd
  rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hd' with h | h
  · exact prime_not_dvd_eight p hp2 h
  · have hp : p = 5 :=
      (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num)).mp h
    rw [hp] at hp4
    norm_num at hp4

-- ============================================================
-- §1. БАЗА 10: ДЕСЯТИЧНАЯ СЕТКА {kp/10} — ОТРАЖЕНИЕ r ↦ p−r
-- ============================================================

/-- Отражение 10-интервалов: I_k ↦ I_{9−k}: r ∈ I_k ⟺ p−r ∈ I_{9−k}. -/
theorem inI_ten_compl (p : ℕ) [Fact p.Prime] {k r : ℕ} (hk : k ≤ 9) (hr : r ≤ p) :
    inI p 10 (9 - k) (p - r) ↔ inI p 10 k r := by
  have h := inI_compl p 10 k r (by norm_num) (by omega) hr
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- Отражение множеств точек: (IC_k).image (p−·) = IC_{9−k}. -/
theorem IC_ten_compl (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ 9) :
    (IC p 10 k).image (fun r => p - r) = IC p 10 (9 - k) := by
  have h := IC_compl p 10 k (by norm_num) (by omega)
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- z_{10,9−k} = z_{10,k}: отражение сохраняет число целых точек. -/
theorem zcount_ten_compl (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ 9) :
    zcount p 10 (9 - k) = zcount p 10 k := by
  have h := zcount_compl p 10 k (by norm_num) (by omega)
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- Q ∩ I_{9−k} ↔ N ∩ I_k: q_{10,9−k} = a_{10,k} при p ≡ 3 (mod 4). -/
theorem qcount_ten_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 9) : qcount p 10 (9 - k) = acount p 10 k := by
  have h := count_filter_compl_three p 10 k hp2 (by norm_num) (by omega) hp4 (1 : ℤ)
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- N ∩ I_{9−k} ↔ Q ∩ I_k: a_{10,9−k} = q_{10,k} при p ≡ 3 (mod 4). -/
theorem acount_ten_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 9) : acount p 10 (9 - k) = qcount p 10 k := by
  have h := count_filter_compl_three p 10 k hp2 (by norm_num) (by omega) hp4 (-1 : ℤ)
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- δ_{10,9−k} = −δ_{10,k} (p ≡ 3 mod 4). -/
theorem delta_ten_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 9) : delta p 10 (9 - k) = -delta p 10 k := by
  have h := delta_compl_three p 10 k hp2 (by norm_num) (by omega) hp4
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- δ_{10,9−k} = δ_{10,k} (p ≡ 1 mod 4). -/
theorem delta_ten_compl_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 1)
    {k : ℕ} (hk : k ≤ 9) : delta p 10 (9 - k) = delta p 10 k := by
  have h := delta_compl_one p 10 k hp2 (by norm_num) (by omega) hp4
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- **(Th.1, структурная часть)** n_{10,9−k} = n_{10,k} − δ_{10,k} при p ≡ 3 (mod 4). -/
theorem ncount_ten_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 9) :
    (ncount p 10 (9 - k) : ℤ) = (ncount p 10 k : ℤ) - delta p 10 k := by
  have h := ncount_compl_three p 10 k hp2 (by norm_num) (by omega) hp4
  rwa [show 10 - 1 - k = 9 - k by omega] at h

/-- n_{10,9−k} = n_{10,k} при p ≡ 1 (mod 4). -/
theorem ncount_ten_compl_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 1)
    {k : ℕ} (hk : k ≤ 9) : ncount p 10 (9 - k) = ncount p 10 k := by
  have h := ncount_compl_one p 10 k hp2 (by norm_num) (by omega) hp4
  rwa [show 10 - 1 - k = 9 - k by omega] at h

-- ============================================================
-- §2. БАЗА 8: ВОСЬМЕРИЧНАЯ СЕТКА {kp/8} — ОТРАЖЕНИЕ r ↦ p−r
-- ============================================================

/-- Отражение 8-интервалов: I_k ↦ I_{7−k}. -/
theorem inI_eight_compl (p : ℕ) [Fact p.Prime] {k r : ℕ} (hk : k ≤ 7) (hr : r ≤ p) :
    inI p 8 (7 - k) (p - r) ↔ inI p 8 k r := by
  have h := inI_compl p 8 k r (by norm_num) (by omega) hr
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- Отражение множеств точек: (IC_k).image (p−·) = IC_{7−k}. -/
theorem IC_eight_compl (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ 7) :
    (IC p 8 k).image (fun r => p - r) = IC p 8 (7 - k) := by
  have h := IC_compl p 8 k (by norm_num) (by omega)
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- z_{8,7−k} = z_{8,k}. -/
theorem zcount_eight_compl (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ 7) :
    zcount p 8 (7 - k) = zcount p 8 k := by
  have h := zcount_compl p 8 k (by norm_num) (by omega)
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- q_{8,7−k} = a_{8,k} при p ≡ 3 (mod 4). -/
theorem qcount_eight_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 7) : qcount p 8 (7 - k) = acount p 8 k := by
  have h := count_filter_compl_three p 8 k hp2 (by norm_num) (by omega) hp4 (1 : ℤ)
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- a_{8,7−k} = q_{8,k} при p ≡ 3 (mod 4). -/
theorem acount_eight_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 7) : acount p 8 (7 - k) = qcount p 8 k := by
  have h := count_filter_compl_three p 8 k hp2 (by norm_num) (by omega) hp4 (-1 : ℤ)
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- δ_{8,7−k} = −δ_{8,k} (p ≡ 3 mod 4). -/
theorem delta_eight_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 7) : delta p 8 (7 - k) = -delta p 8 k := by
  have h := delta_compl_three p 8 k hp2 (by norm_num) (by omega) hp4
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- δ_{8,7−k} = δ_{8,k} (p ≡ 1 mod 4). -/
theorem delta_eight_compl_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 1)
    {k : ℕ} (hk : k ≤ 7) : delta p 8 (7 - k) = delta p 8 k := by
  have h := delta_compl_one p 8 k hp2 (by norm_num) (by omega) hp4
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- **(Th.3, структурная часть)** n_{8,7−k} = n_{8,k} − δ_{8,k} при p ≡ 3 (mod 4). -/
theorem ncount_eight_compl_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k ≤ 7) :
    (ncount p 8 (7 - k) : ℤ) = (ncount p 8 k : ℤ) - delta p 8 k := by
  have h := ncount_compl_three p 8 k hp2 (by norm_num) (by omega) hp4
  rwa [show 8 - 1 - k = 7 - k by omega] at h

/-- n_{8,7−k} = n_{8,k} при p ≡ 1 (mod 4). -/
theorem ncount_eight_compl_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 1)
    {k : ℕ} (hk : k ≤ 7) : ncount p 8 (7 - k) = ncount p 8 k := by
  have h := ncount_compl_one p 8 k hp2 (by norm_num) (by omega) hp4
  rwa [show 8 - 1 - k = 7 - k by omega] at h

-- ============================================================
-- §3. Σδ = 0 ДЛЯ b = 10 И b = 8 (СТРУКТУРНО, ЧЕРЕЗ ОТРАЖЕНИЕ)
-- ============================================================

/-- Σ_{k<10} δ_{10,k} = 0 при p ≡ 3 (mod 4) (парная переиндексация k ↔ 9−k;
не требует p ∤ 10, ср. общий `sum_delta_zero`). -/
theorem sum_delta_ten_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    ∑ k ∈ Finset.range 10, delta p 10 k = 0 := by
  have hpair : ∀ k, k < 5 → delta p 10 (9 - k) = -delta p 10 k := by
    intro k hk
    exact delta_ten_compl_three p hp2 hp4 (by omega)
  have hsplit : ∑ k ∈ Finset.range 10, delta p 10 k
      = (∑ k ∈ Finset.range 5, delta p 10 k)
        + ∑ k ∈ Finset.range 5, delta p 10 (5 + k) := by
    rw [show (10 : ℕ) = 5 + 5 by norm_num, Finset.sum_range_add]
  have hsecond : ∑ k ∈ Finset.range 5, delta p 10 (5 + k)
      = -∑ k ∈ Finset.range 5, delta p 10 k := by
    have hstep : ∀ k < 5, delta p 10 (5 + k) = -delta p 10 (4 - k) := by
      intro k hk
      have h := hpair (4 - k) (by omega)
      rwa [show 9 - (4 - k) = 5 + k by omega] at h
    calc ∑ k ∈ Finset.range 5, delta p 10 (5 + k)
        = ∑ k ∈ Finset.range 5, -delta p 10 (4 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hstep k (Finset.mem_range.mp hk)
      _ = -∑ k ∈ Finset.range 5, delta p 10 (4 - k) :=
          Finset.sum_neg_distrib (f := fun k => delta p 10 (4 - k))
      _ = -∑ j ∈ Finset.range 5, delta p 10 j := by
          congr 1
          exact Finset.sum_range_reflect (fun j => delta p 10 j) 5
  rw [hsplit, hsecond]
  ring

/-- Σ_{k<8} δ_{8,k} = 0 при p ≡ 3 (mod 4) (парная переиндексация k ↔ 7−k). -/
theorem sum_delta_eight_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    ∑ k ∈ Finset.range 8, delta p 8 k = 0 := by
  have hpair : ∀ k, k < 4 → delta p 8 (7 - k) = -delta p 8 k := by
    intro k hk
    exact delta_eight_compl_three p hp2 hp4 (by omega)
  have hsplit : ∑ k ∈ Finset.range 8, delta p 8 k
      = (∑ k ∈ Finset.range 4, delta p 8 k)
        + ∑ k ∈ Finset.range 4, delta p 8 (4 + k) := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, Finset.sum_range_add]
  have hsecond : ∑ k ∈ Finset.range 4, delta p 8 (4 + k)
      = -∑ k ∈ Finset.range 4, delta p 8 k := by
    have hstep : ∀ k < 4, delta p 8 (4 + k) = -delta p 8 (3 - k) := by
      intro k hk
      have h := hpair (3 - k) (by omega)
      rwa [show 7 - (3 - k) = 4 + k by omega] at h
    calc ∑ k ∈ Finset.range 4, delta p 8 (4 + k)
        = ∑ k ∈ Finset.range 4, -delta p 8 (3 - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact hstep k (Finset.mem_range.mp hk)
      _ = -∑ k ∈ Finset.range 4, delta p 8 (3 - k) :=
          Finset.sum_neg_distrib (f := fun k => delta p 8 (3 - k))
      _ = -∑ j ∈ Finset.range 4, delta p 8 j := by
          congr 1
          exact Finset.sum_range_reflect (fun j => delta p 8 j) 4
  rw [hsplit, hsecond]
  ring

-- ============================================================
-- §4. ФОРМА ПОЛА: z_k = ⌊(k+1)p/b⌋ − ⌊kp/b⌋ И 2n = (разность) + δ
-- ============================================================

/-- z_{b,k} = ⌊(k+1)p/b⌋ − ⌊kp/b⌋ при k+1 < b (общая база b, p ∤ b). -/
theorem zcount_eq_floor (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (hk : k + 1 < b) : zcount p b k = (k + 1) * p / b - k * p / b := by
  unfold zcount
  rw [IC_eq_Icc_of_lt p b k hb hpb hk, Nat.card_Icc, Nat.add_sub_add_right]

/-- z_{b,b−1} = p−1−⌊(b−1)p/b⌋ (последний интервал: правый конец p исключён). -/
theorem zcount_last (p b : ℕ) [Fact p.Prime] (hb : 0 < b) :
    zcount p b (b - 1) = p - 1 - (b - 1) * p / b := by
  have hk : b - 1 + 1 = b := by omega
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  unfold zcount
  rw [IC_eq_Icc_of_eq p b (b - 1) hb hk, Nat.card_Icc]
  rw [show p - 1 + 1 = p by omega, Nat.sub_sub]
  congr 1
  omega

/-- z_{10,k} = ⌊(k+1)p/10⌋ − ⌊kp/10⌋ (k+1 < 10). -/
theorem zcount_ten_eq_floor (p : ℕ) [Fact p.Prime] (hpb : ¬ p ∣ 10) {k : ℕ}
    (hk : k + 1 < 10) :
    zcount p 10 k = (k + 1) * p / 10 - k * p / 10 :=
  zcount_eq_floor p 10 k (by norm_num) hpb hk

/-- z_{8,k} = ⌊(k+1)p/8⌋ − ⌊kp/8⌋ (k+1 < 8). -/
theorem zcount_eight_eq_floor (p : ℕ) [Fact p.Prime] (hpb : ¬ p ∣ 8) {k : ℕ}
    (hk : k + 1 < 8) :
    zcount p 8 k = (k + 1) * p / 8 - k * p / 8 :=
  zcount_eq_floor p 8 k (by norm_num) hpb hk

/-- **Форма Th.1**: 2·n_{10,k} = (⌊(k+1)p/10⌋ − ⌊kp/10⌋) + δ_{10,k} (в ℚ). -/
theorem two_mul_ncount_ten (p : ℕ) [Fact p.Prime] (hpb : ¬ p ∣ 10) {k : ℕ}
    (hk : k + 1 < 10) :
    2 * (ncount p 10 k : ℚ)
      = (((k + 1) * p / 10 - k * p / 10 : ℕ) : ℚ) + (delta p 10 k : ℚ) := by
  have h := ncount_formula p 10 k
  have h' : (2 : ℚ) * (ncount p 10 k : ℚ)
      = (zcount p 10 k : ℚ) + (delta p 10 k : ℚ) := by
    exact_mod_cast h
  rw [zcount_ten_eq_floor p hpb hk] at h'
  exact h'

/-- **Форма Th.3**: 2·n_{8,k} = (⌊(k+1)p/8⌋ − ⌊kp/8⌋) + δ_{8,k} (в ℚ). -/
theorem two_mul_ncount_eight (p : ℕ) [Fact p.Prime] (hpb : ¬ p ∣ 8) {k : ℕ}
    (hk : k + 1 < 8) :
    2 * (ncount p 8 k : ℚ)
      = (((k + 1) * p / 8 - k * p / 8 : ℕ) : ℚ) + (delta p 8 k : ℚ) := by
  have h := ncount_formula p 8 k
  have h' : (2 : ℚ) * (ncount p 8 k : ℚ)
      = (zcount p 8 k : ℚ) + (delta p 8 k : ℚ) := by
    exact_mod_cast h
  rw [zcount_eight_eq_floor p hpb hk] at h'
  exact h'

-- ============================================================
-- §5. ЛЕММА О ЦИФРОВОМ ИНТЕРВАЛЕ И РАЗБИЕНИЕ [1, p−1]
-- ============================================================

/-- Ключевая лемма: для 1 ≤ r ≤ p−1 (p ∤ b) точка r лежит в I_k ⟺ k = ⌊b·r/p⌋. -/
lemma inI_iff_div (p b k : ℕ) [Fact p.Prime] (hpb : ¬ p ∣ b) {r : ℕ}
    (hr : r ∈ Finset.Icc 1 (p - 1)) : inI p b k r ↔ b * r / p = k := by
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  have hp1 : 0 < p := (Fact.out : p.Prime).pos
  have hrp : r < p := by omega
  constructor
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm
    · have hlt : b * r / p < k + 1 := (Nat.div_lt_iff_lt_mul hp1).mpr hhi
      omega
    · exact (Nat.le_div_iff_mul_le hp1).mpr (le_of_lt hlo)
  · intro hdiv
    have h1 : k * p ≤ b * r := (Nat.le_div_iff_mul_le hp1).mp (le_of_eq hdiv.symm)
    have h2 : b * r < (k + 1) * p :=
      (Nat.div_lt_iff_lt_mul hp1).mp (by rw [hdiv]; exact Nat.lt_succ_self k)
    have hne : b * r ≠ k * p := by
      intro heq
      have hd : p ∣ b * r := ⟨k, heq.trans (mul_comm k p)⟩
      have hcop : p.Coprime b := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpb
      have hpr : p ∣ r := (hcop.dvd_mul_left).mp hd
      have := Nat.le_of_dvd (by omega) hpr
      omega
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩

/-- Интервалы заметают [1,p−1]: Σ_{k<b} z_{b,k} = p−1 (p ∤ b). -/
theorem sum_zcount_eq (p b : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b) :
    ∑ k ∈ Finset.range b, zcount p b k = p - 1 := by
  have hp1 : 0 < p := (Fact.out : p.Prime).pos
  have hmap : (↑(Finset.Icc 1 (p - 1)) : Set ℕ).MapsTo (fun r => b * r / p)
      (Finset.range b) := by
    intro r hr
    have hr' : r ∈ Finset.Icc 1 (p - 1) := hr
    have hrp : r < p := by
      have := (Finset.mem_Icc.mp hr').2
      omega
    show b * r / p ∈ Finset.range b
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hp1]
    exact Nat.mul_lt_mul_of_pos_left hrp hb
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hfil : ∀ k, Finset.filter (fun r => inI p b k r) (Finset.Icc 1 (p - 1))
      = Finset.filter (fun r => b * r / p = k) (Finset.Icc 1 (p - 1)) := by
    intro k
    apply Finset.filter_congr
    intro r hr
    exact inI_iff_div p b k hpb hr
  have hz : ∑ k ∈ Finset.range b, zcount p b k
      = ∑ k ∈ Finset.range b,
          (Finset.filter (fun r => b * r / p = k) (Finset.Icc 1 (p - 1))).card := by
    apply Finset.sum_congr rfl
    intro k hk
    unfold zcount IC
    rw [hfil k]
  rw [hz, ← hcard]
  rw [Nat.card_Icc]
  omega

/-- 2·Σ_{k<b} n_{b,k} = p−1 (т.е. Σ n_k = (p−1)/2) — из (4) и Σδ = 0. -/
theorem two_mul_sum_qcount (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 0 < b)
    (hpb : ¬ p ∣ b) :
    2 * (∑ k ∈ Finset.range b, (qcount p b k : ℤ)) = ((p - 1 : ℕ) : ℤ) := by
  have hz : ∑ k ∈ Finset.range b, (zcount p b k : ℤ) = ((p - 1 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, sum_zcount_eq p b hb hpb]
  have hstep : ∀ k ∈ Finset.range b,
      2 * (qcount p b k : ℤ) = (zcount p b k : ℤ) + delta p b k := fun k _ =>
    ncount_formula p b k
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep]
  rw [Finset.sum_add_distrib, hz, sum_delta_zero p b hp2 hb hpb]
  ring

/-- Σ_{k<10} n_{10,k} = (p−1)/2 (p ≡ 3 mod 4). -/
theorem sum_ncount_ten (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    ∑ k ∈ Finset.range 10, (ncount p 10 k : ℤ) = (((p - 1) / 2 : ℕ) : ℤ) := by
  have h := two_mul_sum_qcount p 10 hp2 (by norm_num) (prime_not_dvd_ten p hp2 hp4)
  change ∑ k ∈ Finset.range 10, (qcount p 10 k : ℤ) = (((p - 1) / 2 : ℕ) : ℤ)
  have hodd : 2 * (((p - 1) / 2 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h2 | ⟨t, ht⟩
    · exact absurd h2 hp2
    · have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      have he : p - 1 = 2 * t := by omega
      rw [he, Nat.mul_div_cancel_left t (by norm_num : 0 < 2)]
      norm_num
  omega

/-- Σ_{k<8} n_{8,k} = (p−1)/2 (p ≡ 3 mod 4). -/
theorem sum_ncount_eight (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    ∑ k ∈ Finset.range 8, (ncount p 8 k : ℤ) = (((p - 1) / 2 : ℕ) : ℤ) := by
  have h := two_mul_sum_qcount p 8 hp2 (by norm_num) (prime_not_dvd_eight p hp2)
  change ∑ k ∈ Finset.range 8, (qcount p 8 k : ℤ) = (((p - 1) / 2 : ℕ) : ℤ)
  have hodd : 2 * (((p - 1) / 2 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h2 | ⟨t, ht⟩
    · exact absurd h2 hp2
    · have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      have he : p - 1 = 2 * t := by omega
      rw [he, Nat.mul_div_cancel_left t (by norm_num : 0 < 2)]
      norm_num
  omega

-- ============================================================
-- §6. ДВЕ СЕТКИ: {kp/8}, {kp/10} — ГРАНИ ОБЩЕЙ СЕТКИ {kp/40}
-- ============================================================

/-- Телескоп сумм-разностей в ℕ (f неубывающая пошагово):
Σ_{i<n} (f(i+1) − f i) = f n − f 0 (в ℤ-аддитивном случае это `Finset.sum_range_sub`,
но здесь значения — натуральные). -/
lemma sum_range_sub_step (f : ℕ → ℕ) (hstep : ∀ i, f i ≤ f (i + 1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  have hmono0 : ∀ n, f 0 ≤ f n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ m ihm => exact le_trans ihm (hstep m)
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : f 0 ≤ f n := hmono0 n
      have h2 : f n ≤ f (n + 1) := hstep n
      omega

/-- Измельчение сетки: {kp/b} — грани {kp/(b·d)}: z_{b,k} = Σ_{t<d} z_{b·d, k·d+t}
при k+1 < b (внутренние интервалы). -/
theorem zcount_refine (p b d k : ℕ) [Fact p.Prime] (hb : 0 < b) (hd : 0 < d)
    (hpb : ¬ p ∣ b * d) (hk : k + 1 < b) :
    zcount p b k = ∑ t ∈ Finset.range d, zcount p (b * d) (k * d + t) := by
  have hB : 0 < b * d := Nat.mul_pos hb hd
  have hpb' : ¬ p ∣ b := fun h => hpb (dvd_mul_of_dvd_left h d)
  have hstep : ∀ t ∈ Finset.range d,
      zcount p (b * d) (k * d + t)
        = ((k * d + t + 1) * p) / (b * d) - ((k * d + t) * p) / (b * d) := by
    intro t ht
    refine zcount_eq_floor p (b * d) (k * d + t) hB hpb ?_
    have ht' : t < d := Finset.mem_range.mp ht
    have h1 : (k * d + t) + 1 ≤ (k + 1) * d := by
      calc (k * d + t) + 1 = k * d + (t + 1) := by omega
        _ ≤ k * d + d := Nat.add_le_add_left (by omega) (k * d)
        _ = (k + 1) * d := by ring
    have h2 : (k + 1) * d < b * d := Nat.mul_lt_mul_of_pos_right hk hd
    omega
  have hdiv1 : ((k * d + d) * p) / (b * d) = (k + 1) * p / b := by
    rw [show k * d + d = d * (k + 1) by ring,
        show d * (k + 1) * p = d * ((k + 1) * p) by ring,
        show b * d = d * b by ring]
    exact Nat.mul_div_mul_left ((k + 1) * p) b hd
  have hdiv2 : ((k * d) * p) / (b * d) = k * p / b := by
    rw [show k * d = d * k by ring,
        show d * k * p = d * (k * p) by ring,
        show b * d = d * b by ring]
    exact Nat.mul_div_mul_left (k * p) b hd
  calc zcount p b k = (k + 1) * p / b - k * p / b :=
        zcount_eq_floor p b k hb hpb' hk
    _ = ((k * d + d) * p) / (b * d) - ((k * d) * p) / (b * d) := by
        rw [hdiv1, hdiv2]
    _ = ∑ t ∈ Finset.range d,
          (((k * d + (t + 1)) * p) / (b * d) - ((k * d + t) * p) / (b * d)) := by
        rw [sum_range_sub_step (fun t => ((k * d + t) * p) / (b * d))
          (fun t => by
            apply Nat.div_le_div_right
            apply Nat.mul_le_mul_right
            omega) d]
        simp
    _ = ∑ t ∈ Finset.range d, zcount p (b * d) (k * d + t) :=
        Finset.sum_congr rfl (fun t ht => (hstep t ht).symm)

/-- Сетка {kp/8} — грани сетки {kp/40} (d = 5): z_{8,k} = Σ_{t<5} z_{40,5k+t}. -/
theorem zcount_eight_refine (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k + 1 < 8) :
    zcount p 8 k = ∑ t ∈ Finset.range 5, zcount p 40 (k * 5 + t) := by
  have h40 : ¬ p ∣ 40 := prime_not_dvd_forty p hp2 hp4
  have hpb : ¬ p ∣ 8 * 5 := by simpa using h40
  simpa using zcount_refine p 8 5 k (by norm_num) (by norm_num) hpb hk

/-- Сетка {kp/10} — грани сетки {kp/40} (d = 4): z_{10,k} = Σ_{t<4} z_{40,4k+t}. -/
theorem zcount_ten_refine (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {k : ℕ} (hk : k + 1 < 10) :
    zcount p 10 k = ∑ t ∈ Finset.range 4, zcount p 40 (k * 4 + t) := by
  have h40 : ¬ p ∣ 40 := prime_not_dvd_forty p hp2 hp4
  have hpb : ¬ p ∣ 10 * 4 := by simpa using h40
  simpa using zcount_refine p 10 4 k (by norm_num) (by norm_num) hpb hk

-- ============================================================
-- §7. def-ЦЕЛИ КЛАСС-ЧИСЛОВЫХ ВЕТВЕЙ Th.1/Th.2/Th.3
-- ============================================================

/-- **def-ЦЕЛЬ (Th.1, ветвь p ≡ 3 mod 8).** h₁ = h(−p), h₂ = h(−5p):
δ₀ = 0, δ₁ = δ₄ = 3h₁/2 − h₂/4, δ₂ = −δ₁, δ₃ = 3h₁/2 + h₂/4.
Числовые входы — интервальные суммы Лежандра/числа классов ([Berndt76],
[Was82], [Hasse52]); план закрытия — в шапке файла. Условие: ord_p(10) = (p−1)/2. -/
def th1_delta_goal_3mod8 (p : ℕ) [Fact p.Prime] (h1 h2 : ℚ) : Prop :=
  p % 8 = 3 → orderOf (10 : ZMod p) = (p - 1) / 2 →
    (delta p 10 0 : ℚ) = 0 ∧
      (delta p 10 1 : ℚ) = 3 * h1 / 2 - h2 / 4 ∧
      (delta p 10 2 : ℚ) = -(3 * h1 / 2 - h2 / 4) ∧
      (delta p 10 3 : ℚ) = 3 * h1 / 2 + h2 / 4 ∧
      (delta p 10 4 : ℚ) = 3 * h1 / 2 - h2 / 4

/-- **def-ЦЕЛЬ (Th.1, ветвь p ≡ 7 mod 8).** h₁ = h(−p), h₂ = h(−5p):
δ₀ = h₁ − h₂/2, δ₁ = h₂/4, δ₂ = 3h₂/4, δ₃ = δ₄ = −h₂/4. -/
def th1_delta_goal_7mod8 (p : ℕ) [Fact p.Prime] (h1 h2 : ℚ) : Prop :=
  p % 8 = 7 → orderOf (10 : ZMod p) = (p - 1) / 2 →
    (delta p 10 0 : ℚ) = h1 - h2 / 2 ∧
      (delta p 10 1 : ℚ) = h2 / 4 ∧
      (delta p 10 2 : ℚ) = 3 * h2 / 4 ∧
      (delta p 10 3 : ℚ) = -(h2 / 4) ∧
      (delta p 10 4 : ℚ) = -(h2 / 4)

/-- **def-ЦЕЛЬ (Th.2, ветвь p ≡ 3 mod 8).** 10 — первообразный корень;
h₁ = h(−p), h₂ = h(−5p): δ₀ = h₁, δ₁ = −h₂/4, δ₂ = δ₃ = h₂/4, δ₄ = 2h₁ − h₂/4. -/
def th2_delta_goal_3mod8 (p : ℕ) [Fact p.Prime] (h1 h2 : ℚ) : Prop :=
  p % 8 = 3 → orderOf (10 : ZMod p) = p - 1 →
    (delta p 10 0 : ℚ) = h1 ∧
      (delta p 10 1 : ℚ) = -(h2 / 4) ∧
      (delta p 10 2 : ℚ) = h2 / 4 ∧
      (delta p 10 3 : ℚ) = h2 / 4 ∧
      (delta p 10 4 : ℚ) = 2 * h1 - h2 / 4

/-- **def-ЦЕЛЬ (Th.2, ветвь p ≡ 7 mod 8).** h₁ = h(−p), h₂ = h(−5p):
δ₀ = h₁ − h₂/2, δ₁ = h₁/2 + h₂/4, δ₂ = −h₁/2 + 3h₂/4, δ₃ = h₁/2 − h₂/4, δ₄ = −δ₁. -/
def th2_delta_goal_7mod8 (p : ℕ) [Fact p.Prime] (h1 h2 : ℚ) : Prop :=
  p % 8 = 7 → orderOf (10 : ZMod p) = p - 1 →
    (delta p 10 0 : ℚ) = h1 - h2 / 2 ∧
      (delta p 10 1 : ℚ) = h1 / 2 + h2 / 4 ∧
      (delta p 10 2 : ℚ) = -(h1 / 2) + 3 * h2 / 4 ∧
      (delta p 10 3 : ℚ) = h1 / 2 - h2 / 4 ∧
      (delta p 10 4 : ℚ) = -(h1 / 2 + h2 / 4)

/-- **def-ЦЕЛЬ (Th.3, восьмеричные).** h₁ = h(−p), h₂ = h(−2p) = h(−8p)
(ord_p(8) = (p−1)/2 ⟹ p ≡ 7 mod 8):
δ₀ = h₁ − h₂/4, δ₁ = δ₂ = h₂/4, δ₃ = −h₂/4. -/
def th3_delta_goal (p : ℕ) [Fact p.Prime] (h1 h2 : ℚ) : Prop :=
  p % 8 = 7 → orderOf (8 : ZMod p) = (p - 1) / 2 →
    (delta p 8 0 : ℚ) = h1 - h2 / 4 ∧
      (delta p 8 1 : ℚ) = h2 / 4 ∧
      (delta p 8 2 : ℚ) = h2 / 4 ∧
      (delta p 8 3 : ℚ) = -(h2 / 4)

-- ------ ЗАКРЫТЫЕ СЛЕДСТВИЯ ЦЕЛЕЙ (чистая алгебра) ------

/-- Из def-цели Th.1 (3 mod 8): Σ_{k<5}(9−2k)δ_k = 9h₁. -/
theorem sum9_th1_3mod8 (p : ℕ) [Fact p.Prime] {h1 h2 : ℚ}
    (hgoal : th1_delta_goal_3mod8 p h1 h2) (h8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    ∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ) = 9 * h1 := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := hgoal h8 hord
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [g0, g1, g2, g3, g4]
  ring

/-- Из def-цели Th.1 (7 mod 8): Σ_{k<5}(9−2k)δ_k = 9h₁. -/
theorem sum9_th1_7mod8 (p : ℕ) [Fact p.Prime] {h1 h2 : ℚ}
    (hgoal : th1_delta_goal_7mod8 p h1 h2) (h8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = (p - 1) / 2) :
    ∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ) = 9 * h1 := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := hgoal h8 hord
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [g0, g1, g2, g3, g4]
  ring

/-- Из def-цели Th.2 (3 mod 8): Σ_{k<5}(9−2k)δ_k = 11h₁. -/
theorem sum11_th2_3mod8 (p : ℕ) [Fact p.Prime] {h1 h2 : ℚ}
    (hgoal : th2_delta_goal_3mod8 p h1 h2) (h8 : p % 8 = 3)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    ∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ) = 11 * h1 := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := hgoal h8 hord
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [g0, g1, g2, g3, g4]
  ring

/-- Из def-цели Th.2 (7 mod 8): Σ_{k<5}(9−2k)δ_k = 11h₁. -/
theorem sum11_th2_7mod8 (p : ℕ) [Fact p.Prime] {h1 h2 : ℚ}
    (hgoal : th2_delta_goal_7mod8 p h1 h2) (h8 : p % 8 = 7)
    (hord : orderOf (10 : ZMod p) = p - 1) :
    ∑ k ∈ Finset.range 5, (9 - 2 * (k : ℚ)) * (delta p 10 k : ℚ) = 11 * h1 := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := hgoal h8 hord
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [g0, g1, g2, g3, g4]
  ring

/-- Из def-цели Th.3: Σ_{k<4}(7−2k)δ_k = 7h₁. -/
theorem sum7_th3 (p : ℕ) [Fact p.Prime] {h1 h2 : ℚ}
    (hgoal : th3_delta_goal p h1 h2) (h8 : p % 8 = 7)
    (hord : orderOf (8 : ZMod p) = (p - 1) / 2) :
    ∑ k ∈ Finset.range 4, (7 - 2 * (k : ℚ)) * (delta p 8 k : ℚ) = 7 * h1 := by
  obtain ⟨g0, g1, g2, g3⟩ := hgoal h8 hord
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [g0, g1, g2, g3]
  ring

/-- **Следствия Th.3 (статья)**: 4(n₁−n₆) = h₂ ∧ n₀+n₁−n₆−n₇ = h₁ —
доказано из НАШЕЙ структурной теоремы n_{7−k} = n_k − δ_k и δ-профиля цели. -/
theorem th3_consequences (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3)
    {h1 h2 : ℚ}
    (hδ0 : (delta p 8 0 : ℚ) = h1 - h2 / 4)
    (hδ1 : (delta p 8 1 : ℚ) = h2 / 4) :
    4 * ((ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)) = h2 ∧
      ((ncount p 8 0 : ℚ) + (ncount p 8 1 : ℚ) - (ncount p 8 6 : ℚ)
        - (ncount p 8 7 : ℚ)) = h1 := by
  have h6 := ncount_eight_compl_three p hp2 hp4 (k := 1) (by norm_num)
  have h7 := ncount_eight_compl_three p hp2 hp4 (k := 0) (by norm_num)
  have h6q : (ncount p 8 6 : ℚ) = (ncount p 8 1 : ℚ) - (delta p 8 1 : ℚ) := by
    exact_mod_cast h6
  have h7q : (ncount p 8 7 : ℚ) = (ncount p 8 0 : ℚ) - (delta p 8 0 : ℚ) := by
    exact_mod_cast h7
  constructor
  · rw [h6q, hδ1]
    ring
  · rw [h6q, h7q, hδ0, hδ1]
    ring

-- ============================================================
-- §8. МОСТ К ПОЛУПЕРИОДНОМУ АППАРАТУ (САТЦ 11 / witness_sumhalf)
-- ============================================================

/-- Для простого p ≠ 2: ↑((p−1)/2) = (↑(p−1))/2 в ℚ (p нечётно). -/
lemma cast_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (((p - 1) / 2 : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) / 2 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with h2 | ⟨t, ht⟩
  · exact absurd h2 hp2
  · have he : p - 1 = 2 * t := by omega
    rw [he, Nat.mul_div_cancel_left t (by norm_num : 0 < 2)]
    norm_num

/-- **Абстрактный мост (b = 10).** Если n_{9−k} = n_k − δ_k, δ_{9−k} = −δ_k и
Σ_{k<10} n_k = T, то 2·Σ_{k<10} k·n_k = 9T − Σ_{k<5}(9−2k)δ_k. -/
theorem bridge_ten (n δ : ℕ → ℤ) (T S : ℤ)
    (hT : ∑ k ∈ Finset.range 10, n k = T)
    (hS : S = ∑ k ∈ Finset.range 10, (k : ℤ) * n k)
    (hn : ∀ k, k < 10 → n (9 - k) = n k - δ k)
    (hδ : ∀ k, k < 5 → δ (9 - k) = -δ k) :
    2 * S = 9 * T - ∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * δ k := by
  -- отражение: Σ (9−k)·n(9−k) = Σ k·n k
  have hreflect : ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * n (9 - k)
      = ∑ k ∈ Finset.range 10, (k : ℤ) * n k := by
    have h := Finset.sum_range_reflect (fun k => ((9 - k : ℕ) : ℤ) * n (9 - k)) 10
    have hL : ∑ k ∈ Finset.range 10,
          ((9 - (10 - 1 - k) : ℕ) : ℤ) * n (9 - (10 - 1 - k))
        = ∑ k ∈ Finset.range 10, (k : ℤ) * n k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk9 : k ≤ 9 := by have := Finset.mem_range.mp hk; omega
      have hsub : 10 - 1 - k = 9 - k := by omega
      have hsub2 : 9 - (9 - k) = k := Nat.sub_sub_self hk9
      rw [hsub, hsub2]
    exact h.symm.trans hL
  -- подстановка n(9−k) = n k − δ k
  have hsubst : ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * n (9 - k)
      = ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * n k
        - ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * δ k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hn k (Finset.mem_range.mp hk)]
    ring
  -- Σ (9−k)·n k = 9T − S
  have hnine : ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * n k = 9 * T - S := by
    have hcoe : ∀ k ∈ Finset.range 10,
        ((9 - k : ℕ) : ℤ) * n k = 9 * n k - (k : ℤ) * n k := by
      intro k hk
      have hk9 : k ≤ 9 := by have := Finset.mem_range.mp hk; omega
      rw [Nat.cast_sub hk9]
      ring
    rw [Finset.sum_congr rfl hcoe, Finset.sum_sub_distrib, ← Finset.mul_sum, hT, ← hS]
  have hR : ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * n (9 - k) = S :=
    hreflect.trans hS.symm
  have hmain : S = 9 * T - S - ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * δ k := by
    rw [hR, hnine] at hsubst
    exact hsubst
  -- δ-часть: Σ_{k<10}(9−k)δ_k = Σ_{k<5}(9−2k)δ_k
  have hDsplit : ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * δ k
      = ∑ k ∈ Finset.range 5,
          (((9 - k : ℕ) : ℤ) * δ k + ((4 - k : ℕ) : ℤ) * δ (5 + k)) := by
    have hsecond : ∑ k ∈ Finset.range 5, ((9 - (5 + k) : ℕ) : ℤ) * δ (5 + k)
        = ∑ k ∈ Finset.range 5, ((4 - k : ℕ) : ℤ) * δ (5 + k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hsub : 9 - (5 + k) = 4 - k := by omega
      rw [hsub]
    rw [show (10 : ℕ) = 5 + 5 by norm_num, Finset.sum_range_add, hsecond]
    rw [Finset.sum_add_distrib]
  have hD2 : ∑ k ∈ Finset.range 5, ((4 - k : ℕ) : ℤ) * δ (5 + k)
      = -∑ j ∈ Finset.range 5, (j : ℤ) * δ j := by
    have hpair : ∀ k < 5, δ (5 + k) = -δ (4 - k) := by
      intro k hk
      have h := hδ (4 - k) (by omega)
      rwa [show 9 - (4 - k) = 5 + k by omega] at h
    calc ∑ k ∈ Finset.range 5, ((4 - k : ℕ) : ℤ) * δ (5 + k)
        = ∑ k ∈ Finset.range 5, -(((4 - k : ℕ) : ℤ) * δ (4 - k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hpair k (Finset.mem_range.mp hk)]
          ring
      _ = -∑ k ∈ Finset.range 5, ((4 - k : ℕ) : ℤ) * δ (4 - k) :=
          Finset.sum_neg_distrib (f := fun k => ((4 - k : ℕ) : ℤ) * δ (4 - k))
      _ = -∑ j ∈ Finset.range 5, (j : ℤ) * δ j := by
          congr 1
          exact Finset.sum_range_reflect (fun j => (j : ℤ) * δ j) 5
  have hD5 : ∑ k ∈ Finset.range 10, ((9 - k : ℕ) : ℤ) * δ k
      = ∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * δ k := by
    rw [hDsplit, Finset.sum_add_distrib, hD2]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk9 : k ≤ 9 := by have := Finset.mem_range.mp hk; omega
    rw [Nat.cast_sub hk9]
    ring
  rw [hD5] at hmain
  linarith

/-- **Абстрактный мост (b = 8).** Если n_{7−k} = n_k − δ_k, δ_{7−k} = −δ_k и
Σ_{k<8} n_k = T, то 2·Σ_{k<8} k·n_k = 7T − Σ_{k<4}(7−2k)δ_k. -/
theorem bridge_eight (n δ : ℕ → ℤ) (T S : ℤ)
    (hT : ∑ k ∈ Finset.range 8, n k = T)
    (hS : S = ∑ k ∈ Finset.range 8, (k : ℤ) * n k)
    (hn : ∀ k, k < 8 → n (7 - k) = n k - δ k)
    (hδ : ∀ k, k < 4 → δ (7 - k) = -δ k) :
    2 * S = 7 * T - ∑ k ∈ Finset.range 4, ((7 : ℤ) - 2 * (k : ℤ)) * δ k := by
  have hreflect : ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * n (7 - k)
      = ∑ k ∈ Finset.range 8, (k : ℤ) * n k := by
    have h := Finset.sum_range_reflect (fun k => ((7 - k : ℕ) : ℤ) * n (7 - k)) 8
    have hL : ∑ k ∈ Finset.range 8,
          ((7 - (8 - 1 - k) : ℕ) : ℤ) * n (7 - (8 - 1 - k))
        = ∑ k ∈ Finset.range 8, (k : ℤ) * n k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk7 : k ≤ 7 := by have := Finset.mem_range.mp hk; omega
      have hsub : 8 - 1 - k = 7 - k := by omega
      have hsub2 : 7 - (7 - k) = k := Nat.sub_sub_self hk7
      rw [hsub, hsub2]
    exact h.symm.trans hL
  have hsubst : ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * n (7 - k)
      = ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * n k
        - ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * δ k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hn k (Finset.mem_range.mp hk)]
    ring
  have hnine : ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * n k = 7 * T - S := by
    have hcoe : ∀ k ∈ Finset.range 8,
        ((7 - k : ℕ) : ℤ) * n k = 7 * n k - (k : ℤ) * n k := by
      intro k hk
      have hk7 : k ≤ 7 := by have := Finset.mem_range.mp hk; omega
      rw [Nat.cast_sub hk7]
      ring
    rw [Finset.sum_congr rfl hcoe, Finset.sum_sub_distrib, ← Finset.mul_sum, hT, ← hS]
  have hR : ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * n (7 - k) = S :=
    hreflect.trans hS.symm
  have hmain : S = 7 * T - S - ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * δ k := by
    rw [hR, hnine] at hsubst
    exact hsubst
  have hDsplit : ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * δ k
      = ∑ k ∈ Finset.range 4,
          (((7 - k : ℕ) : ℤ) * δ k + ((3 - k : ℕ) : ℤ) * δ (4 + k)) := by
    have hsecond : ∑ k ∈ Finset.range 4, ((7 - (4 + k) : ℕ) : ℤ) * δ (4 + k)
        = ∑ k ∈ Finset.range 4, ((3 - k : ℕ) : ℤ) * δ (4 + k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hsub : 7 - (4 + k) = 3 - k := by omega
      rw [hsub]
    rw [show (8 : ℕ) = 4 + 4 by norm_num, Finset.sum_range_add, hsecond]
    rw [Finset.sum_add_distrib]
  have hD2 : ∑ k ∈ Finset.range 4, ((3 - k : ℕ) : ℤ) * δ (4 + k)
      = -∑ j ∈ Finset.range 4, (j : ℤ) * δ j := by
    have hpair : ∀ k < 4, δ (4 + k) = -δ (3 - k) := by
      intro k hk
      have h := hδ (3 - k) (by omega)
      rwa [show 7 - (3 - k) = 4 + k by omega] at h
    calc ∑ k ∈ Finset.range 4, ((3 - k : ℕ) : ℤ) * δ (4 + k)
        = ∑ k ∈ Finset.range 4, -(((3 - k : ℕ) : ℤ) * δ (3 - k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hpair k (Finset.mem_range.mp hk)]
          ring
      _ = -∑ k ∈ Finset.range 4, ((3 - k : ℕ) : ℤ) * δ (3 - k) :=
          Finset.sum_neg_distrib (f := fun k => ((3 - k : ℕ) : ℤ) * δ (3 - k))
      _ = -∑ j ∈ Finset.range 4, (j : ℤ) * δ j := by
          congr 1
          exact Finset.sum_range_reflect (fun j => (j : ℤ) * δ j) 4
  have hD5 : ∑ k ∈ Finset.range 8, ((7 - k : ℕ) : ℤ) * δ k
      = ∑ k ∈ Finset.range 4, ((7 : ℤ) - 2 * (k : ℤ)) * δ k := by
    rw [hDsplit, Finset.sum_add_distrib, hD2]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk7 : k ≤ 7 := by have := Finset.mem_range.mp hk; omega
    rw [Nat.cast_sub hk7]
    ring
  rw [hD5] at hmain
  linarith

/-- **БЕЗУСЛОВНЫЙ мост (b = 10)**: 2·Σ k·n_{10,k} = 9(p−1)/2 − Σ_{k<5}(9−2k)δ_{10,k}. -/
theorem two_mul_sum_ncount_ten (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    2 * (∑ k ∈ Finset.range 10, (k : ℤ) * (ncount p 10 k : ℤ))
      = 9 * (((p - 1) / 2 : ℕ) : ℤ)
        - ∑ k ∈ Finset.range 5, ((9 : ℤ) - 2 * (k : ℤ)) * delta p 10 k :=
  bridge_ten (fun k => (ncount p 10 k : ℤ)) (fun k => delta p 10 k)
    (((p - 1) / 2 : ℕ) : ℤ)
    (∑ k ∈ Finset.range 10, (k : ℤ) * (ncount p 10 k : ℤ))
    (sum_ncount_ten p hp2 hp4) rfl
    (fun k hk => ncount_ten_compl_three p hp2 hp4 (k := k) (by omega))
    (fun k hk => delta_ten_compl_three p hp2 hp4 (k := k) (by omega))

/-- **БЕЗУСЛОВНЫЙ мост (b = 8)**: 2·Σ k·n_{8,k} = 7(p−1)/2 − Σ_{k<4}(7−2k)δ_{8,k}. -/
theorem two_mul_sum_ncount_eight (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) :
    2 * (∑ k ∈ Finset.range 8, (k : ℤ) * (ncount p 8 k : ℤ))
      = 7 * (((p - 1) / 2 : ℕ) : ℤ)
        - ∑ k ∈ Finset.range 4, ((7 : ℤ) - 2 * (k : ℤ)) * delta p 8 k :=
  bridge_eight (fun k => (ncount p 8 k : ℤ)) (fun k => delta p 8 k)
    (((p - 1) / 2 : ℕ) : ℤ)
    (∑ k ∈ Finset.range 8, (k : ℤ) * (ncount p 8 k : ℤ))
    (sum_ncount_eight p hp2 hp4) rfl
    (fun k hk => ncount_eight_compl_three p hp2 hp4 (k := k) (by omega))
    (fun k hk => delta_eight_compl_three p hp2 hp4 (k := k) (by omega))

/-- **def-ЦЕЛЬ (комбинация §7+§8, Th.1, ветвь p ≡ 3 mod 8).** Из δ-профиля
`th1_delta_goal_3mod8` (и Σ n_k = T из `sum_ncount_ten`) следует
    2·Σ_k k·n_{10,k} = 9T − 9h₁,   T = (p−1)/2,
т.е. «цифровая» сумма полупериода S = Σ k·n_k равна (9(T − h₁))/2 — форма Сатца 11
(ср. `witness_sumhalf`); отождествление S = Σ k·n_k с суммой цифр — Лемма 1 статьи.
Оба кирпича уже закрыты по отдельности: `two_mul_sum_ncount_ten` (ℤ) и
`sum9_th1_3mod8` (ℚ); остаётся согласование кастов ℤ → ℚ (лемма `cast_half`). -/
def sum_bridge_goal_3mod8 (p : ℕ) [Fact p.Prime] (h1 h2 : ℚ) : Prop :=
  p % 4 = 3 → p % 8 = 3 → orderOf (10 : ZMod p) = (p - 1) / 2 →
    th1_delta_goal_3mod8 p h1 h2 →
      (2 * (∑ k ∈ Finset.range 10, (k : ℚ) * (ncount p 10 k : ℚ)))
        = 9 * (((p - 1) / 2 : ℕ) : ℚ) - 9 * h1

end GiriOctal
