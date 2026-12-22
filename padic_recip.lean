import Mathlib
import rotate_shift
import rota_music

-- ============================================================
-- padic_recip.lean — p-адическая форма обратной прогрессии (LEANIFY §96)
-- ============================================================
-- КОНТЕКСТ. Обратная (b-адическая) прогрессия — зеркало обычной
-- геометрической прогрессии, строящее период 1/p «бесконечно влево».
-- Численные источники проекта:
--   * ath/research/gp_142857_research.md — 1/7 = Σ 7/50^{k+1} в базе 50,
--     хвосты частичных сумм 7, 357, 17857, 892857, 642857, 142857;
--   * ath/research/rotational_arithmetic.md §2, §6 — циклическое число
--     C = (b^T − 1)/p = 142857 (p = 7, b = 10, T = ord_p(10) = 6) и
--     «умножение = поворот»: 142857·10 mod 999999 = 428571;
--   * ath/docs/cyclic_numbers.md §5c (дополнение 06.09) — C·S_k mod R = 0
--     для частичных сумм обратной прогрессии; в Q₁₀: −1/P = Σ C·b^{Tn};
--   * ath/docs/theorems.md §II / math_MASTER.md — C·(−1/P) ≡ C² (mod b^T);
--     P = 7: хвост 122449 = C² mod 10⁶ (= 142857² mod 10⁶);
--   * ath/docs/LEANIFY_PLAN.md §96 (P2), QUEUE_PLAN.md строка 7.
--
-- ЧТО ФОРМАЛИЗОВАНО ЗДЕСЬ (без sorry / axiom / native_decide):
--   §1. Определение C-ряда S_N = C·(1 + b^T + … + b^{(N−1)T}) = C·Σ_{n<N} b^{Tn}
--       и его арифметика:
--        • шаг ряда S_{N+1} = C + b^T·S_N (блок C повторяется со сдвигом T);
--        • геометрическая сумма: (Σ b^{Tn})·(b^T − 1) + 1 = b^{TN};
--        • ГЛАВНОЕ: p·C = b^T − 1 ⟹ p·S_N + 1 = b^{TN}, т.е.
--          S_N ≡ −1/p (mod b^{TN}) — в точности «b-адическая сходимость
--          −1/p = Σ C·b^{Tn}» на каждом уровне N (b-адический предел
--          формализован без построения кольца ℤ_b: уровни + сравнения);
--        • «кастинг-аут»: S_N ≡ C (mod b^T) при N ≥ 1 — хвост стабилизируется
--          на блоке C.
--   §2. ТОЖДЕСТВО C²: C·S_N ≡ C² (mod b^T) — «C·(−1/p) ≡ C² (mod b^T)»,
--       причём для ЛЮБОГО представителя y уровня N (y ≡ S_N mod b^{TN}):
--       C·y ≡ C² (mod b^T). Это отвечает на вопрос «что такое C·(−1/p)»:
--       произведение целого C на b-адическое число −1/p в модулярном смысле
--       (остаток mod b^T стабилен и равен C²). Плюс «раздвижка»
--       C·n = C·(n mod p) + ⌊n/p⌋·(b^T − 1).
--   §3. ВИТРИНЫ: p = 7 (T = 6, C = 142857): C² ≡ 122449 (mod 10⁶),
--       хвост Капрекара 20408|122449; p = 17 (T = 16, C = 588235294117647):
--       C² ≡ 4671280276816609 (mod 10¹⁶); база 50: хвосты 7, 357, 17857,
--       892857, 642857, 142857 (числа из gp_142857_research.md).
--   §4. СВЯЗЬ С rotate_shift (L_d-действие): ×b^d на блоке C в кольце
--       ℤ/(b^T − 1) — поворот цифр (L_d = rot^d, переиспользованы
--       RotaMusic.rot_iter_mod_of_lt / RotaMusic.seven_rot_mul и
--       RotateShift.cycle_seven); на всём ряде — shift_action:
--       b·S_N + ⌊C/b^{T−1}⌋ = S'_N + ⌊C/b^{T−1}⌋·b^{TN}, где S' — ряд
--       с повёрнутым блоком rot(b,T,C) (точное конечное тождество со
--       «переносом»; в b-адическом пределе переносы дают скаляр).
--       Для p = 7: 10·S_N + 1 = series(428571,N) + 10^{6N}; ввиду
--       428571 = 3·142857 это ровно 7·S_N = 10^{6N} − 1 (двигатель §1).
--
-- ЧЕСТНЫЙ TODO (за рамками файла):
--   • полное кольцо b-адических целых ℤ_b (mathlib `PadicInt` — только
--     для простого основания; здесь b = 10 составное) — ряд представлен
--     башней вычетов S_N mod b^{TN}, что эквивалентно пределу;
--   • цифровой слой (ofDigits / List.rotate ↔ rot) — см. TODO
--     rotate_shift.lean §7, rota_music.lean §4;
--   • связь с обычной (вправо) прогрессией 1/p = Σ A·r^k/10^{t(k+1)}
--     (gp_142857_research.md §2) — численно, отдельная задача.
--
-- ВАЖНО: реестры проекта не трогаются; файл компилируется
-- `m2_compile.py padic_recip.lean --olean`.
-- ============================================================

namespace PadicRecip

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ: C-ряд обратной прогрессии
-- ============================================================

/-- Частичная сумма обратной (b-адической) прогрессии с блоком `C`:
`S_N = C·(1 + b^T + b^{2T} + … + b^{(N−1)T}) = C·Σ_{n<N} b^{Tn}`.

При `p·C = b^T − 1` (C — период 1/p, T = ord_p(b)) это N-я усечённая запись
числа `−1/p` в b-адической топологии: `S_N ≡ −1/p (mod b^{TN})`
(точная форма — `series_mul_p_add_one`). Численный прототип:
`−1/7 = 142857 + 142857·10⁶ + …` (10-адически) —
gp_142857_research.md, cyclic_numbers.md §5c. -/
def series (b T C N : ℕ) : ℕ := C * (∑ n ∈ Finset.range N, b ^ (T * n))

/-- Шаг ряда: `S_{N+1} = C + b^T·S_N` — блок `C` повторяется со сдвигом
на T разрядов (в частности `S_1 = C`). -/
theorem series_succ (b T C N : ℕ) :
    series b T C (N + 1) = C + b ^ T * series b T C N := by
  unfold series
  rw [Finset.sum_range_succ']
  have hstep : ∀ i, b ^ (T * (i + 1)) = b ^ T * b ^ (T * i) := by
    intro i
    rw [Nat.mul_succ, pow_add]
    exact Nat.mul_comm _ _
  calc C * ((∑ i ∈ Finset.range N, b ^ (T * (i + 1))) + b ^ (T * 0))
      = C * ((∑ i ∈ Finset.range N, b ^ T * b ^ (T * i)) + 1) := by
        simp only [Nat.mul_zero, pow_zero, hstep]
    _ = C * ((b ^ T * (∑ i ∈ Finset.range N, b ^ (T * i))) + 1) := by
        rw [← Finset.mul_sum]
    _ = C + b ^ T * (C * (∑ i ∈ Finset.range N, b ^ (T * i))) := by
        ring

/-- Геометрическая сумма (натуральная версия `geom_sum_mul`):
`(Σ_{i<N} x^i)·(x − 1) + 1 = x^N` при `1 ≤ x`.
Именно эта форма используется как «телескоп» C-ряда: сумма
`1 + b^T + … + b^{(N−1)T}` сворачивается в `(b^{TN} − 1)/(b^T − 1)`. -/
theorem geom_sum_mul_add_nat (x N : ℕ) (hx : 1 ≤ x) :
    (∑ i ∈ Finset.range N, x ^ i) * (x - 1) + 1 = x ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, add_mul]
      have h1 : x ^ N * (x - 1) + x ^ N = x ^ N * x := by
        have h2 : x ^ N * (x - 1) + x ^ N * 1 = x ^ N * ((x - 1) + 1) :=
          (Nat.mul_add (x ^ N) (x - 1) 1).symm
        rw [Nat.mul_one, Nat.sub_add_cancel hx] at h2
        exact h2
      calc (∑ i ∈ Finset.range N, x ^ i) * (x - 1) + x ^ N * (x - 1) + 1
          = ((∑ i ∈ Finset.range N, x ^ i) * (x - 1) + 1) + x ^ N * (x - 1) := by
            omega
        _ = x ^ N + x ^ N * (x - 1) := by rw [ih]
        _ = x ^ N * (x - 1) + x ^ N := by omega
        _ = x ^ N * x := h1
        _ = x ^ (N + 1) := by rw [pow_succ]

/-- ГЛАВНОЕ ТОЖДЕСТВО УРОВНЯ N: при `p·C = b^T − 1`
`p·S_N + 1 = b^{TN}`, т.е. `S_N` — точный вычет `−1/p` по модулю `b^{TN}`
(`p·S_N ≡ −1 (mod b^{TN})`). Это и есть формализация b-адической
сходимости `−1/p = Σ C·b^{Tn}`: дописанная единица даёт ровно `b^{TN}`. -/
theorem series_mul_p_add_one (b T p C N : ℕ) (hb : 1 ≤ b) (hpC : p * C = b ^ T - 1) :
    p * series b T C N + 1 = b ^ (T * N) := by
  have hsum : series b T C N = C * (∑ i ∈ Finset.range N, (b ^ T) ^ i) := by
    unfold series
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [pow_mul])
  rw [hsum]
  have hbT : 1 ≤ b ^ T := by
    have hpos : 0 < b ^ T := pow_pos (by omega) T
    omega
  have hg := geom_sum_mul_add_nat (b ^ T) N hbT
  have hpc : p * (C * (∑ i ∈ Finset.range N, (b ^ T) ^ i))
      = (∑ i ∈ Finset.range N, (b ^ T) ^ i) * (b ^ T - 1) := by
    rw [← hpC]
    ring
  calc p * (C * (∑ i ∈ Finset.range N, (b ^ T) ^ i)) + 1
      = (∑ i ∈ Finset.range N, (b ^ T) ^ i) * (b ^ T - 1) + 1 := by rw [hpc]
    _ = (b ^ T) ^ N := hg
    _ = b ^ (T * N) := by rw [pow_mul]

/-- Следствие (вычитательная форма): `p·S_N = b^{TN} − 1`. -/
theorem series_mul_p (b T p C N : ℕ) (hb : 1 ≤ b) (hpC : p * C = b ^ T - 1) :
    p * series b T C N = b ^ (T * N) - 1 := by
  have h := series_mul_p_add_one b T p C N hb hpC
  omega

/-- Делимость-форма «S_N ≡ −1/p»: `b^{TN} ∣ p·S_N + 1`. -/
theorem series_dvd_neg_inv (b T p C N : ℕ) (hb : 1 ≤ b) (hpC : p * C = b ^ T - 1) :
    b ^ (T * N) ∣ p * series b T C N + 1 :=
  ⟨1, by rw [series_mul_p_add_one b T p C N hb hpC]; ring⟩

/-- `C` — вычет `−1/p` по модулю `b^T` (базовый уровень N = 1):
`p·C ≡ b^T − 1 ≡ −1 (mod b^T)`. Численно (p, b, T) = (7, 10, 6):
7·142857 = 10⁶ − 1 = 999999. -/
theorem C_is_neg_inv (b T p C : ℕ) (hpC : p * C = b ^ T - 1) :
    p * C ≡ b ^ T - 1 [MOD b ^ T] := by
  show (p * C) % b ^ T = (b ^ T - 1) % b ^ T
  rw [hpC]

/-- То же на уровне N: `p·S_N ≡ b^{TN} − 1 ≡ −1 (mod b^{TN})`. -/
theorem series_is_neg_inv (b T p C N : ℕ) (hb : 1 ≤ b) (hpC : p * C = b ^ T - 1) :
    p * series b T C N ≡ b ^ (T * N) - 1 [MOD b ^ (T * N)] := by
  show (p * series b T C N) % b ^ (T * N) = (b ^ (T * N) - 1) % b ^ (T * N)
  rw [series_mul_p b T p C N hb hpC]

/-- КАСТИНГ-АУТ (стабилизация хвоста): любая частичная сумма при N ≥ 1
даёт по модулю `b^T` ровно блок `C`: `S_N ≡ C (mod b^T)`.
(В частности «хвосты» −1/p в младших разрядах не меняются с ростом N.) -/
theorem series_modEq_C (b T C N : ℕ) (hN : 1 ≤ N) :
    series b T C N ≡ C [MOD b ^ T] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 1 + k = k + 1 by omega, series_succ]
  show (C + b ^ T * series b T C k) % b ^ T = C % b ^ T
  exact Nat.add_mul_mod_self_left C (b ^ T) (series b T C k)

-- ============================================================
-- §2. ТОЖДЕСТВО C²: C·(−1/p) ≡ C² (mod b^T)
-- ============================================================
-- Смысл. `−1/p` — элемент b-адического кольца; его усечения S_N попадают
-- в класс C mod b^T (кастинг-аут выше). Произведение целого C на −1/p в
-- модулярном смысле — это C·S_N mod b^T, и оно стабильно: равно C².
-- Численный источник: cyclic_numbers.md §5c (дополнение 06.09):
-- «C·(−1/P) mod 10^T = C² mod 10^T (P = 7: 122449)».

/-- ТОЖДЕСТВО C² (в форме ряда): при N ≥ 1
`C·S_N ≡ C·C (mod b^T)` — «C·(−1/p) ≡ C² (mod b^T)».
Гипотезы на p·C = b^T − 1 не нужны: это чистое свойство стабилизации
S_N ≡ C (mod b^T). -/
theorem series_C_mul_modEq_sq (b T C N : ℕ) (hN : 1 ≤ N) :
    C * series b T C N ≡ C * C [MOD b ^ T] :=
  Nat.ModEq.mul_left C (series_modEq_C b T C N hN)

/-- ТОЖДЕСТВО C² (в форме любого представителя уровня N): если `y` — любое
целое, представляющее `−1/p` по модулю `b^{TN}` (т.е. `y ≡ S_N (mod b^{TN})`),
то `C·y ≡ C² (mod b^T)`. Это и есть аккуратная формулировка «что такое
C·(−1/p)»: значение произведения mod b^T не зависит от выбора уровня N и
представителя y — произведение в модулярном смысле. -/
theorem C_mul_rep_modEq_sq (b T C N y : ℕ) (hN : 1 ≤ N)
    (hy : y ≡ series b T C N [MOD b ^ (T * N)]) :
    C * y ≡ C * C [MOD b ^ T] := by
  have hdvd : b ^ T ∣ b ^ (T * N) := by
    have hle : T * 1 ≤ T * N := Nat.mul_le_mul_left T hN
    have h := Nat.pow_dvd_pow b hle
    simpa using h
  have hyT : y ≡ series b T C N [MOD b ^ T] := Nat.ModEq.of_dvd hdvd hy
  exact (Nat.ModEq.mul_left C hyT).trans (series_C_mul_modEq_sq b T C N hN)

/-- «РАЗДВИЖКА» блока: `C·n = C·(n mod p) + ⌊n/p⌋·(b^T − 1)` при
`p·C = b^T − 1`. Это дискретная структура умножения хвоста на n:
в кольце ℤ/(b^T − 1) остаётся `C·(n mod p)` (поворот, rotate_shift),
а «лишние» q = ⌊n/p⌋ выносятся в кратные b^T − 1. -/
theorem C_mul_decomp (b T p C n : ℕ) (hpC : p * C = b ^ T - 1) :
    C * n = C * (n % p) + (n / p) * (b ^ T - 1) := by
  calc C * n = C * (p * (n / p) + n % p) := by rw [Nat.div_add_mod]
    _ = C * (p * (n / p)) + C * (n % p) := by rw [mul_add]
    _ = (n / p) * (p * C) + C * (n % p) := by ring
    _ = (n / p) * (b ^ T - 1) + C * (n % p) := by rw [hpC]
    _ = C * (n % p) + (n / p) * (b ^ T - 1) := Nat.add_comm _ _

-- ============================================================
-- §3. ВИТРИНЫ
-- ============================================================

/-! ## §3.1. p = 7, b = 10, T = 6, C = 142857 (циклическое число) -/

/-- 7·142857 = 10⁶ − 1 (C = (10⁶−1)/7 — нормировка «периода» 1/7). -/
theorem seven_C : 7 * 142857 = 10 ^ 6 - 1 := by norm_num

/-- C = (10⁶ − 1)/7 = 142857. -/
theorem seven_C_div : (10 ^ 6 - 1) / 7 = 142857 := by norm_num

/-- S_1 = C (первый хвост обратной прогрессии −1/7). -/
theorem seven_series_one : series 10 6 142857 1 = 142857 := by
  have h := series_mul_p_add_one 10 6 7 142857 1 (by norm_num) (by norm_num)
  norm_num at h
  omega

/-- S_2 = 142857142857 (два блока подряд: хвост = повтор C). -/
theorem seven_series_two : series 10 6 142857 2 = 142857142857 := by
  have h := series_mul_p_add_one 10 6 7 142857 2 (by norm_num) (by norm_num)
  norm_num at h
  omega

/-- Уровень N: 7·S_N + 1 = 10^{6N} (специализация главного тождества). -/
theorem seven_mul_p_add_one (N : ℕ) : 7 * series 10 6 142857 N + 1 = 10 ^ (6 * N) :=
  series_mul_p_add_one 10 6 7 142857 N (by norm_num) (by norm_num)

/-- ХВОСТ −1/7: все частичные суммы (N ≥ 1) кончаются на 142857:
`S_N mod 10⁶ = 142857` (P = 7, T = 6). -/
theorem seven_tail (N : ℕ) (hN : 1 ≤ N) : series 10 6 142857 N % 10 ^ 6 = 142857 := by
  have h := series_modEq_C 10 6 142857 N hN
  have hc : 142857 % 10 ^ 6 = 142857 := by norm_num
  unfold Nat.ModEq at h
  rwa [hc] at h

/-- Квадрат C: 142857² = 20408122449 = 20408·10⁶ + 122449 —
классический сплит Капрекара 20408|122449 (20408 + 122449 = 142857). -/
theorem seven_Csq_split : 142857 * 142857 = 20408 * 10 ^ 6 + 122449 := by norm_num

/-- Хвост квадрата: C² mod 10⁶ = 122449 (число из отчёта:
«хвост 122449 = C² mod 10⁶»). -/
theorem seven_Csq_mod : 142857 * 142857 % 10 ^ 6 = 122449 := by norm_num

/-- ГЛАВНАЯ ВИТРИНА C²-ТОЖДЕСТВА (P = 7): `142857·S_N ≡ 122449 (mod 10⁶)`
для всех N ≥ 1 — «C·(−1/7) ≡ C² (mod 10⁶)»
(C·S_1 = 142857² = 20408122449 = 20408·10⁶ + 122449). -/
theorem seven_C_mul_series_tail (N : ℕ) (hN : 1 ≤ N) :
    (142857 * series 10 6 142857 N) % 10 ^ 6 = 122449 := by
  have h := series_C_mul_modEq_sq 10 6 142857 N hN
  have hc : (142857 * 142857) % 10 ^ 6 = 122449 := by norm_num
  unfold Nat.ModEq at h
  rwa [hc] at h

/-- Уровневая форма через представителя: любое y ≡ S_N (mod 10^{6N})
даёт тот же хвост 122449 у произведения C·y. -/
theorem seven_C_mul_rep_tail (N y : ℕ) (hN : 1 ≤ N)
    (hy : y ≡ series 10 6 142857 N [MOD 10 ^ (6 * N)]) :
    (142857 * y) % 10 ^ 6 = 122449 := by
  have h := C_mul_rep_modEq_sq 10 6 142857 N y hN hy
  have hc : (142857 * 142857) % 10 ^ 6 = 122449 := by norm_num
  unfold Nat.ModEq at h
  rwa [hc] at h

/-- «Раздвижка» на примере: 142857·142857 = 142857 + 20408·999999
(тот же сплит Капрекара; C mod 7 = 1, ⌊C/7⌋ = 20408). -/
theorem seven_Csq_decomp : 142857 * 142857 = 142857 + 20408 * (10 ^ 6 - 1) := by
  norm_num

/-! ## §3.2. p = 17, b = 10, T = 16, C = 588235294117647 -/

/-- 17·588235294117647 = 10¹⁶ − 1. -/
theorem seventeen_C : 17 * 588235294117647 = 10 ^ 16 - 1 := by norm_num

/-- C = (10¹⁶ − 1)/17 = 588235294117647 (период 1/17 = 0.0588235294117647…). -/
theorem seventeen_C_div : (10 ^ 16 - 1) / 17 = 588235294117647 := by norm_num

/-- Хвост −1/17: любая частичная сумма (N ≥ 1) ≡ 588235294117647 (mod 10¹⁶). -/
theorem seventeen_tail (N : ℕ) (hN : 1 ≤ N) :
    series 10 16 588235294117647 N % 10 ^ 16 = 588235294117647 := by
  have h := series_modEq_C 10 16 588235294117647 N hN
  have hc : 588235294117647 % 10 ^ 16 = 588235294117647 := by norm_num
  unfold Nat.ModEq at h
  rwa [hc] at h

/-- Хвост квадрата для p = 17: C² mod 10¹⁶ = 4671280276816609. -/
theorem seventeen_Csq_mod :
    588235294117647 * 588235294117647 % 10 ^ 16 = 4671280276816609 := by norm_num

/-- ВИТРИНА C²-ТОЖДЕСТВА (P = 17):
`C·S_N ≡ C² ≡ 4671280276816609 (mod 10¹⁶)`. -/
theorem seventeen_C_mul_series_tail (N : ℕ) (hN : 1 ≤ N) :
    (588235294117647 * series 10 16 588235294117647 N) % 10 ^ 16
      = 4671280276816609 := by
  have h := series_C_mul_modEq_sq 10 16 588235294117647 N hN
  have hc : (588235294117647 * 588235294117647) % 10 ^ 16 = 4671280276816609 := by
    norm_num
  unfold Nat.ModEq at h
  rwa [hc] at h

/-! ## §3.3. База 50 (p = 7): «одноразрядный период» и хвосты
(1/7 = 0.(7) в базе 50, 50 ≡ 1 mod 7; gp_142857_research.md §1.5) -/

/-- `−1/7 = Σ 7·50ⁿ` (10-адически): уровень N даёт 7·S_N + 1 = 50^N. -/
theorem fifty_mul_p_add_one (N : ℕ) : 7 * series 50 1 7 N + 1 = 50 ^ N := by
  have h := series_mul_p_add_one 50 1 7 7 N (by norm_num) (by norm_num)
  simpa using h

/-- Значение частичной суммы из геометрического тождества (без деления):
если `7·v + 1 = 50^N`, то `S_N = v`. -/
theorem fifty_series_val (N v : ℕ) (hv : 7 * v + 1 = 50 ^ N) :
    series 50 1 7 N = v := by
  have h := fifty_mul_p_add_one N
  omega

/-- Частичная сумма шести членов:
7+350+17500+875000+43750000+2187500000 = 2232142857. -/
theorem fifty_series_six : series 50 1 7 6 = 2232142857 :=
  fifty_series_val 6 2232142857 (by norm_num)

/-- Её хвост: 2232142857 mod 10⁶ = 142857 — тот же блок. -/
theorem fifty_tail_six : series 50 1 7 6 % 10 ^ 6 = 142857 := by
  rw [fifty_series_six]
  norm_num

/-- ТАБЛИЦА ХВОСТОВ обратной прогрессии 7·50ⁿ (K = 0..5):
7, 357, 17857, 892857, 642857, 142857 — числа из gp_142857_research.md §1.5
(«Хвосты частичных сумм: 7, 357, 17857, 892857, 642857, 142857»). -/
theorem fifty_tails :
    series 50 1 7 1 % 10 ^ 6 = 7 ∧
    series 50 1 7 2 % 10 ^ 6 = 357 ∧
    series 50 1 7 3 % 10 ^ 6 = 17857 ∧
    series 50 1 7 4 % 10 ^ 6 = 892857 ∧
    series 50 1 7 5 % 10 ^ 6 = 642857 ∧
    series 50 1 7 6 % 10 ^ 6 = 142857 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fifty_series_val 1 7 (by norm_num)]; norm_num
  · rw [fifty_series_val 2 357 (by norm_num)]; norm_num
  · rw [fifty_series_val 3 17857 (by norm_num)]; norm_num
  · rw [fifty_series_val 4 892857 (by norm_num)]; norm_num
  · rw [fifty_series_val 5 44642857 (by norm_num)]; norm_num
  · rw [fifty_series_val 6 2232142857 (by norm_num)]; norm_num

-- ============================================================
-- §4. СВЯЗЬ С rotate_shift: L_d-действие (×b^d на блоке)
-- ============================================================
-- Блок C живёт в кольце ℤ/(b^T − 1): там умножение на b^d — циклический
-- поворот цифр (rotate_shift.lean; rota_music.lean §1). «L_d-действие» —
-- это x ↦ (b^d·x) mod (b^T − 1), совпадающее с (rot b T)^[d] x.
-- На всём C-ряде умножению на b отвечает точное тождество shift_action:
-- блок поворачивается, а «выехавшая» старшая цифра уходит в перенос.

/-- `L b T d C = (b^d·C) mod (b^T − 1)` — действие сдвига на d разрядов
на блоке `C` периода в кольце ℤ/(b^T − 1). -/
def L (b T d C : ℕ) : ℕ := (b ^ d * C) % (b ^ T - 1)

/-- L_d-действие = итерация поворота (переиспользование rota_music.lean):
для `C < b^T − 1` имеем `L b T d C = (rot b T)^[d] C`. -/
theorem L_eq_rot (b T d C : ℕ) (hb : 2 ≤ b) (hT : 1 ≤ T) (hC : C < b ^ T - 1) :
    L b T d C = (RotaMusic.rot b T)^[d] C :=
  RotaMusic.rot_iter_mod_of_lt b T d C hb hT hC

/-- Витрина p = 7: L_d(142857) — поворот; умножение на d = 10^k
даёт класс `(10^k mod 7)·142857` (DLOG-цикл 3,2,6,4,5,1). -/
theorem seven_L_mul (d : ℕ) : L 10 6 d 142857 = (10 ^ d % 7) * 142857 := by
  rw [L_eq_rot 10 6 d 142857 (by norm_num) (by norm_num) (by norm_num)]
  exact RotaMusic.seven_rot_mul d

/-- Первые два шага L-действия в числах: L_1 = 428571, L_2 = 285714. -/
theorem seven_L_one : L 10 6 1 142857 = 428571 := by norm_num [L]

theorem seven_L_two : L 10 6 2 142857 = 285714 := by norm_num [L]

/-- Перекличка с rotate_shift.lean (§5, `rot_mul_cyclic` для p = 7):
таблица умножения циклического числа — правило поворота. -/
theorem seven_rot_table (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    RotateShift.rot 6 (k * 142857) = (10 * k % 7) * 142857 :=
  RotateShift.cycle_seven k hk1 hk6

/-- ТОЧНОЕ L-ДЕЙСТВИЕ НА РЯДЕ (shift_action). Сдвиг всего ряда на разряд
(умножение на b) поворачивает блок `C` в каждом слагаемом; «выехавшая»
старшая цифра q = ⌊C/b^{T−1}⌋ даёт перенос q·(b^{TN} − 1):
`b·S_N + q = S'_N + q·b^{TN}`, где `S'_N` — ряд с блоком `rot b T C`.
В b-адическом пределе (b^{TN} → 0, N → ∞) это `b·S + q = S'`,
т.е. действие ×b на ряд сопряжено повороту блока со сдвигом на скаляр q. -/
theorem shift_action (b T C N : ℕ) (hb : 1 ≤ b) (hT : 1 ≤ T) :
    b * series b T C N + C / b ^ (T - 1)
      = series b T (RotaMusic.rot b T C) N + (C / b ^ (T - 1)) * b ^ (T * N) := by
  have hbT : 1 ≤ b ^ T := by
    have hpos : 0 < b ^ T := pow_pos (by omega) T
    omega
  have hbTN : 1 ≤ b ^ (T * N) := by
    have hpos : 0 < b ^ (T * N) := pow_pos (by omega) (T * N)
    omega
  have hgeom : (b ^ T - 1) * (∑ i ∈ Finset.range N, b ^ (T * i)) = b ^ (T * N) - 1 := by
    have hsum : (∑ i ∈ Finset.range N, b ^ (T * i))
        = ∑ i ∈ Finset.range N, (b ^ T) ^ i :=
      Finset.sum_congr rfl (fun i _ => by rw [pow_mul])
    have hg := geom_sum_mul_add_nat (b ^ T) N hbT
    have h : (∑ i ∈ Finset.range N, (b ^ T) ^ i) * (b ^ T - 1) = (b ^ T) ^ N - 1 := by
      omega
    calc (b ^ T - 1) * (∑ i ∈ Finset.range N, b ^ (T * i))
        = (∑ i ∈ Finset.range N, b ^ (T * i)) * (b ^ T - 1) := Nat.mul_comm _ _
      _ = (∑ i ∈ Finset.range N, (b ^ T) ^ i) * (b ^ T - 1) := by rw [hsum]
      _ = (b ^ T) ^ N - 1 := h
      _ = b ^ (T * N) - 1 := by rw [pow_mul]
  have hrot := RotaMusic.rot_eq b T C hb hT
  have hq : (C / b ^ (T - 1)) * (b ^ (T * N) - 1) + C / b ^ (T - 1)
      = (C / b ^ (T - 1)) * b ^ (T * N) := by
    have hle : C / b ^ (T - 1) ≤ (C / b ^ (T - 1)) * b ^ (T * N) := by
      simpa using Nat.mul_le_mul_left (C / b ^ (T - 1)) hbTN
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  unfold series
  have hL : b * (C * (∑ i ∈ Finset.range N, b ^ (T * i))) + C / b ^ (T - 1)
      = ((C / b ^ (T - 1)) * (b ^ T - 1) + RotaMusic.rot b T C)
          * (∑ i ∈ Finset.range N, b ^ (T * i))
        + C / b ^ (T - 1) := by
    rw [← mul_assoc, hrot]
  have hM : ((C / b ^ (T - 1)) * (b ^ T - 1) + RotaMusic.rot b T C)
          * (∑ i ∈ Finset.range N, b ^ (T * i))
        + C / b ^ (T - 1)
      = (C / b ^ (T - 1)) * ((b ^ T - 1) * (∑ i ∈ Finset.range N, b ^ (T * i)))
        + RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i))
        + C / b ^ (T - 1) := by
    rw [add_mul, mul_assoc]
  have hN : (C / b ^ (T - 1)) * ((b ^ T - 1) * (∑ i ∈ Finset.range N, b ^ (T * i)))
        + RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i))
        + C / b ^ (T - 1)
      = (C / b ^ (T - 1)) * (b ^ (T * N) - 1)
        + RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i))
        + C / b ^ (T - 1) := by
    rw [hgeom]
  have hR : (C / b ^ (T - 1)) * (b ^ (T * N) - 1)
        + RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i))
        + C / b ^ (T - 1)
      = RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i))
        + (C / b ^ (T - 1)) * b ^ (T * N) := by
    calc (C / b ^ (T - 1)) * (b ^ (T * N) - 1)
          + RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i))
          + C / b ^ (T - 1)
        = ((C / b ^ (T - 1)) * (b ^ (T * N) - 1) + C / b ^ (T - 1))
          + RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i)) := by
          omega
      _ = (C / b ^ (T - 1)) * b ^ (T * N)
          + RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i)) := by
          rw [hq]
      _ = RotaMusic.rot b T C * (∑ i ∈ Finset.range N, b ^ (T * i))
          + (C / b ^ (T - 1)) * b ^ (T * N) := Nat.add_comm _ _
  exact hL.trans (hM.trans (hN.trans hR))

/-- Модулярная форма L-действия: `b·S_N + q ≡ S'_N (mod b^{TN})`
(перенос q·b^{TN} исчезает по модулю уровня N). -/
theorem shift_action_modEq (b T C N : ℕ) (hb : 1 ≤ b) (hT : 1 ≤ T) :
    b * series b T C N + C / b ^ (T - 1)
      ≡ series b T (RotaMusic.rot b T C) N [MOD b ^ (T * N)] := by
  have h := shift_action b T C N hb hT
  show (b * series b T C N + C / b ^ (T - 1)) % b ^ (T * N)
      = series b T (RotaMusic.rot b T C) N % b ^ (T * N)
  rw [h, Nat.add_mul_mod_self_right]

/-- ВИТРИНА p = 7: L-действие на всём ряде −1/7.
`10·S_N + 1 = series(428571,N) + 10^{6N}`, где 428571 = rot 6 142857 = 3·142857;
это эквивалентно 7·S_N = 10^{6N} − 1
(ибо 10·S_N + 1 = 3·S_N + 10^{6N}). -/
theorem seven_shift_action (N : ℕ) :
    10 * series 10 6 142857 N + 1 = series 10 6 428571 N + 10 ^ (6 * N) := by
  have h := shift_action 10 6 142857 N (by norm_num) (by norm_num)
  have hr : RotaMusic.rot 10 6 142857 = 428571 := by norm_num [RotaMusic.rot]
  have hq : 142857 / 10 ^ (6 - 1) = 1 := by norm_num
  rw [hr, hq, one_mul] at h
  exact h

/-- Витрина p = 17: у 0588235294117647 старшая цифра 0, поэтому переноса нет
(q = 0) и сдвиг ряда — это в точности ряд с повёрнутым блоком:
`10·S_N = series(5882352941176470,N)`. -/
theorem seventeen_shift_action (N : ℕ) :
    10 * series 10 16 588235294117647 N = series 10 16 5882352941176470 N := by
  have h := shift_action 10 16 588235294117647 N (by norm_num) (by norm_num)
  have hr : RotaMusic.rot 10 16 588235294117647 = 5882352941176470 := by
    norm_num [RotaMusic.rot]
  have hq : 588235294117647 / 10 ^ (16 - 1) = 0 := by norm_num
  simpa [hr, hq] using h

-- ============================================================
-- §5. ЧЕСТНЫЕ ГРАНИЦЫ (TODO; см. шапку файла)
-- ============================================================
-- 1) Кольцо ℤ_b (обратный предел ℤ/b^{N}) здесь НЕ строится: сходимость
--    −1/p = Σ C·b^{Tn} формализована уровнево (S_N mod b^{TN}, N ≥ 1),
--    что для вычетов эквивалентно пределу. mathlib `PadicInt` покрывает
--    только простое основание; b = 10 — составное (нужно своё ℤ_10).
-- 2) Цифровой слой (series как строка из блоков C) — в цифрах не
--    разворачивается (см. TODO rotate_shift.lean §7).
-- 3) Обычная (вправо) прогрессия 1/p = Σ A·r^k/10^{t(k+1)} и её мост
--    к dlog (GP1/GP2, LEANIFY §97/§98) — вне этого файла.

end PadicRecip
