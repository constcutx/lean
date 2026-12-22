import Mathlib

-- ============================================================
-- kaprekar_lean.lean — ЧИСЛА КАПРЕКАРА / ЦИКЛИЧЕСКИЕ ЧИСЛА
-- (theorems.md §II Теорема 5 «Kaprekar-характеризация»; namespace Kaprekar)
--
-- КОНТЕКСТ (обозначения theorems.md): P — простое (full reptend), b — база
-- (b ≥ 2), T = ord_P(b) = P−1 — период, R = b^T − 1 — репьюнит,
-- C = C₁ = (b^T − 1)/P — главное циклическое число (T-значное; C·P = b^T−1).
--
-- ОПРЕДЕЛЕНИЕ (Капрекар, база b, T цифр): C² = A·b^T + B, 0 ≤ B < b^T,
-- C = A + B («половинный сплит C² = A|B»).
--
-- ТЕОРЕМА 5 (реестр): C — число Капрекара ⟺ P | C−1 ⟺
-- b^{P−1} ≡ 1+P (mod P²) ⟺ частное Ферма q_P(b) := (b^{P−1}−1)/P ≡ 1 (mod P)
-- («слабое Вифериха»; base 10, P ≤ 233: только P = 7).
--
-- ДОКАЗАНО (0 sorry/axiom, rc = 0):
--   (2) kaprekar_iff_dvd: kaprekar C b T ↔ P ∣ C−1  при C·P = b^T−1, C > 0;
--       вывод: C² = A·b^T+B, b^T = C·P+1 ⟹ C·(C−1) = (A·C)·P ⟹ C−1 = A·P;
--   (3) C_dvd_sub_one_iff_wieferich: P ∣ C−1 ↔ b^{P−1} ≡ 1+P [MOD P²]
--       (b^{P−1}−1 = C·P ⟹ b^{P−1}−(1+P) = P·(C−1); P²∣P·(C−1) ↔ P∣C−1);
--   (4) kaprekar_iff_wieferich: kaprekar C b (P−1) ↔ b^{P−1} ≡ 1+P [MOD P²]
--       (сборка (2)∘(3) при T = P−1);
--   (5) qP_wieferich_iff: qP b P ≡ 1 [MOD P] ↔ b^{P−1} ≡ 1+P [MOD P²]
--       (b^{P−1} = P·qP+1 ⟹ (P·qP+1 ≡ P+1 [MOD P²]) ↔ P·qP ≡ P [MOD P²]
--       ↔ qP ≡ 1 [MOD P] — сокращение P через Nat.ModEq.mul_left_cancel_iff');
--   (6) cyclic_eq_qP: при full T = P−1 циклическое число C = q_P(b) точно
--       («C−1 = q−1»; C·P = qP·P = b^{P−1}−1, сокращение P);
--   (7) C_dvd_iff_qP_one: P ∣ C−1 ⟺ qP b P ≡ 1 [MOD P] (из (6) + modEq_iff_dvd');
--   (8) kaprekar_iff_qP_one: ПОЛНЫЙ ИТОГ Теоремы 5 в форме частного Ферма:
--       kaprekar C b (P−1) ⟺ qP b P ≡ 1 [MOD P] (сборка (4)∘(5));
--   свидетели P=7, b=10, T=6: 142857 — число Капрекара (20408|122449),
--   7 | 142856, 10^6 ≡ 8 (mod 49), qP 10 7 = 142857 ≡ 1 (mod 7),
--   kaprekar 142857 10 6 ↔ qP 10 7 ≡ 1 [MOD 7] (итог (8));
--   КОНТРПРИМЕР P=13, b=10, T=6: C = 76923 = (10⁶−1)/13 — НЕ Капрекар
--   (13 ∤ 76922; разбиение 5917|147929 даёт 153846 ≠ 76923);
--   тривиальный full P=3, b=2, T=2: C = 1 — Капрекар (0|1), qP 2 3 = 1.
--
-- ВАЖНО: теорема (3) НЕ требует простоты P — только «контекст циклического
-- числа» C·P = b^{P−1}−1 (для простого full-reptend P он выполнен по
-- определению C₁; делимость P | b^{P−1}−1 в (5) — гипотеза hdvd, в реестре
-- она следует из малой теоремы Ферма при P ∤ b).
-- ============================================================

namespace Kaprekar

-- ============================================================
-- ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Число Капрекара (в базе b, T цифр): существует «половинный сплит»
C² = A·b^T + B с 0 ≤ B < b^T и C = A + B (theorems.md §II Теорема 5). -/
def kaprekar (C b T : ℕ) : Prop :=
  ∃ A B : ℕ, C ^ 2 = A * b ^ T + B ∧ B < b ^ T ∧ C = A + B

/-- Частное Ферма q_P(b) := (b^{P−1} − 1)/P. -/
def qP (b P : ℕ) : ℕ := (b ^ (P - 1) - 1) / P

-- ============================================================
-- (2) KAPREKAR ⟺ P | C−1  (теорема 5, первая эквивалентность)
-- ============================================================

/-- (2) Капрекар-эквивалент: пусть C — «циклическое» число (C·P = b^T − 1,
C > 0, b ≥ 2, T ≥ 1). Тогда C число Капрекара (база b, T цифр) ⟺ P | C−1.
Доказательство. (⟹) C² = A·b^T+B = A·(C·P+1)+B = A·C·P + (A+B) = A·C·P + C;
с другой стороны C² = C·((C−1)+1) = C·(C−1) + C; сокращая C: C−1 = A·P.
(⟸) A := (C−1)/P: C = A·P+1, B := C−A: C = A+B, B < C < C·P+1 = b^T,
и A·b^T+B = A·(C·P+1)+(C−A) = A·C·P+C = C·(A·P)+C = C·(C−1)+C = C². ∎ -/
theorem kaprekar_iff_dvd {C b T P : ℕ} (hB : 1 < b) (hT : 0 < T)
    (hCP : C * P = b ^ T - 1) (hC : 0 < C) :
    kaprekar C b T ↔ P ∣ C - 1 := by
  have hC1 : 1 ≤ C := by omega
  -- b^T ≥ 2 ⟹ R = b^T−1 > 0 ⟹ P > 0:
  have hb2T : 2 ≤ b ^ T := by
    have hpow : b ^ T = b ^ (T - 1) * b := by
      calc
        b ^ T = b ^ ((T - 1) + 1) := congrArg (fun e : ℕ => b ^ e) (by omega : T = (T - 1) + 1)
        _ = b ^ (T - 1) * b := by rw [pow_succ]
    rw [hpow]
    have h1 : 1 ≤ b ^ (T - 1) := by
      have : 0 < b ^ (T - 1) := by positivity
      omega
    have hm : 1 * b ≤ b ^ (T - 1) * b := Nat.mul_le_mul_right b h1
    calc
      2 ≤ b := by omega
      _ = 1 * b := by simp
      _ ≤ b ^ (T - 1) * b := hm
  have hRpos : 0 < b ^ T - 1 := by omega
  have hPpos : 0 < P := by
    have hPne : P ≠ 0 := by
      intro hP0
      rw [hP0, mul_zero] at hCP
      omega
    exact Nat.pos_of_ne_zero hPne
  have hP1 : 1 ≤ P := by omega
  -- b^T = C·P + 1:
  have hbT : b ^ T = C * P + 1 := by
    have hsub : (b ^ T - 1) + 1 = b ^ T := Nat.sub_add_cancel (by omega : 1 ≤ b ^ T)
    calc
      b ^ T = (b ^ T - 1) + 1 := hsub.symm
      _ = C * P + 1 := by rw [hCP]
  -- C·(C−1) + C = C·C  (C = (C−1)+1):
  have hcc1 : C * (C - 1) + C = C * C := by
    calc
      C * (C - 1) + C = C * (C - 1) + C * 1 := by rw [Nat.mul_one]
      _ = C * ((C - 1) + 1) := by rw [Nat.mul_add]
      _ = C * C := by rw [Nat.sub_add_cancel hC1]
  constructor
  · rintro ⟨A, B, hsq, _, hsum⟩
    -- C·C = A·(C·P) + C:
    have hcc2 : C * C = A * (C * P) + C := by
      calc
        C * C = A * b ^ T + B := by simpa [pow_two] using hsq
        _ = A * (C * P + 1) + B := by rw [hbT]
        _ = A * (C * P) + A * 1 + B := by rw [Nat.mul_add]
        _ = A * (C * P) + (A + B) := by rw [Nat.mul_one, Nat.add_assoc]
        _ = A * (C * P) + C := by rw [← hsum]
    -- сокращение +C: C·(C−1) = A·(C·P):
    have hcan : C * (C - 1) = A * (C * P) := by
      apply Nat.add_right_cancel
      rw [hcc1, hcc2]
    -- A·(C·P) = C·(A·P): C·(C−1) = C·(A·P):
    have hmain : C * (C - 1) = C * (A * P) := by
      calc
        C * (C - 1) = A * (C * P) := hcan
        _ = (A * C) * P := by rw [← Nat.mul_assoc]
        _ = (C * A) * P := by rw [Nat.mul_comm A C]
        _ = C * (A * P) := by rw [Nat.mul_assoc]
    -- сокращение C (C > 0): C−1 = A·P ⟹ P | C−1:
    have hcancel : C - 1 = A * P := by
      exact Nat.mul_left_cancel hC hmain
    exact ⟨A, by simpa [Nat.mul_comm] using hcancel⟩
  · rintro ⟨k, hk⟩
    -- hk : C−1 = P·k: A := k:  C−1 = A·P:
    let A : ℕ := k
    have hCA : C - 1 = A * P := by
      rw [Nat.mul_comm] at hk
      simpa [A] using hk
    have hCeq : C = A * P + 1 := by omega
    have hA1 : A ≤ A * P := by
      simpa using Nat.mul_le_mul_left A hP1
    have hAleqC : A ≤ C := by omega
    have hAC : A + (C - A) = C := by
      simpa [Nat.add_comm] using Nat.sub_add_cancel hAleqC
    -- C·(A·P) = A·(C·P):
    have hswap : C * (A * P) = A * (C * P) := by
      calc
        C * (A * P) = (C * A) * P := by rw [← Nat.mul_assoc]
        _ = (A * C) * P := by rw [Nat.mul_comm C A]
        _ = A * (C * P) := by rw [Nat.mul_assoc]
    -- A·(C·P) + C = A·(C·P+1) + (C−A):
    have hmidrev : A * (C * P + 1) + (C - A) = A * (C * P) + C := by
      calc
        A * (C * P + 1) + (C - A) = (A * (C * P) + A * 1) + (C - A) := by rw [Nat.mul_add]
        _ = (A * (C * P) + A) + (C - A) := by rw [Nat.mul_one]
        _ = A * (C * P) + (A + (C - A)) := by rw [Nat.add_assoc]
        _ = A * (C * P) + C := by rw [hAC]
    have hmid : A * (C * P) + C = A * (C * P + 1) + (C - A) := hmidrev.symm
    refine ⟨A, C - A, ?_, ?_, ?_⟩
    · -- C² = A·b^T + (C−A):
      calc
        C ^ 2 = C * C := by rw [pow_two]
        _ = C * (C - 1) + C := by rw [← hcc1]
        _ = C * (A * P) + C := by rw [hCA]
        _ = A * (C * P) + C := by rw [hswap]
        _ = A * (C * P + 1) + (C - A) := hmid
        _ = A * b ^ T + (C - A) := by rw [← hbT]
    · -- B = C−A < b^T:
      rw [hbT]
      have hCleq : C ≤ C * P := by
        simpa using Nat.mul_le_mul_left C hP1
      omega
    · -- C = A + B:
      exact hAC.symm

-- ============================================================
-- (3) P | C−1 ⟺ b^{P−1} ≡ 1+P (mod P²)  (вторая эквивалентность)
-- ============================================================

/-- Вспомогательная: сокращение делимости: P·P | P·x ↔ P | x при P > 0. -/
private lemma dvd_sq_cancel (P x : ℕ) (hP : 0 < P) :
    P * P ∣ P * x ↔ P ∣ x := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Nat.mul_left_cancel hP
    calc
      P * x = (P * P) * k := hk
      _ = P * (P * k) := by rw [← Nat.mul_assoc]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      P * x = P * (P * k) := by rw [hk]
      _ = (P * P) * k := by rw [Nat.mul_assoc]

/-- (3) P | C−1 ⟺ b^{P−1} ≡ 1+P (mod P²), где C — циклическое число:
C·P = b^{P−1} − 1, C > 0, 1 < b, 1 < P.
Доказательство: b^{P−1} − (1+P) = (b^{P−1}−1) − P = C·P − P = P·(C−1)
(здесь C ≥ 1); далее P² | P·(C−1) ↔ P | C−1 (сокращение P), а
P² | b^{P−1} − (1+P) ↔ b^{P−1} ≡ 1+P [MOD P²] (Nat.modEq_iff_dvd'). ∎ -/
theorem C_dvd_sub_one_iff_wieferich (b P C : ℕ) (hB : 1 < b) (hP1 : 1 < P)
    (hC : 0 < C) (hCP : C * P = b ^ (P - 1) - 1) :
    P ∣ C - 1 ↔ b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] := by
  have hC1 : 1 ≤ C := by omega
  have hPpos : 0 < P := by omega
  -- 1+P ≤ b^{P−1} (нужно для modEq_iff_dvd' и корректности вычитаний):
  have hb1 : 1 ≤ b ^ (P - 1) := by
    have : 0 < b ^ (P - 1) := by positivity
    omega
  have hCPge : P ≤ C * P := by
    simpa using Nat.mul_le_mul_right P hC1
  have hx1 : 1 + P ≤ b ^ (P - 1) := by omega
  -- сокращение делимости:
  have hbase : P ∣ C - 1 ↔ P * P ∣ P * (C - 1) := (dvd_sq_cancel P (C - 1) hPpos).symm
  -- мост: конгруэнтность ⟺ делимость:
  have hmodEq : b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] ↔ P ^ 2 ∣ b ^ (P - 1) - (1 + P) := by
    rw [Nat.ModEq.comm]
    exact Nat.modEq_iff_dvd' (a := 1 + P) (b := b ^ (P - 1)) hx1
  -- тождество b^{P−1} − (1+P) = P·(C−1):
  have hCPdec : C * P = (C - 1) * P + P := by
    have hdec : C = (C - 1) + 1 := (Nat.sub_add_cancel hC1).symm
    calc
      C * P = ((C - 1) + 1) * P := by
        exact congrArg (fun x : ℕ => x * P) hdec
      _ = (C - 1) * P + 1 * P := by rw [Nat.add_mul]
      _ = (C - 1) * P + P := by rw [Nat.one_mul]
  have hsub1 : (b ^ (P - 1) - 1) - P = b ^ (P - 1) - (1 + P) := by omega
  have hsub2 : (b ^ (P - 1) - 1) - P = P * (C - 1) := by
    calc
      (b ^ (P - 1) - 1) - P = (C * P) - P := by rw [← hCP]
      _ = (C - 1) * P := by
        rw [hCPdec]
        exact Nat.add_sub_cancel ((C - 1) * P) P
      _ = P * (C - 1) := by rw [Nat.mul_comm]
  have hsub3 : b ^ (P - 1) - (1 + P) = P * (C - 1) := by
    calc
      b ^ (P - 1) - (1 + P) = (b ^ (P - 1) - 1) - P := hsub1.symm
      _ = P * (C - 1) := hsub2
  constructor
  · intro hdvd
    rw [hmodEq]
    rw [hsub3]
    rw [pow_two]
    exact hbase.mp hdvd
  · intro hme
    rw [hmodEq] at hme
    rw [hsub3] at hme
    rw [pow_two] at hme
    exact hbase.mpr hme

-- ============================================================
-- (4) ИТОГ: KAPREKAR C b (P−1) ⟺ b^{P−1} ≡ 1+P (mod P²)
-- ============================================================

/-- (4) Итог (theorems.md §II Теорема 5): для циклического числа
C = C₁ = (b^{P−1}−1)/P (C·P = b^{P−1}−1, C > 0, b ≥ 2, P ≥ 2):
число Капрекара (база b, период T = P−1) ⟺ b^{P−1} ≡ 1+P (mod P²). -/
theorem kaprekar_iff_wieferich (b P C : ℕ) (hB : 1 < b) (hP1 : 1 < P)
    (hC : 0 < C) (hCP : C * P = b ^ (P - 1) - 1) :
    kaprekar C b (P - 1) ↔ b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] := by
  have hT : 0 < P - 1 := by omega
  calc
    kaprekar C b (P - 1) ↔ P ∣ C - 1 :=
      kaprekar_iff_dvd (T := P - 1) hB hT hCP hC
    _ ↔ b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] :=
      C_dvd_sub_one_iff_wieferich b P C hB hP1 hC hCP

-- ============================================================
-- (5) q_P(b) ≡ 1 (mod P) ⟺ b^{P−1} ≡ 1+P (mod P²)
-- ============================================================

/-- (5) q_P-форма (частное Ферма): при P | b^{P−1}−1 (в контексте реестра —
малая теорема Ферма, P простое, P ∤ b):
qP b P ≡ 1 [MOD P] ⟺ b^{P−1} ≡ 1+P [MOD P²].
Доказательство: b^{P−1} = P·qP + 1 (деление точное); в ModEq-арифметике
(P·qP + 1 ≡ P+1 [MOD P²]) ↔ P·qP ≡ P [MOD P²] (сокращение +1), и
P·qP ≡ P·1 [MOD P·P] ↔ qP ≡ 1 [MOD P] (Nat.ModEq.mul_left_cancel_iff'). ∎ -/
theorem qP_wieferich_iff (b P : ℕ) (hB : 1 < b) (hP1 : 1 < P)
    (hdvd : P ∣ b ^ (P - 1) - 1) :
    qP b P ≡ 1 [MOD P] ↔ b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] := by
  have hPne : P ≠ 0 := by omega
  -- qP·P = b^{P−1} − 1:
  have hqmul : qP b P * P = b ^ (P - 1) - 1 := by
    unfold qP
    simpa [Nat.mul_comm] using Nat.mul_div_cancel' hdvd
  -- b^{P−1} = P·qP + 1:
  have hb1 : 1 ≤ b ^ (P - 1) := by
    have : 0 < b ^ (P - 1) := by positivity
    omega
  have hpow : b ^ (P - 1) = P * qP b P + 1 := by
    have hsub : (b ^ (P - 1) - 1) + 1 = b ^ (P - 1) := Nat.sub_add_cancel hb1
    calc
      b ^ (P - 1) = (b ^ (P - 1) - 1) + 1 := hsub.symm
      _ = qP b P * P + 1 := by rw [hqmul]
      _ = P * qP b P + 1 := by rw [Nat.mul_comm]
  -- мост: b^{P−1} ≡ 1+P ⟺ P·qP+1 ≡ P+1 (mod P²):
  have hR : (b ^ (P - 1) ≡ 1 + P [MOD P ^ 2]) ↔
      (P * qP b P + 1 ≡ P + 1 [MOD P ^ 2]) := by
    rw [hpow]
    rw [Nat.add_comm 1 P]
  -- сокращение +1:
  have hA : (P * qP b P + 1 ≡ P + 1 [MOD P ^ 2]) ↔
      (P * qP b P ≡ P [MOD P ^ 2]) :=
    Nat.ModEq.add_iff_right (n := P ^ 2) (a := P * qP b P) (b := P) (c := 1) (d := 1)
      (by rfl : 1 ≡ 1 [MOD P ^ 2])
  -- сокращение P: P·qP ≡ P·1 [MOD P·P] ↔ qP ≡ 1 [MOD P]:
  have hB : (P * qP b P ≡ P [MOD P ^ 2]) ↔ (qP b P ≡ 1 [MOD P]) := by
    simpa [pow_two, Nat.mul_one]
      using (Nat.ModEq.mul_left_cancel_iff' (c := P) (m := P) (a := qP b P) (b := 1) hPne)
  exact (hR.trans (hA.trans hB)).symm

-- ============================================================
-- ЧИСЛЕННЫЕ СВИДЕТЕЛИ: P = 7, b = 10, T = 6, C₁ = 142857
-- 142857² = 20408122449 = 20408·10⁶ + 122449, 20408 + 122449 = 142857;
-- 7 | 142856 (142856 = 7·20408); 10⁶ = 49·20408 + 8 = 49·20408 + (1+7);
-- qP 10 7 = (10⁶−1)/7 = 999999/7 = 142857 ≡ 1 (mod 7).
-- ============================================================

/-- Свидетель Капрекара: 142857² = 20408·10⁶ + 122449, 122449 < 10⁶,
20408 + 122449 = 142857. -/
theorem witness_kaprekar_142857 : kaprekar 142857 10 6 := by
  refine ⟨20408, 122449, ?_, ?_, ?_⟩ <;> norm_num

/-- Свидетель: 7 | 142857 − 1 (142856 = 7·20408). -/
theorem witness_seven_dvd_minus_one : (7 : ℕ) ∣ 142857 - 1 := by
  refine ⟨20408, ?_⟩
  norm_num

/-- Свидетель эквивалентности (2): 142857 — Капрекар (b=10, T=6) ⟺ 7 | 142856. -/
theorem witness_cap_full :
    kaprekar 142857 10 6 ↔ (7 : ℕ) ∣ 142857 - 1 := by
  exact kaprekar_iff_dvd (C := 142857) (b := 10) (T := 6) (P := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Свидетель итоговой теоремы (4): 142857 — Капрекар ⟺ 10⁶ ≡ 1+7 (mod 7²). -/
theorem witness_wieferich_full :
    kaprekar 142857 10 6 ↔ 10 ^ 6 ≡ 1 + 7 [MOD 7 ^ 2] := by
  simpa using
    (kaprekar_iff_wieferich (b := 10) (P := 7) (C := 142857)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Свидетель: частное Ферма qP 10 7 = (10⁶−1)/7 = 142857. -/
theorem witness_qP_10_7 : qP 10 7 = 142857 := by
  decide

/-- Свидетель: qP 10 7 = 142857 ≡ 1 (mod 7). -/
theorem witness_qP_cong_one : qP 10 7 ≡ 1 [MOD 7] := by
  decide

/-- Свидетель эквивалентности (5): qP 10 7 ≡ 1 [MOD 7] ⟺ 10⁶ ≡ 1+7 [MOD 7²]. -/
theorem witness_qP_wieferich_iff :
    qP 10 7 ≡ 1 [MOD 7] ↔ 10 ^ 6 ≡ 1 + 7 [MOD 7 ^ 2] := by
  exact qP_wieferich_iff 10 7 (by norm_num) (by norm_num) (by norm_num)

/-- Прямые вычисления (для сверки): 10⁶ mod 7² = 8 = 1+7. -/
example : (10 ^ 6) % (7 ^ 2) = 8 := by norm_num

example : 142857 ^ 2 = 20408122449 := by norm_num

-- ============================================================
-- (6) СВЯЗЬ C = q_P(b) ПРИ FULL-ПЕРИОДЕ T = P−1 (theorems.md обозначения:
--      C = (b^T−1)/P; при T = P−1: C = (b^{P−1}−1)/P = q_P(b) — «C−1 = q−1»)
-- ============================================================

/-- (6) При полном периоде T = P−1 циклическое число C совпадает с частным
Ферма: C = qP b P (оба — точные частные от деления b^{P−1} − 1 на P:
C·P = b^{P−1}−1 по контексту циклического числа, qP·P = b^{P−1}−1 по
определению qP при P | b^{P−1}−1; сокращение P). -/
theorem cyclic_eq_qP {b P C : ℕ} (hP : 0 < P)
    (hCP : C * P = b ^ (P - 1) - 1) (hdvd : P ∣ b ^ (P - 1) - 1) : C = qP b P := by
  have hq : qP b P * P = b ^ (P - 1) - 1 := by
    unfold qP
    simpa [Nat.mul_comm] using Nat.mul_div_cancel' hdvd
  exact Nat.eq_of_mul_eq_mul_right hP (by rw [hCP, hq])

-- ============================================================
-- (7) P | C−1 ⟺ q_P(b) ≡ 1 (mod P)  (при full T = P−1: «P|C−1 ⟺ q−1 кратно P»)
-- ============================================================

/-- (7) Для циклического числа C (C·P = b^{P−1}−1, C > 0, b ≥ 2, P ≥ 2) при
P | b^{P−1}−1: P | C−1 ⟺ qP b P ≡ 1 [MOD P].
Доказательство: (6) даёт C = qP b P, т.е. «C−1 = q−1»; для q = C ≥ 1
P | q−1 ⟺ q ≡ 1 (mod P) (Nat.modEq_iff_dvd': 1 ≡ q [MOD P] ↔ P | q−1). ∎ -/
theorem C_dvd_iff_qP_one (b P C : ℕ) (hB : 1 < b) (hP1 : 1 < P)
    (hCP : C * P = b ^ (P - 1) - 1) (hdvd : P ∣ b ^ (P - 1) - 1) :
    P ∣ C - 1 ↔ qP b P ≡ 1 [MOD P] := by
  have hPpos : 0 < P := by omega
  -- C > 0 (b^{P−1} − 1 ≥ 1 при b ≥ 2, P ≥ 2 ⟹ C·P ≥ 1 ⟹ C ≥ 1):
  have hpow2 : 2 ≤ b ^ (P - 1) := by
    have hdec : P - 1 = (P - 2) + 1 := by omega
    rw [hdec, pow_succ]
    have h1 : 1 ≤ b ^ (P - 2) := by
      have : 0 < b ^ (P - 2) := by positivity
      omega
    have hm : 1 * b ≤ b ^ (P - 2) * b := Nat.mul_le_mul_right b h1
    calc
      2 ≤ b := by omega
      _ = 1 * b := by simp
      _ ≤ b ^ (P - 2) * b := hm
  have hRpos : 0 < b ^ (P - 1) - 1 := by omega
  have hCPpos : 0 < C * P := by
    rw [hCP]
    exact hRpos
  have hCpos : 0 < C := by
    by_contra h
    have hC0 : C = 0 := by omega
    rw [hC0, zero_mul] at hCPpos
    omega
  have hC1 : 1 ≤ C := by omega
  have hCeq : C = qP b P := cyclic_eq_qP (b := b) (P := P) (C := C) hPpos hCP hdvd
  have hq1 : 1 ≤ qP b P := by
    rw [← hCeq]
    exact hC1
  calc
    P ∣ C - 1 ↔ P ∣ qP b P - 1 := by rw [hCeq]
    _ ↔ qP b P ≡ 1 [MOD P] := by
      have hmod : qP b P ≡ 1 [MOD P] ↔ P ∣ qP b P - 1 := by
        rw [Nat.ModEq.comm]
        exact Nat.modEq_iff_dvd' (a := 1) (b := qP b P) hq1
      exact hmod.symm

-- ============================================================
-- (8) ИТОГ (theorems.md §II Теорема 5, (Ч)-характеризация): для full-периода
--      T = P−1 циклическое число C — число Капрекара ⟺ частное Ферма
--      q_P(b) ≡ 1 (mod P) («слабое Вифериха»). Сборка (4)∘(5): 
--      kaprekar C b (P−1) ⟺ b^{P−1} ≡ 1+P [MOD P²] ⟺ qP b P ≡ 1 [MOD P].
-- ============================================================

/-- (8) ПОЛНЫЙ ИТОГ Теоремы 5 (Kaprekar-характеризация, форма частного
Ферма): C — циклическое число периода T = P−1 (C·P = b^{P−1}−1, C > 0,
b ≥ 2, P ≥ 2) и P | b^{P−1}−1 (в реестре — малая теорема Ферма для
простого P, P ∤ b). Тогда C число Капрекара (база b, P−1 цифр) ⟺
qP b P ≡ 1 [MOD P]. -/
theorem kaprekar_iff_qP_one (b P C : ℕ) (hB : 1 < b) (hP1 : 1 < P)
    (hC : 0 < C) (hCP : C * P = b ^ (P - 1) - 1) (hdvd : P ∣ b ^ (P - 1) - 1) :
    kaprekar C b (P - 1) ↔ qP b P ≡ 1 [MOD P] := by
  calc
    kaprekar C b (P - 1) ↔ b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] :=
      kaprekar_iff_wieferich b P C hB hP1 hC hCP
    _ ↔ qP b P ≡ 1 [MOD P] := (qP_wieferich_iff b P hB hP1 hdvd).symm

-- ============================================================
-- ЧИСЛЕННЫЕ СВИДЕТЕЛИ (КОНТРПРИМЕР): P = 13, b = 10, T = 6
-- C = (10⁶−1)/13 = 999999/13 = 76923 (1/13 имеет период 6 = (13−1)/2 —
-- 13 НЕ full reptend для b=10); 76923² = 5917147929, разбиение на 6 цифр:
-- A = 5917, B = 147929, A+B = 153846 ≠ 76923 — НЕ Капрекар; 13 ∤ 76922.
-- ============================================================

/-- 13 ∤ 76923 − 1 (76922 = 13·5917 + 1). -/
theorem witness_not_dvd_76923 : ¬ (13 : ℕ) ∣ 76923 - 1 := by
  decide

/-- КОНТРПРИМЕР: 76923 (период 1/13 в базе 10, T = 6) — НЕ число Капрекара
(по теореме (2): kaprekar ⟺ 13 | 76922, а 13 ∤ 76922). -/
theorem witness_not_kaprekar_76923 : ¬ kaprekar 76923 10 6 := by
  intro hk
  have hd : (13 : ℕ) ∣ 76923 - 1 :=
    (kaprekar_iff_dvd (C := 76923) (b := 10) (T := 6) (P := 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hk
  exact witness_not_dvd_76923 hd

/-- Свидетель (для сверки): C = 76923 = (10⁶−1)/13 (C·13 = 10⁶−1). -/
theorem witness_cyclic_76923 : 76923 * 13 = 10 ^ 6 - 1 := by
  norm_num

/-- Свидетель (для сверки): 76923² = 5917147929 = 5917·10⁶ + 147929. -/
example : 76923 ^ 2 = 5917147929 := by norm_num

example : 76923 ^ 2 = 5917 * 10 ^ 6 + 147929 := by norm_num

example : 5917 + 147929 = 153846 := by norm_num

-- ============================================================
-- ЧИСЛЕННЫЕ СВИДЕТЕЛИ (ТРИВИАЛЬНЫЙ full): P = 3, b = 2, T = 2 = P−1
-- C = (2²−1)/3 = 1 (ord_3(2) = 2 — full); 1² = 0·2² + 1, 0+1 = 1 —
-- тривиальное число Капрекара; qP 2 3 = (2²−1)/3 = 1 ≡ 1 (mod 3).
-- ============================================================

/-- Свидетель: C = 1 — число Капрекара (b=2, T=2): 1² = 0·2² + 1, 1 < 4,
0 + 1 = 1. -/
theorem witness_kaprekar_trivial_1 : kaprekar 1 2 2 := by
  refine ⟨0, 1, ?_, ?_, ?_⟩ <;> norm_num

/-- Свидетель: qP 2 3 = (2²−1)/3 = 1. -/
theorem witness_qP_2_3 : qP 2 3 = 1 := by
  decide

/-- Свидетель итога (8) для P=3, b=2 (C=1): 1 — Капрекар (b=2, T=2) ⟺
qP 2 3 ≡ 1 [MOD 3]. -/
theorem witness_small_full_qP :
    kaprekar 1 2 2 ↔ qP 2 3 ≡ 1 [MOD 3] := by
  exact kaprekar_iff_qP_one (b := 2) (P := 3) (C := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Свидетель итога (8) для P=7, b=10 (C=142857): 142857 — Капрекар
(b=10, T=6) ⟺ qP 10 7 = 142857 ≡ 1 [MOD 7]. -/
theorem witness_kaprekar_qP_142857 :
    kaprekar 142857 10 6 ↔ qP 10 7 ≡ 1 [MOD 7] := by
  exact kaprekar_iff_qP_one (b := 10) (P := 7) (C := 142857)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Kaprekar
