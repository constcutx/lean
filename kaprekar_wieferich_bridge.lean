import Mathlib
import kaprekar_lean
import zsigmondy_lean

-- ============================================================
-- kaprekar_wieferich_bridge.lean — МОСТ: КАПРЕКАР ⟷ СЛАБОЕ ВАЙФЕРИХА
-- (theorems.md §II Теорема 5; namespace KaprekarWieferich; 08.09.2026)
--
-- СВЯЗЫВАЕТ ДВЕ ФОРМАЛИЗАЦИИ ОДНОЙ ЭКВИВАЛЕНТНОСТИ:
--   • Kaprekar-сторона (kaprekar_lean.lean, namespace Kaprekar):
--       kaprekar_iff_wieferich : kaprekar C b (P−1) ↔ b^{P−1} ≡ 1+P [MOD P²]
--     (для циклического C: C·P = b^{P−1}−1, C > 0, b ≥ 2, P ≥ 2);
--   • ZMod-сторона (zsigmondy_lean.lean, namespace ZsigLean):
--       def WeakWieferich (p b) := (b : ZMod (p·p))^{p−1} = (1+p : ZMod (p·p)).
--
-- СОДЕРЖИМОЕ (0 sorry/axiom):
--   (1) modEq_wieferich_iff_zmod: мост Nat.ModEq ↔ ZMod:
--       b^{P−1} ≡ 1+P [MOD P²] ⟺ (b : ZMod (P·P))^{P−1} = (1+P : ZMod (P·P))
--       (через ZMod.natCast_eq_natCast_iff: ↑a = ↑b ↔ a ≡ b [MOD c];
--       «1+P» в ZMod раскрыт в ↑(1+P) через Nat.cast_add/cast_one);
--   (2) kaprekar_wieferich_bridge: kaprekar C b (P−1) ↔ ZsigLean.WeakWieferich P b
--       (сборка (1) ∘ Kaprekar.kaprekar_iff_wieferich; те же гипотезы);
--   (3) свидетели P = 7, b = 10 (C₁ = 142857 = (10⁶−1)/7):
--       10⁶ ≡ 1+7 [MOD 7²] (decide), (10 : ZMod 49)⁶ = 1+7
--       (decide), WeakWieferich 7 10, и полная связка
--       kaprekar 142857 10 6 ↔ WeakWieferich 7 10.
-- ============================================================

namespace KaprekarWieferich

-- ============================================================
-- (1) МОСТ Nat.ModEq ↔ ZMod
-- ============================================================

/-- Промежуточный мост в «каст-форме»: b^{P−1} ≡ 1+P [MOD P²] ⟺
↑(b^{P−1}) = ↑(1+P) в ZMod (P·P). Это прямое применение
ZMod.natCast_eq_natCast_iff (с P² = P·P). -/
theorem modEq_wieferich_iff_zmod_cast (P b : ℕ) :
    b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] ↔
      ((b ^ (P - 1) : ℕ) : ZMod (P * P)) = ((1 + P : ℕ) : ZMod (P * P)) := by
  rw [show P ^ 2 = P * P by rw [pow_two]]
  exact (ZMod.natCast_eq_natCast_iff (a := b ^ (P - 1)) (b := 1 + P) (c := P * P)).symm

/-- (1) МОСТ (форма слабого Вайфериха в ZMod): b^{P−1} ≡ 1+P [MOD P²] ⟺
(b : ZMod (P·P))^{P−1} = (1+P : ZMod (P·P)).
Доказательство: степень (b : ZMod)^{P−1} — это ↑(b^{P−1}) (Nat.cast_pow),
а (1+P : ZMod) — это ↑(1+P) (сложение кастов = каст суммы, simp), после чего
применяем ZMod.natCast_eq_natCast_iff (modEq_wieferich_iff_zmod_cast). ∎ -/
theorem modEq_wieferich_iff_zmod (P b : ℕ) :
    b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] ↔
      (b : ZMod (P * P)) ^ (P - 1) = (1 + P : ZMod (P * P)) := by
  rw [show P ^ 2 = P * P by rw [pow_two]]
  calc
    b ^ (P - 1) ≡ 1 + P [MOD P * P] ↔
        ((b ^ (P - 1) : ℕ) : ZMod (P * P)) = ((1 + P : ℕ) : ZMod (P * P)) := by
      exact (ZMod.natCast_eq_natCast_iff (a := b ^ (P - 1)) (b := 1 + P) (c := P * P)).symm
    _ ↔ (b : ZMod (P * P)) ^ (P - 1) = (1 + P : ZMod (P * P)) := by
      rw [Nat.cast_pow]
      rw [show ((1 + P : ℕ) : ZMod (P * P)) = (1 + P : ZMod (P * P)) by simp]

/-- Мост в терминах определения ZsigLean.WeakWieferich: b^{P−1} ≡ 1+P [MOD P²]
⟺ WeakWieferich P b (определение раскрыто, далее modEq_wieferich_iff_zmod). -/
theorem modEq_wieferich_iff_weak_wieferich (P b : ℕ) :
    b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] ↔ ZsigLean.WeakWieferich P b := by
  unfold ZsigLean.WeakWieferich
  exact modEq_wieferich_iff_zmod P b

/-- Обратная запись моста (удобна для применения справа налево). -/
theorem weak_wieferich_iff_modeq (P b : ℕ) :
    ZsigLean.WeakWieferich P b ↔ b ^ (P - 1) ≡ 1 + P [MOD P ^ 2] :=
  (modEq_wieferich_iff_weak_wieferich P b).symm

-- ============================================================
-- (2) ИТОГОВЫЙ МОСТ: KAPREKAR ⟷ WEAK WIEFERICH (ZMod-форма)
-- ============================================================

/-- (2) МОСТ Kaprekar ⟷ слабое Вайфериха (theorems.md §II Теорема 5):
для циклического числа C (C·P = b^{P−1}−1, C > 0, b ≥ 2, P ≥ 2):
число Капрекара (база b, период T = P−1) ⟺ ZsigLean.WeakWieferich P b,
т.е. (b : ZMod (P·P))^{P−1} = (1+P : ZMod (P·P)).
Сборка: Kaprekar.kaprekar_iff_wieferich (Nat.ModEq-форма) + мост (1). ∎ -/
theorem kaprekar_wieferich_bridge (b P C : ℕ) (hB : 1 < b) (hP1 : 1 < P)
    (hC : 0 < C) (hCP : C * P = b ^ (P - 1) - 1) :
    Kaprekar.kaprekar C b (P - 1) ↔ ZsigLean.WeakWieferich P b := by
  rw [Kaprekar.kaprekar_iff_wieferich b P C hB hP1 hC hCP]
  exact modEq_wieferich_iff_weak_wieferich P b

-- ============================================================
-- (3) СВИДЕТЕЛИ: P = 7, b = 10, C₁ = 142857
-- 142857·7 = 10⁶−1; 10⁶ = 49·20408 + 8 = 49·20408 + (1+7);
-- (10 : ZMod 49)⁶ = 1+7; 142857 — число Капрекара (b=10, T=6).
-- ============================================================

/-- Свидетель (Nat-форма): 10⁶ ≡ 1+7 [MOD 7²] (10⁶ mod 49 = 8 = 1+7). -/
theorem witness_modeq_7_10 : 10 ^ 6 ≡ 1 + 7 [MOD 7 ^ 2] := by
  decide

/-- Свидетель (ZMod-форма): (10 : ZMod 49)⁶ = 1+7. -/
theorem witness_zmod_7_10 : (10 : ZMod (7 * 7)) ^ 6 = (1 + 7 : ZMod (7 * 7)) := by
  decide

/-- Свидетель слабого Вайфериха: WeakWieferich 7 10 (10⁶ ≡ 1+7 в ZMod 49). -/
theorem witness_weak_wieferich_7_10 : ZsigLean.WeakWieferich 7 10 := by
  unfold ZsigLean.WeakWieferich
  decide

/-- Свидетель моста (1) для P=7, b=10: Nat.ModEq-форма ⟺ ZMod-форма. -/
theorem witness_bridge_modeq_zmod_7_10 :
    (10 ^ (7 - 1) ≡ 1 + 7 [MOD 7 ^ 2]) ↔
      ((10 : ZMod (7 * 7)) ^ (7 - 1) = (1 + 7 : ZMod (7 * 7))) := by
  exact modEq_wieferich_iff_zmod (P := 7) (b := 10)

/-- Свидетель полной связки: 142857 — число Капрекара (b=10, T=6) ⟺
WeakWieferich 7 10 (142857 = (10⁶−1)/7 — циклическое число). -/
theorem witness_kaprekar_weak_wieferich_142857 :
    Kaprekar.kaprekar 142857 10 6 ↔ ZsigLean.WeakWieferich 7 10 := by
  simpa using
    (kaprekar_wieferich_bridge (b := 10) (P := 7) (C := 142857)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))

-- ============================================================
-- СВОДКА КЛЮЧЕВЫХ ФОРМУЛИРОВОК (для сверки в #check-отчётах):
--   Kaprekar.kaprekar_iff_wieferich : kaprekar C b (P−1)
--       ↔ b^{P−1} ≡ 1+P [MOD P²]
--   modEq_wieferich_iff_zmod : b^{P−1} ≡ 1+P [MOD P²]
--       ↔ (b : ZMod (P·P))^{P−1} = (1+P : ZMod (P·P))
--   kaprekar_wieferich_bridge : kaprekar C b (P−1)
--       ↔ ZsigLean.WeakWieferich P b
-- ============================================================

end KaprekarWieferich
