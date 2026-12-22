import Mathlib
import lps_pilot
import lps2
import lps3
import lps4

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot LPS2 LPS3 LPS4

namespace LPS5Probe

set_option maxRecDepth 1000000

set_option maxHeartbeats 8000000

set_option synthInstance.maxSize 4096

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩


/-- Проверка ЯДРОМ: нет 4-цикла у X^{5,13} в форме префиксных ключей.
Слово из 4 букв с тривиальным ключом-произведением обязательно
имеет совпадающую пару префиксных ключей (т.е. повтор вершины). -/
theorem no4_513 (a b c d : Fin 6) :
    key13 (wordMat13 [a, b, c, d]) = key13 (wordMat13 ([] : List (Fin 6))) →
    (key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c])) := by
  revert a b c d
  decide

/-- Проверка ЯДРОМ: нет 6-цикла у X^{5,13} в форме префиксных ключей.
Слово из 6 букв с тривиальным ключом-произведением обязательно
имеет совпадающую пару префиксных ключей (т.е. повтор вершины). -/
theorem no6_513 (a b c d e f : Fin 6) :
    key13 (wordMat13 [a, b, c, d, e, f]) = key13 (wordMat13 ([] : List (Fin 6))) →
    (key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a, b, c]) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 [a, b, c]) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a, b, c, d]) = key13 (wordMat13 [a, b, c, d, e])) := by
  revert a b c d e f
  decide


end LPS5Probe
