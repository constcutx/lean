import Mathlib
import cyclo_bridge
import cyclo_bridge2

open Polynomial Finset

noncomputable section

namespace CycloBridge

-- Аудит cyclo_bridge2: аксиомы главных теорем (должны быть только стандартные
-- propext / Classical.choice / Quot.sound — НЕ sorryAx).
#print axioms CycloBridge.sum_nthRoots_pow
#print axioms CycloBridge.sum_primitiveRoots_pow
#print axioms CycloBridge.sub_inv_mul_Lp
#print axioms CycloBridge.key_mul_C
#print axioms CycloBridge.mulStatement_general
#print axioms CycloBridge.bridge_general
#print axioms CycloBridge.bridge_all
#print axioms CycloBridge.showcase_15

-- Контрольные типы главных теорем (витрина «сигнатуры закрытия»)
#check @CycloBridge.bridge_all
#check @CycloBridge.mul_all
#check @CycloBridge.bridge_general

end CycloBridge
