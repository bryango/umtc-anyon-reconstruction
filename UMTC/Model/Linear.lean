module

public import UMTC.Model.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Bilinearity of tensor products

For a fixed fusion index, tensoring two arrows multiplies their matrix
entries. Thus tensoring on either side preserves sums and complex scalars.
-/

public section

open CategoryTheory

namespace UMTC.Model

variable {C : UMTC.Category}

instance : MonoidalPreadditive (Obj C) where
  whiskerLeft_zero {X Y Z} := by
    change tensorMap (𝟙 X) (0 : Y ⟶ Z) = 0
    apply hom_ext
    intro p q
    simp only [entry_tensorMap, entry_zero, mul_zero, ite_self]
  zero_whiskerRight {X Y Z} := by
    change tensorMap (0 : Y ⟶ Z) (𝟙 X) = 0
    apply hom_ext
    intro p q
    simp only [entry_tensorMap, entry_zero, zero_mul, ite_self]
  whiskerLeft_add {X _ _} f g := by
    change tensorMap (𝟙 X) (f + g) = tensorMap (𝟙 X) f + tensorMap (𝟙 X) g
    apply hom_ext
    intro p q
    simp only [entry_tensorMap, entry_add, mul_add]
    split <;> simp
  add_whiskerRight {X _ _} f g := by
    change tensorMap (f + g) (𝟙 X) = tensorMap f (𝟙 X) + tensorMap g (𝟙 X)
    apply hom_ext
    intro p q
    simp only [entry_tensorMap, entry_add, add_mul]
    split <;> simp

instance : MonoidalLinear ℂ (Obj C) where
  whiskerLeft_smul X _ _ r f := by
    change tensorMap (𝟙 X) (r • f) = r • tensorMap (𝟙 X) f
    apply hom_ext
    intro p q
    simp only [entry_tensorMap, entry_smul, mul_ite, mul_zero, mul_left_comm r]
  smul_whiskerRight r _ _ f X := by
    change tensorMap (r • f) (𝟙 X) = r • tensorMap f (𝟙 X)
    apply hom_ext
    intro p q
    simp only [entry_tensorMap, entry_smul, mul_ite, mul_zero, mul_assoc]

end UMTC.Model
