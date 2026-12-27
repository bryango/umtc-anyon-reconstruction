module

public import UMTC.Model.Bend
public import UMTC.Model.FirstSnake
public import UMTC.Model.Snake
public import UMTC.Model.Twist
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon

/-!
# Rigidity and the ribbon condition

Bending distinguishes endomorphisms of the conjugate object.
The first zigzag therefore gives the second.
The twist slides across a cup because a simple and its dual have the same spin.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

@[instance_reducible] def dualPair (X : Obj C) : ExactPairing X (dual X) where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' :=
    second_snake X (dual X) (cup X) (cap X) (first_snake X) (cup_injective X (dual X))
  evaluation_coevaluation' := first_snake X

instance : RigidCategory (Obj C) where
  rightDual X := { rightDual := dual X, exact := dualPair X }
  leftDual X := {
    leftDual := dual X
    exact := Eq.mp (congrArg (ExactPairing (dual X)) (dual_dual X)) (dualPair (dual X)) }

theorem cup_twist (X : Obj C) :
    cup X ≫ X ◁ twistMap (dual X) = cup X ≫ twistMap X ▷ dual X := by
  change cup X ≫ tensorMap (𝟙 X) (twistMap (dual X)) =
    cup X ≫ tensorMap (twistMap X) (𝟙 (dual X))
  apply hom_ext
  intro u q
  rw [entry_comp, entry_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [entry_cup]
  split
  · rename_i he
    have hx : p.y = p.x := congrArg Pair.y he
    rw [entry_tensorMap, entry_tensorMap, entry_twistMap, entry_twistMap,
      entry_id, entry_id, dual_grade, C.coherent.ribbon.twist_dual, hx]
    split_ifs <;> simp
  · simp

instance : RibbonCategory (Obj C) where
  twist_rightDual X := by
    apply cup_injective X (dual X)
    exact (cup_twist X).trans (coevaluation_comp_rightAdjointMate (twistMap X)).symm

end UMTC.Model
