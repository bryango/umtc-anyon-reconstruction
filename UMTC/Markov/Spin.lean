module

public import UMTC.Markov.Basic
public import UMTC.Calculus.RibbonTrace
import UMTC.Model.Linear
import UMTC.Model.Summands
import UMTC.Probe.Trace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closing the stabilization crossing

The partial trace of a self-braiding is the twist. The negative crossing
gives the adjoint twist. On a simple strand this contributes a single
power of its spin.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Markov

variable {C : UMTC.Category}

private theorem partial_whisker (X Y Z : Obj C) (g : Y ⊗ Z ⟶ Y ⊗ Z) :
    partialTrace (X ⊗ Y) Z ((α_ X Y Z).hom ≫ X ◁ g ≫ (α_ X Y Z).inv) =
      X ◁ partialTrace Y Z g := by
  rw [partialTrace_ribbon, partialTrace_ribbon]
  monoidal

private theorem partial_dagger (Y Z : Obj C) (g : Y ⊗ Z ⟶ Y ⊗ Z) :
    partialTrace Y Z (dagger g) = dagger (partialTrace Y Z g) := by
  simp only [partialTrace, dagger_comp, dagger_whiskerRight, dagger_dagger, Category.assoc]

/-- The last crossing in a stabilization closes to a signed twist. -/
theorem spin_general (C : UMTC.Category) (X Y : Obj C) (neg : Bool) (f : X ⊗ Y ⟶ X ⊗ Y) :
    qtrace (f ▷ Y ≫ (α_ X Y Y).hom ≫ X ◁ (if neg then (β_ Y Y).inv else (β_ Y Y).hom) ≫
      (α_ X Y Y).inv) =
      qtrace (f ≫ X ◁ (if neg then dagger (twistMap Y) else twistMap Y)) := by
  rw [qtrace_partialTrace_comp, partial_whisker]
  cases neg
  · simp only [Bool.false_eq_true, ite_false, partialTrace_spin]
  · rw [ite_eq_left rfl, ite_eq_left rfl, show (β_ Y Y).inv = dagger (β_ Y Y).hom from rfl,
      partial_dagger, partialTrace_spin]

private theorem simple_twist (C : UMTC.Category) (a : C.Label) (neg : Bool) :
    (if neg then dagger (twistMap (simple C a)) else twistMap (simple C a)) =
      C.twist a ^ sign neg • 𝟙 (simple C a) := by
  have h : twistMap (simple C a) = C.twist a • 𝟙 (simple C a) := by
    rw [simple_scalar (twistMap (simple C a)), entry_twistMap, ite_eq_left rfl]
    rfl
  rw [h]
  cases neg
  · simp [sign]
  · have hi : (C.twist a)⁻¹ = star (C.twist a) :=
      inv_eq_of_mul_eq_one_right (C.coherent.ribbon.twist_unitary a)
    simp only [sign, ite_true, zpow_neg_one, hi, dagger_smul, dagger_id]

/-- A simple final strand multiplies the closed trace by its signed spin. -/
theorem spin (C : UMTC.Category) (X : Obj C) (a : C.Label) (neg : Bool)
    (f : X ⊗ simple C a ⟶ X ⊗ simple C a) :
    let Y := simple C a
    qtrace (f ▷ Y ≫ (α_ X Y Y).hom ≫ X ◁ (if neg then (β_ Y Y).inv else (β_ Y Y).hom) ≫
      (α_ X Y Y).inv) = C.twist a ^ sign neg * qtrace f := by
  dsimp only
  rw [spin_general, simple_twist, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.comp_smul, Category.comp_id, qtrace_smul]

end UMTC.Markov
