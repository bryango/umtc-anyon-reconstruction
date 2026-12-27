module

public import UMTC.Foundation.Spin
public import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A Hopf loop about a tensor product

Expand the two crossings by the hexagons. Cyclicity puts the loop about
the last tensor factor next to its own closure. The resulting local scalar
then multiplies the Hopf trace on the other two factors.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace UMTC.Foundation

universe u v

variable {C : Type u} [CategoryTheory.Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C]

/-- An extra strand on the left passes unchanged through a right partial trace. -/
theorem partial_whisker_left (X Y Z : C) (f : Y ⊗ Z ⟶ Y ⊗ Z) :
    Closure.partialTrace (X ⊗ Y) Z ((α_ X Y Z).hom ≫ X ◁ f ≫ (α_ X Y Z).inv) =
      X ◁ Closure.partialTrace Y Z f := by
  unfold Closure.partialTrace Closure.openLeg Closure.closeLeg
  monoidal

/-- An endomorphism on the remaining factor slides past the closing cap. -/
theorem partial_comp_whisker {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) (g : X ⟶ X) :
    Closure.partialTrace X Y (f ≫ g ▷ Y) = Closure.partialTrace X Y f ≫ g := by
  simp only [Closure.partialTrace, Closure.closeLeg, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable [RibbonCategory C]

private theorem hopf_reorder (X Y Z : C) :
    TauCeti.trace ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) =
      TauCeti.trace (((α_ Y X Z).hom ≫
        Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫ (α_ Y X Z).inv) ≫
        ((β_ Y X).hom ≫ (β_ X Y).hom) ▷ Z) := by
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [TauCeti.trace_comm (α_ X Y Z).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [TauCeti.trace_comm ((β_ X Y).hom ▷ Z)]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A scalar meridian about the last strand factors out of the Hopf trace. -/
theorem trace_monodromy_tensor (X Y Z : C) (z : ℂ)
    (hz : Closure.partialTrace X Z ((β_ X Z).hom ≫ (β_ Z X).hom) = z • 𝟙 X) :
    TauCeti.trace ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) =
      z • TauCeti.trace ((β_ X Y).hom ≫ (β_ Y X).hom) := by
  rw [hopf_reorder, trace_partial, partial_comp_whisker, partial_whisker_left, hz,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
    TauCeti.trace_smul, TauCeti.trace_comm]

end UMTC.Foundation
