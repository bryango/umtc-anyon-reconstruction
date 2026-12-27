module

public import UMTC.Intrinsic.Closure
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Spin and statistics in a ribbon category

Closing one strand of a positive crossing gives the twist. Taking the
remaining trace identifies the closed self-crossing with a twisted loop.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace UMTC.Foundation

universe u v

variable {C : Type u} [CategoryTheory.Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C]

private theorem slide (X Z : C) [ExactPairing X Z] (d : X ⊗ Z ⟶ 𝟙_ C) :
    (ρ_ X).inv ≫ X ◁ η_ X Z ≫ (α_ X X Z).inv ≫ (β_ X X).hom ▷ Z ≫
      (α_ X X Z).hom ≫ X ◁ d ≫ (ρ_ X).hom =
    tensorLeftHomEquiv X X Z (𝟙_ C) ((β_ X Z).inv ≫ d) ≫ (ρ_ X).hom := by
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  symm
  rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    ← rightUnitor_inv_braiding_assoc, ← braiding_naturality_right_assoc,
    braiding_tensor_right_hom_assoc]
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_comp, CategoryTheory.Category.assoc,
    whiskerLeft_hom_inv_assoc]

private theorem close (X Z : C) [ExactPairing X Z] (θ : X ⟶ X) :
    tensorLeftHomEquiv X X Z (𝟙_ C) ((β_ X Z).inv ≫ θ ▷ Z ≫ (β_ X Z).hom ≫ ε_ X Z) ≫
      (ρ_ X).hom = θ := by
  let _ : HasLeftDual Z := { leftDual := X, exact := inferInstance }
  have he : tensorLeftHomEquiv X X Z (𝟙_ C) (Z ◁ θ ≫ ε_ X Z) = θ ≫ (ρ_ X).inv :=
    tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Y := X) (Z := Z) θ
  rw [braiding_naturality_left_assoc, Iso.inv_hom_id_assoc, he,
    CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id]

variable [RigidCategory C] [BalancedCategory C]

/-- The positive curl is the specified twist. -/
theorem partial_braid (X : C) :
    Closure.partialTrace X X (β_ X X).hom = BalancedCategory.twist.hom.app X := by
  simp only [Closure.partialTrace, Closure.openLeg, Closure.closeLeg, CategoryTheory.Category.assoc]
  rw [slide]
  exact close X (Xᘁ) (BalancedCategory.twist.hom.app X)

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable [RibbonCategory C]

/-- Closing the last strand first computes the same spherical trace. -/
theorem trace_partial {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    TauCeti.trace f = TauCeti.trace (Closure.partialTrace X Y f) := by
  rw [trace_eq_rightTrace, trace_eq_rightTrace, rightTrace_tensorObj,
    pivotalExactPairing_evaluation, pivotalOfBalanced_pivotalIsoApp_hom, comp_whiskerRight]
  simp only [Closure.partialTrace, Closure.openLeg, Closure.closeLeg, Functor.id_obj,
    CategoryTheory.Category.assoc, drinfeldIso_hom_comp_evaluation]

/-- The trace of the self-braiding is the trace of the twist. -/
theorem trace_braid (X : C) :
    TauCeti.trace (β_ X X).hom = TauCeti.trace (BalancedCategory.twist.hom.app X) := by
  rw [trace_partial, partial_braid]

end UMTC.Foundation
