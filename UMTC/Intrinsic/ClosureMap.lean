module

public import UMTC.Intrinsic.Closure
import UMTC.Intrinsic.ClosureCup
import UMTC.Intrinsic.ClosureCap

/-!
# Preservation of the ribbon partial trace

The dual comparison identifies the open strands. The intertwining equation
for the central coupon then gives the same closed diagram in either category.
-/

public section

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

namespace UMTC.Closure

universe u₁ u₂ v₁ v₂

variable {A : Type u₁} [CategoryTheory.Category.{v₁} A] [MonoidalCategory A] [RigidCategory A]
  {B : Type u₂} [CategoryTheory.Category.{v₂} B] [MonoidalCategory B] [RigidCategory B]

@[reassoc]
theorem frame_map (F : A ⥤ B) [F.Monoidal] (X Y : A)
    (f : X ⊗ Y ⟶ X ⊗ Y) (g : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y)
    (h : μ F X Y ≫ F.map f = g ≫ μ F X Y) :
    frame F X Y ≫ F.map (f ▷ (Yᘁ)) = g ▷ ((F.obj Y)ᘁ) ≫ frame F X Y := by
  rw [frame, Category.assoc, Category.assoc, ← μ_natural_left, ← comp_whiskerRight_assoc,
    h, comp_whiskerRight_assoc, whisker_exchange_assoc]

variable [BraidedCategory A] [BalancedCategory A] [BraidedCategory B] [BalancedCategory B]
  (F : A ⥤ B) [F.Braided]
  (ht : ∀ X, F.map (BalancedCategory.twist.hom.app X) =
    BalancedCategory.twist.hom.app (F.obj X))

include ht in
/-- A balanced braided functor identifies the two closures of corresponding coupons. -/
theorem map_partialTrace (X Y : A) (f : X ⊗ Y ⟶ X ⊗ Y)
    (g : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y)
    (h : μ F X Y ≫ F.map f = g ≫ μ F X Y) :
    F.map (partialTrace X Y f) = partialTrace (F.obj X) (F.obj Y) g := by
  rw [partialTrace, partialTrace, F.map_comp, F.map_comp, open_map, Category.assoc,
    frame_map_assoc F X Y f g h, close_map F ht]

include ht in
theorem map_doubleBraiding (X Y : A) :
    F.map (partialTrace X Y ((β_ X Y).hom ≫ (β_ Y X).hom)) =
      partialTrace (F.obj X) (F.obj Y)
        ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) := by
  apply map_partialTrace F ht
  rw [F.map_comp, Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided, Category.assoc]

/-- Intertwiners of the two coupons intertwine their partial traces. -/
theorem partialTrace_naturality {X Y Z : A} (u : X ⟶ Y)
    (f : X ⊗ Z ⟶ X ⊗ Z) (g : Y ⊗ Z ⟶ Y ⊗ Z) (h : u ▷ Z ≫ g = f ≫ u ▷ Z) :
    u ≫ partialTrace Y Z g = partialTrace X Z f ≫ u := by
  simp only [partialTrace, openLeg, closeLeg, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

end UMTC.Closure
