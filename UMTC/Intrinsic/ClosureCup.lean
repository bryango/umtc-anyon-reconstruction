module

public import UMTC.Intrinsic.Closure

/-!
# Transporting the opening cup

The comparison of right duals identifies the transported coevaluation
with the chosen coevaluation in the target category.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

namespace UMTC.Closure

universe u₁ v₁ u₂ v₂

variable {A : Type u₁} {B : Type u₂}
  [CategoryTheory.Category.{v₁} A] [CategoryTheory.Category.{v₂} B]
  [MonoidalCategory A] [MonoidalCategory B] [RigidCategory A] [RigidCategory B]

theorem open_map (F : A ⥤ B) [F.Monoidal] (X Y : A) :
    F.map (openLeg X Y) = openLeg (F.obj X) (F.obj Y) ≫ frame F X Y := by
  simp only [openLeg, frame, Functor.map_comp, map_rightUnitor_inv,
    map_whiskerLeft, map_associator_inv, Category.assoc, μ_δ_assoc]
  conv_rhs => rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    F.coevaluation_whiskerLeft_mapRightDualIso_inv]
  simp only [whiskerLeft_comp, Category.assoc]

end UMTC.Closure
