module

public import UMTC.Intrinsic.Closure

/-!
# Transport of the closing cap

The comparison of right duals identifies the two evaluations.
Naturality moves this comparison past the twist and the crossing.
-/

public section

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal Functor.Monoidal

namespace UMTC.Closure

universe u₁ u₂ v₁ v₂

variable {A : Type u₁} [CategoryTheory.Category.{v₁} A] [MonoidalCategory A] [RigidCategory A]
  {B : Type u₂} [CategoryTheory.Category.{v₂} B] [MonoidalCategory B] [RigidCategory B]
  [BraidedCategory A] [BalancedCategory A] [BraidedCategory B] [BalancedCategory B]
  (F : A ⥤ B) [F.Braided]
  (h : ∀ X, F.map (BalancedCategory.twist.hom.app X) = BalancedCategory.twist.hom.app (F.obj X))

include h in
private theorem cap_map (Y : A) :
    F.obj Y ◁ (F.mapRightDualIso Y).inv ≫ μ F Y (Yᘁ) ≫
      F.map (BalancedCategory.twist.hom.app Y ▷ (Yᘁ) ≫ (β_ Y (Yᘁ)).hom ≫ ε_ Y (Yᘁ)) ≫
      Functor.OplaxMonoidal.η F =
    BalancedCategory.twist.hom.app (F.obj Y) ▷ (F.obj Y)ᘁ ≫
      (β_ (F.obj Y) (F.obj Y)ᘁ).hom ≫ ε_ (F.obj Y) (F.obj Y)ᘁ := by
  simp only [Functor.map_comp, Category.assoc]
  erw [← μ_natural_left_assoc, h, Functor.LaxBraided.braided_assoc,
    ← F.mapRightDualIso_hom_whiskerRight_evaluation,
    whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rfl

include h in
/-- A balanced braided functor preserves the closure after identifying the duals. -/
theorem close_map (X Y : A) :
    frame F X Y ≫ F.map (closeLeg X Y) = closeLeg (F.obj X) (F.obj Y) := by
  unfold frame closeLeg
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, associativity_assoc,
    associator_naturality_right_assoc, ← μ_natural_right_assoc,
    map_rightUnitor, μ_δ_assoc, ← cap_map F h Y]
  simp only [whiskerLeft_comp, Category.assoc]

end UMTC.Closure
