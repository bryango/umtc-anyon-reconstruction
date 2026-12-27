module

public import UMTC.BraidColor.Crossing
public import UMTC.Foundation.Braid

/-!
# Naturality of a colored crossing

Embedding the two colors into the generator commutes with a crossing
provided that their inclusions are exchanged at the target.
For a negative crossing, unitarity identifies its adjoint with its inverse.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace UMTC.UnitaryModularCategory

theorem coloredLast_natural (C : UnitaryModularCategory) {X Y A B : C.Carrier}
    (i : X ⟶ Y) (a : A ⟶ C.braidGenerator) (b : B ⟶ C.braidGenerator) (neg : Bool) :
    ((i ⊗ₘ a) ⊗ₘ b) ≫ C.braidSigned Y neg =
      C.coloredLast X A B neg ≫ ((i ⊗ₘ b) ⊗ₘ a) := by
  cases neg <;>
    simp only [coloredLast, braidSigned, Bool.false_eq_true, ↓reduceIte, braidLast,
      dagger_comp, dagger_associator_inv, dagger_associator_hom, dagger_whiskerLeft,
      Iso.dagger_hom_eq_inv_of_isUnitary _ (C.A.braid_unitary _ _), Category.assoc]
  · rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, braiding_naturality,
      ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality]
  · rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, braiding_inv_naturality,
      ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality]

end UMTC.UnitaryModularCategory
