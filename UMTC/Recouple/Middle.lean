module

public import UMTC.Recouple.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Interchanging the two internal edges

The dual pairs carrying the internal labels can be crossed freely
when a cap at one end and its adjoint at the other close the pairs.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti
open UMTC.Circuit

namespace UMTC.Recouple

universe u v

variable {M : Type u} [CategoryTheory.Category.{v} M] [MonoidalCategory M]
  [BraidedCategory M] {X Y E F : M}

private theorem close_crossing (e : E ⟶ 𝟙_ M) (f : 𝟙_ M ⟶ F) :
    E ◁ f ≫ (β_ E F).hom ≫ F ◁ e = ((ρ_ E).hom ≫ e) ≫ (f ≫ (ρ_ F).inv) := by
  rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, ← whisker_exchange f e]
  monoidal

variable [DaggerCategory M] [DaggerMonoidalCategory M]

theorem middle (x : 𝟙_ M ⟶ X ⊗ E) (y : 𝟙_ M ⟶ Y ⊗ F)
    (e : E ⟶ 𝟙_ M) (f : F ⟶ 𝟙_ M) (g : X ⟶ Y) :
    join x (dagger f) ≫ (α_ X E F).hom ≫ (g ⊗ₘ (β_ E F).hom) ≫
      (α_ Y F E).inv ≫ dagger (join y (dagger e)) =
    (x ≫ X ◁ e ≫ (ρ_ X).hom) ≫ g ≫ dagger (y ≫ Y ◁ f ≫ (ρ_ Y).hom) := by
  simp only [join, dagger_comp, dagger_leftUnitor_inv, dagger_tensorHom, dagger_dagger,
    dagger_whiskerLeft, dagger_rightUnitor_hom]
  rw [tensorHom_def x _, tensorHom_def' (dagger y) e]
  simp only [CategoryTheory.Category.assoc]
  rw [associator_naturality_right_assoc, ← associator_inv_naturality_right_assoc,
    whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc,
    CategoryTheory.Category.assoc _ (β_ E F).hom, close_crossing,
    ← whiskerLeft_comp_tensorHom, tensorHom_def g]
  monoidal

end UMTC.Recouple
