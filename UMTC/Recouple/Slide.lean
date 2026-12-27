module

public import UMTC.Recouple.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Sliding a strand past a vacuum state

Naturality of the braiding moves the strand across the state.
The braiding with its source is the canonical unit comparison.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open UMTC.Circuit

namespace UMTC.Recouple

universe u v

variable {M : Type u} [CategoryTheory.Category.{v} M] [MonoidalCategory M]

theorem join_eq {X Y : M} (x : 𝟙_ M ⟶ X) (y : 𝟙_ M ⟶ Y) :
    join x y = y ≫ (λ_ Y).inv ≫ x ▷ Y :=
  leftUnitor_inv_comp_tensorHom x y

theorem slide [BraidedCategory M] {T A Z : M} (x : 𝟙_ M ⟶ T) (y : 𝟙_ M ⟶ A ⊗ Z) :
    join x y ≫ (α_ T A Z).inv ≫ (β_ T A).hom ▷ Z ≫ (α_ A T Z).hom =
      y ≫ A ◁ ((λ_ Z).inv ≫ x ▷ Z) := by
  rw [join_eq, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, braiding_tensorUnit_left]
  monoidal

end UMTC.Recouple
