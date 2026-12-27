module

public import UMTC.Circuit.State
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Reordering tensor products of vacuum states

A braiding of entire blocks exchanges their states without a phase,
since both states start at the tensor unit.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open UMTC.Circuit

namespace UMTC.Wiring

universe u v

variable {M : Type u} [CategoryTheory.Category.{v} M] [MonoidalCategory M]
  {X Y Z W : M}

theorem join_map (x : 𝟙_ M ⟶ X) (y : 𝟙_ M ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ W) :
    join x y ≫ (f ⊗ₘ g) = join (x ≫ f) (y ≫ g) := by
  rw [join, CategoryTheory.Category.assoc, tensorHom_comp_tensorHom]
  rfl

theorem join_assoc (x : 𝟙_ M ⟶ X) (y : 𝟙_ M ⟶ Y) (z : 𝟙_ M ⟶ Z) :
    join (join x y) z ≫ (α_ X Y Z).hom = join x (join y z) := by
  unfold join
  monoidal

theorem join_left (x : 𝟙_ M ⟶ X) :
    join (𝟙 (𝟙_ M)) x ≫ (λ_ X).hom = x := by
  unfold join
  monoidal

theorem join_right (x : 𝟙_ M ⟶ X) :
    join x (𝟙 (𝟙_ M)) ≫ (ρ_ X).hom = x := by
  unfold join
  monoidal

theorem join_braid [BraidedCategory M] (x : 𝟙_ M ⟶ X) (y : 𝟙_ M ⟶ Y) :
    join x y ≫ (β_ X Y).hom = join y x := by
  rw [join, CategoryTheory.Category.assoc, braiding_naturality, braiding_tensorUnit_left]
  unfold join
  monoidal

end UMTC.Wiring
