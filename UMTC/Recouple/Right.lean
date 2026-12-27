module

public import UMTC.Recouple.Maps
public import UMTC.Recouple.Leg
public import UMTC.Recouple.Slide
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closing the right fusion tree

Slide the spectator across the bent vertex.
The exposed dual pair closes by the zigzag identity on the second strand.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model UMTC.Circuit

namespace UMTC.Recouple

variable {C : UMTC.Category}

private theorem join_comp_right {X Y Z : Obj C} (x : 𝟙_ (Obj C) ⟶ X)
    (y : 𝟙_ (Obj C) ⟶ Y) (f : Y ⟶ Z) :
    join x y ≫ X ◁ f = join x (y ≫ f) := by
  rw [join, CategoryTheory.Category.assoc, tensorHom_comp_whiskerLeft, join]

theorem right_close {H F A D' : Obj C} (f : F ⟶ H) (y : 𝟙_ (Obj C) ⟶ (A ⊗ F) ⊗ D') :
    join (cup F ≫ f ▷ dual F) y ≫ rightMap H (dual F) A F D' ≫
      ((A ⊗ H) ⊗ D') ◁ cap F ≫ (ρ_ ((A ⊗ H) ⊗ D')).hom =
    y ≫ (A ◁ f) ▷ D' := by
  unfold rightMap
  simp only [CategoryTheory.Category.assoc]
  rw [reassoc_of% join_comp_right, reassoc_of% slide]
  calc
    _ = (y ≫ (α_ A F D').hom) ≫
        A ◁ ((λ_ (F ⊗ D')).inv ≫ (cup F ≫ f ▷ dual F) ▷ (F ⊗ D') ≫
          pullMap H (dual F) F D' ≫ (H ⊗ D') ◁ cap F ≫ (ρ_ (H ⊗ D')).hom) ≫
          (α_ A H D').inv := by monoidal
    _ = _ := by
      unfold pullMap
      simp only [CategoryTheory.Category.assoc]
      rw [pull_close]
      monoidal

end UMTC.Recouple
