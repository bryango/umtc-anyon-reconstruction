module

public import UMTC.Recouple.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closing the bent leg of a fusion vertex

A cup bends a morphism into a vacuum state. Capping the dual strand
against the original input recovers that morphism by the first snake identity.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Recouple

variable {C : UMTC.Category} {E H : Obj C}

/-- The basic zigzag with a morphism on its output strand. -/
theorem closeLeg (f : E ⟶ H) :
    (cup E ≫ f ▷ dual E) ▷ E ≫ (α_ H (dual E) E).hom ≫ H ◁ cap E ≫ (ρ_ H).hom =
      (λ_ E).hom ≫ f := by
  erw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, reassoc_of% first_snake E, Iso.inv_hom_id_assoc]

/-- The exposed dual pair passes the spectator as a whole.
Closing the pair after this crossing leaves the spectator untouched. -/
theorem pull_close (f : E ⟶ H) (K : Obj C) :
    (λ_ (E ⊗ K)).inv ≫ (cup E ≫ f ▷ dual E) ▷ (E ⊗ K) ≫
      (α_ H (dual E) (E ⊗ K)).hom ≫ H ◁ (α_ (dual E) E K).inv ≫
      H ◁ (β_ (dual E ⊗ E) K).hom ≫ (α_ H K (dual E ⊗ E)).inv ≫
      (H ⊗ K) ◁ cap E ≫ (ρ_ (H ⊗ K)).hom =
      f ▷ K := by
  erw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc H
      (β_ (dual E ⊗ E) K).hom, ← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
  calc
    _ = ((λ_ E).inv ≫ (cup E ≫ f ▷ dual E) ▷ E ≫ (α_ H (dual E) E).hom ≫
          H ◁ cap E ≫ (ρ_ H).hom) ▷ K := by monoidal
    _ = _ := by rw [closeLeg, Iso.inv_hom_id_assoc]

end UMTC.Recouple
