module

public import UMTC.Recouple.Maps
public import UMTC.Recouple.Leg
public import UMTC.Recouple.Slide

/-!
# Closing the left fusion tree

Regroup the two spectator strands, move the internal dual pair past
them together, and restore the original bracketing after the cap.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model UMTC.Circuit

namespace UMTC.Recouple

theorem left_close {C : UMTC.Category} {H E B D' : Obj C}
    (f : E ⟶ H) (y : 𝟙_ (Obj C) ⟶ (E ⊗ B) ⊗ D') :
    join (cup E ≫ f ▷ dual E) y ≫ leftMap H (dual E) E B D' ≫
      ((H ⊗ B) ⊗ D') ◁ cap E ≫ (ρ_ ((H ⊗ B) ⊗ D')).hom =
      y ≫ (f ▷ B) ▷ D' := by
  simp only [join_eq, leftMap, pullMap, CategoryTheory.Category.assoc]
  erw [← whisker_exchange_assoc (cup E ≫ f ▷ dual E), ← leftUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc (α_ H B D').inv, rightUnitor_naturality,
    reassoc_of% pull_close f (B ⊗ D'), ← associator_naturality_left_assoc, Iso.hom_inv_id,
    CategoryTheory.Category.comp_id]

end UMTC.Recouple
