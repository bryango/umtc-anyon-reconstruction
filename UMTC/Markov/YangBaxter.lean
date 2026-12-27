module

public import UMTC.Markov.Artin
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The braid relation on the left comb

Reassociate the last three strands as a single factor. On this factor
the two words agree by the categorical Yang–Baxter equation.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model

namespace UMTC.Markov

section

variable {B : Type*} [CategoryTheory.Category B] [MonoidalCategory B] [BraidedCategory B]

private def cross (X Y : B) : (X ⊗ Y) ⊗ Y ⟶ (X ⊗ Y) ⊗ Y :=
  (α_ X Y Y).hom ≫ X ◁ (β_ Y Y).hom ≫ (α_ X Y Y).inv

private theorem braid_relation (X Y : B) :
    cross X Y ▷ Y ≫ cross (X ⊗ Y) Y ≫ cross X Y ▷ Y =
      cross (X ⊗ Y) Y ≫ cross X Y ▷ Y ≫ cross (X ⊗ Y) Y := by
  let i := (α_ (X ⊗ Y) Y Y) ≪≫ (α_ X Y (Y ⊗ Y))
  apply (cancel_mono i.hom).mp
  convert congrArg (fun f => i.hom ≫ X ◁ f) (BraidedCategory.yang_baxter Y Y Y) using 1
  all_goals
    dsimp only [i, Iso.trans_hom, cross]
    monoidal

end

/-- The positive Artin relation for the last three strands of the comb. -/
theorem yang_baxter (C : UMTC.Category) (n : ℕ) :
    braidMapWord C (yangLeft n) = braidMapWord C (yangRight n) := by
  simp only [yangLeft, yangRight, braidMapWord, Category.comp_id]
  exact braid_relation (comb C n) (generator C)

end UMTC.Markov
