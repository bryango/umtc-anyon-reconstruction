module

public import UMTC.Markov.Artin
import UMTC.Markov.Signed

/-!
# Commutation of disjoint crossings

An operation on the prefix of the comb commutes with a crossing of
the last two strands. The associator only changes their grouping.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model UMTC.Compiler

namespace UMTC.Markov

private theorem disjoint {C : UMTC.Category} {X : Obj C} (f : X ⟶ X) (neg : Bool) :
    f ▷ generator C ▷ generator C ≫ signedBraid X neg =
      signedBraid X neg ≫ f ▷ generator C ▷ generator C := by
  rw [signed_eq, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc]

theorem far_commute (C : UMTC.Category) {n : ℕ} (g : Crossing n) (neg : Bool) :
    braidMapWord C [Word.extend (Word.extend g), endCross n neg] =
      braidMapWord C [endCross n neg, Word.extend (Word.extend g)] := by
  simp only [braidMapWord, CategoryTheory.Category.comp_id]
  rw [extend_artin, extend_artin]
  exact disjoint (artin C g) neg

end UMTC.Markov
