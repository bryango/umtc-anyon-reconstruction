module

public import UMTC.Markov.Basic

/-!
# Signed crossings in categorical notation
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model UMTC.Compiler

namespace UMTC.Markov

theorem signed_eq {C : UMTC.Category} (X : Obj C) (neg : Bool) :
    let Y := generator C
    signedBraid X neg =
      (α_ X Y Y).hom ≫ X ◁ (if neg then (β_ Y Y).inv else (β_ Y Y).hom) ≫ (α_ X Y Y).inv := by
  let Y := generator C
  cases neg
  · rfl
  · change dagger ((α_ X Y Y).hom ≫ X ◁ (β_ Y Y).hom ≫ (α_ X Y Y).inv) =
      (α_ X Y Y).hom ≫ X ◁ (β_ Y Y).inv ≫ (α_ X Y Y).inv
    rw [dagger_comp, dagger_comp, dagger_associator_inv, dagger_associator_hom,
      dagger_whiskerLeft, CategoryTheory.Category.assoc]
    rfl

theorem extend_artin {n : ℕ} (g : Crossing n) (C : UMTC.Category) :
    artin C (Word.extend g) = artin C g ▷ generator C := by
  have h : braidMapWord C [Word.extend g] = braidMapWord C [g] ▷ generator C :=
    Word.eval_snoc (.mk [g]) C
  simpa only [braidMapWord, CategoryTheory.Category.comp_id] using h

end UMTC.Markov
