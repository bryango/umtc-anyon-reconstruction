module

public import UMTC.Model.Ribbon

/-!
# Closing a strand

Insert a cup on the right, act on the original object and the new strand,
then close the strand with the adjoint cup.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Model

universe u v

/-- Insert a cup to the right of a strand. -/
def insertCup {A : Type u} [CategoryTheory.Category.{v} A] [MonoidalCategory A]
    {Y Z : A} (X : A) (c : 𝟙_ A ⟶ Y ⊗ Z) : X ⟶ (X ⊗ Y) ⊗ Z :=
  (ρ_ X).inv ≫ X ◁ c ≫ (α_ X Y Z).inv

/-- Close the last strand of an endomorphism. -/
def partialTrace {C : UMTC.Category} (X Y : Obj C) (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  insertCup X (cup Y) ≫ f ▷ dual Y ≫ dagger (insertCup X (cup Y))

end UMTC.Model
