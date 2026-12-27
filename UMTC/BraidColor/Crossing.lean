module

public import UMTC.Foundation.Standard
public import UMTC.Braid.Definitions

/-!
# A crossing of two colored strands

Take the left-associated tensor product of the objects labeling the
strands, starting at the tensor unit. The last two strands can be
exchanged by either a positive or a negative crossing.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory)

/-- Left-associated tensor product of the chosen simple objects. -/
def coloredComb : (n : ℕ) → (Fin n → C.Label) → C.Carrier
  | 0, _ => 𝟙_ C.Carrier
  | n + 1, x => coloredComb n (Fin.init x) ⊗ C.strand (x (Fin.last n))

/-- A positive crossing uses the braiding.
A negative crossing uses the inverse braiding with the colors exchanged. -/
def coloredLast (X A B : C.Carrier) (neg : Bool) :
    (X ⊗ A) ⊗ B ⟶ (X ⊗ B) ⊗ A :=
  (α_ X A B).hom ≫ X ◁ (if neg then (β_ B A).inv else (β_ A B).hom) ≫ (α_ X B A).inv

end UMTC.UnitaryModularCategory
