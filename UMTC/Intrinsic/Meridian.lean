module

public import UMTC.Intrinsic.Closure
public import UMTC.Ambient.Presentation

/-!
# A meridian in the given ribbon category

Close the simple strand in a double braiding with the encircled object.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- A zero-framed meridian with simple label `s`. -/
def meridian (X : C.Carrier) (s : C.system.Label) : X ⟶ X :=
  let Y := C.bases.T (Model.simple C.system s)
  Closure.partialTrace X Y ((β_ X Y).hom ≫ (β_ Y X).hom)

end UMTC.PresentedCategory
