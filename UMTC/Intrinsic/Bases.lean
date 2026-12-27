module

public import UMTC.Ambient.Presentation
public import UMTC.Calculus.Definitions

/-!
# Simple strands and fusion vertices

A simple strand is the chosen singleton sum. The unitary fusion basis
identifies a pair of simple strands with its decomposition into summands.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- The simple strand in singleton coordinates. -/
abbrev strand (a : C.system.Label) : C.Carrier := C.bases.T (Model.simple C.system a)

/-- The indicated splitting, extended by zero outside the channel. -/
def splitting (a b c : C.system.Label) (i : C.system.Index) :
    C.strand c ⟶ C.strand a ⊗ C.strand b :=
  C.bases.toSums.functor.map (Model.splitMap C.system a b c i) ≫ dagger (C.bases.μ a b)

end UMTC.PresentedCategory
