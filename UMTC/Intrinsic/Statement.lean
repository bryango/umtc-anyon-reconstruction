module

public import UMTC.Statement
public import UMTC.Intrinsic.Exterior

/-!
# The RT surgery rule on oriented three-manifolds

One choice of surgery links is used for both categories. A colored
exterior supplies the ordinary ribbon evaluation away from the local
meridian balls. All Kirby sums and signature factors are explicit.
-/

@[expose] public section

noncomputable section

namespace UMTC

/-- The oriented RT invariant evaluated by the surgery formula in the given category. -/
def SurgeryModel.HasExteriorFormula {M : Type*} (S : SurgeryModel M)
    (C : PresentedCategory) (Z : M → ℂ) : Prop :=
  ∃ E : Exterior C, ∀ P, Z (S.fill P) = E.partition S.signature P

end UMTC
