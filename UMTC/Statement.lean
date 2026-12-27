module

public import UMTC.Ambient.Presentation
public import UMTC.Presentation.Equivalence
public import UMTC.Model.Equivalence
public import UMTC.Surgery.Signature
public import UMTC.Calculus.Exterior

/-!
# Statement of the reconstruction problem

The surgery formulas are given both in fusion coordinates and as sums of
categorical traces. An arbitrary model of closed connected oriented three-manifolds
can be used with its surgery map and partition functions.
-/

@[expose] public section

noncomputable section

namespace UMTC

/-- The oriented partition function in the convention `Z(S³) = 1 / D`. -/
def Category.partition (C : Category) (P : Surgery) : ℂ :=
  C.toData.Z linkingSignature P

/-- An interpretation of surgery diagrams.
Ordinary framed braid closures alone suffice for surjectivity.
The signature records the linking form of the chosen representatives. -/
structure SurgeryModel (M : Type*) where
  fill : Surgery → M
  covers : Function.Surjective fill
  signature : SurgerySignature

/-- The surgery computation rule for a partition function on closed manifolds.
All components, including each meridian, are summed independently.
The exterior functional is multilinear and factors on disjoint diagrams. -/
def SurgeryModel.Computes {M : Type*} (S : SurgeryModel M) (C : Category) (Z : M → ℂ) : Prop :=
  ∃ E : LinkExterior C, ∀ P, Z (S.fill P) = E.partition S.signature P

end UMTC
