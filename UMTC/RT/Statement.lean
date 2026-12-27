module

public import UMTC.Ambient.Equivalence
public import UMTC.BraidColor.Statement
public import UMTC.Filling.Realization
public import UMTC.Embedding.ArtinMatrix

/-!
# The oriented invariant given by the ordinary surgery formula

The surgery space is the Dehn filling of the embedded closure in the
one-point compactification of three-space. The signature is computed
from the integral linking matrix, including the actual component framings.
The presentation theorem and the evaluation rule have separate statements.
-/

@[expose] public section

noncomputable section

namespace UMTC

/-- Signature of the linking matrix read from the geometric diagram. -/
def FramedBraid.linkingSignature (b : FramedBraid) : ℤ :=
  Linking.signature (fun _ => True) (fun x : Crossing.Cycle b.word → ℝ =>
    ∑ c, ∑ d, (b.linkingMatrix c d : ℝ) * x c * x d)

/-- The signature-corrected Kirby sum in the given category.
The empty link in the three-sphere has value the reciprocal total dimension. -/
def UnitaryModularCategory.braidRT (C : UnitaryModularCategory) (b : FramedBraid) : ℂ :=
  (C.anomaly ^ b.linkingSignature)⁻¹ * C.coloredSurgery b

/-- The Lickorish–Wallace presentation theorem in closed braid form,
using Alexander's theorem and integer twists relative to the diagram. -/
def BraidPresentation : Prop :=
  ∀ M : ClosedThreeManifold.{0}, ∃ (b : FramedBraid) (s : b.Smoothing),
    s.manifold.OrientedDiffeomorphic M

/-- The ordinary RT surgery formula on every oriented smooth realization
of an integral framed braid surgery. -/
def RTFormula (C : UnitaryModularCategory) (Z : OrientedThreeManifold.{0} → ℂ) : Prop :=
  ∀ (b : FramedBraid) (s : b.Smoothing), Z (b.surgeryClass s) = C.braidRT b

end UMTC
