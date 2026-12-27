module

public import UMTC.Filling.Realization

/-!
# Framings and oriented surgery on a braid closure

The diagram longitude is the radial push-off. In coordinates measured
from the writhe-corrected longitude, the incoming meridian must wind
once longitudinally and the prescribed number of times transversely.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open UMTC.Embedding UMTC.Filling

variable (b : FramedBraid)

/-- The same boundary torus with zero extra turns of the transverse disk. -/
def pageBoundary (c : Crossing.Cycle b.word) (x : Loop × Loop) : Geometry.Point :=
  b.braid.solid c (x.1, pageDisk (rotateDisk 0 x.1 (b.tubes.meridian c x.2)))

/-- Boundary coordinates corrected by the signed self-crossing count. -/
def correctedBoundary (c : Crossing.Cycle b.word) (x : Loop × Loop) : Geometry.Point :=
  b.pageBoundary c (x.1,x.2 - b.blackboard c • x.1)

/-- A smooth oriented filling of the embedded link with the indicated
absolute framing on each component. Both sides of the gluing equation
are points of the actual Dehn filling quotient. -/
structure Surgery where
  smoothing : b.Smoothing
  meridian : ∀ (c : Crossing.Cycle b.word) (t : Loop), ∃ x : b.tubes.Exterior,
    x.val = OnePoint.some (b.correctedBoundary c (t,b.link.framing c • t)) ∧
    b.tubes.plug 0 c (rim (0,t)) = b.tubes.includeExterior 0 x

end UMTC.FramedBraid
