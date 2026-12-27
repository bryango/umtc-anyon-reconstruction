module

public import UMTC.Surgery.Diagrams
public import UMTC.Braid.Definitions

/-!
# Oriented closed surgery presentations

Ordinary links are represented as closures of framed braids.
For links with specified meridians we also use cut presentations.
In both cases surgery is performed in a single three-sphere.

Only two values of the linking-matrix signature enter the argument.
Keeping its other values arbitrary makes the independence from
the choice of auxiliary bands and framings explicit.
-/

@[expose] public section

noncomputable section

namespace UMTC

inductive Surgery where
  | braid (b : FramedBraid)
  | bands (L : BandLink)

/-- The positive unknot has linking matrix `[p]`; the empty link has rank zero. -/
structure SurgerySignature where
  value : Surgery → ℤ
  empty : value (.braid .empty) = 0
  positive : ∀ p : ℕ, 0 < p → value (.braid (.unknot p)) = 1

namespace Data

variable (C : Data)

/-- Kirby sum including the inverse total dimension of the ambient sphere. -/
def kirbySum : Surgery → ℂ
  | .braid b => C.braidSum b
  | .bands L => C.bandSum L

/-- Signature-corrected, oriented Reshetikhin–Turaev partition function. -/
def Z (σ : SurgerySignature) (P : Surgery) : ℂ :=
  (C.anomaly ^ σ.value P)⁻¹ * C.kirbySum P

end Data

end UMTC
