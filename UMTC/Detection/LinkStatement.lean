module

public import UMTC.RT.MarkedLink
public import UMTC.Surgery.Moments

/-!
# Joint observables of marked geometric braid closures

A named component retains its original Kirby weight.
Each input strand on that component meets its base probe once.
An unnamed component is already summed with the normalized Kirby color
in the definition of the link value.
-/

@[expose] public section

noncomputable section

namespace UMTC.MarkedLink

variable {A : Type} (L : MarkedLink A) (C : UMTC.Category) (ρ : A → C.Label)

/-- Weight of a prescribed component color in the original surgery sum. -/
def namedWeight : Option A → ℂ
  | none => 1
  | some a => C.d (ρ a) / C.D

/-- Factor from testing one strand of a named component. -/
def testWeight : Option A → ℂ
  | none => 1
  | some a => (C.D / C.d (ρ a)) ^ 2

/-- One weight per named component of the embedded link. -/
def cycleFactor : ℂ := ∏ k : L.link.Component, namedWeight C ρ (L.mark k)

/-- One test per input position on a named component. -/
def strandFactor : ℂ :=
  ∏ i : Fin L.braid.strands, testWeight C ρ (L.mark (Crossing.cycle L.braid.word i))

/-- The marked link evaluation with the weights arising from a common probe for each name. -/
def observe : ℂ := L.cycleFactor C ρ * (L.strandFactor C ρ * L.value C ρ)

end UMTC.MarkedLink
