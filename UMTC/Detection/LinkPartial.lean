module

public import UMTC.Probe.Functional
public import UMTC.Circuit.Test

/-!
# Probes on selected components

Each named strand is tested against its base pair.
The unnamed strands are left free for the ordinary Kirby sum.
-/

@[expose] public section

noncomputable section

namespace UMTC.Circuit.Test

variable {A : Type} [Fintype A] (t : Test (Option A)) (C : UMTC.Category) (ρ : A → C.Label)

/-- The effect of one base pair for every formal name. -/
def partialSelect (x : t.tree.Port → C.Label) : ℂ :=
  ∏ a : A, t.tree.probeWeight C (some a) (ρ a) x

/-- The closed Kirby sum at a fixed assignment to the probes. -/
def partialObserve : ℂ := t.gate.functional C (t.partialSelect C ρ)

end UMTC.Circuit.Test
