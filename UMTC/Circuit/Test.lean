module

public import UMTC.Circuit.Raw
public import UMTC.Circuit.Cycles

/-!
# Observables of a closed braid with named strands

The ordinary surgery measure supplies one weight per cycle.
Testing all the strands supplies one further factor per leaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit

variable {A : Type}

/-- A closed braid whose strands carry formal names. -/
structure Test (A : Type) where
  tree : Tree A
  gate : Gate tree tree

namespace Test

variable (t : Test A) (C : UMTC.Category) (ρ : A → C.Label)

def value : ℂ := qtrace (t.gate.eval (fun a => simple C (ρ a)))

def cycleWeight : ℂ :=
  ∏ c : t.gate.Cycle, C.d (ρ (t.tree.name c.out)) / C.D

def probeWeight : ℂ :=
  ∏ p : t.tree.Port, (C.D / C.d (ρ (t.tree.name p))) ^ 2

def observe : ℂ := t.cycleWeight C ρ * (t.probeWeight C ρ * t.value C ρ)

end Test

end UMTC.Circuit
