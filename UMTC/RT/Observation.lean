module

public import UMTC.BraidColor.Statement
public import UMTC.RT.MarkedLink

/-!
# Joint observations of marked links in the original category

Marking a component fixes its color. The other components retain their
normalized Kirby weights. The strand and component factors in the joint
moment record how many times each color occurs in the measured closure.
-/

@[expose] public section

noncomputable section

namespace UMTC.UnitaryModularCategory

open scoped Classical

variable (C : UnitaryModularCategory) {A : Type} (L : MarkedLink A) (ρ : A → C.Label)

/-- A marked component has a prescribed label, and an unmarked one
is colored by the normalized Kirby color. -/
def componentWeight : Option A → C.Label → ℂ
  | none, i => C.d i / C.D
  | some a, i => if i = ρ a then 1 else 0

/-- Evaluate on the tensor product of the indicated simple objects. -/
def linkValue : ℂ :=
  ∑ x : L.link.Component → C.Label,
    (∏ k, C.componentWeight ρ (L.mark k) (x k) *
      C.twist (x k) ^ (L.link.framing k - L.braid.blackboard k)) *
    C.coloredTrace L.braid.word x

/-- Retain the surgery coefficient of each marked component. -/
def namedFactor : Option A → ℂ
  | none => 1
  | some a => C.d (ρ a) / C.D

/-- A test of an input strand uses two successive vacuum projections. -/
def strandFactor : Option A → ℂ
  | none => 1
  | some a => (C.D / C.d (ρ a)) ^ 2

/-- The marked evaluation with one coefficient per named component and
one factor for every strand on such a component. -/
def observation : ℂ :=
  (∏ k : L.link.Component, C.namedFactor ρ (L.mark k)) *
    ((∏ i : Fin L.braid.strands,
      C.strandFactor ρ (L.mark (Crossing.cycle L.braid.word i))) * C.linkValue L ρ)

/-- The same assignment is used on every member of the list.
Unmarked components of distinct links are summed independently. -/
def jointMoment [Fintype A] (l : List (MarkedLink A)) : ℂ :=
  ∑ σ : A → C.Label, (∏ a, C.d (σ a) ^ 2 / C.D) *
    (l.map (fun P => C.observation P σ)).prod

end UMTC.UnitaryModularCategory
