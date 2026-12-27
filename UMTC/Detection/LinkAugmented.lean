module

public import UMTC.Detection.LinkStatement
public import UMTC.Clear.Marked
public import UMTC.Circuit.Test
import UMTC.Circuit.Naturality

/-!
# Marked observables before opening the meridians

Both the weight of each named cycle and the test factor at each named
input position can be read on the parenthesized braid itself.
-/

@[expose] public section

noncomputable section

namespace UMTC.Circuit

variable {A : Type} {X : Tree A}

/-- A marked evaluation including its named cycle and strand factors. -/
def Gate.augmented (g : Gate X X) (m : g.Cycle → Option A)
    (C : UMTC.Category) (ρ : A → C.Label) : ℂ :=
  (∏ c, MarkedLink.namedWeight C ρ (m c)) *
    ((∏ p, MarkedLink.testWeight C ρ (m (g.cycle p))) * g.marked C m ρ)

/-- With all original cycles named, this is exactly the test observable. -/
theorem Test.augmented_named (t : Test A) (C : UMTC.Category) (ρ : A → C.Label) :
    t.gate.augmented t.gate.named C ρ = t.observe C ρ := by
  rw [Gate.augmented, Gate.marked_named, observe]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ rfl)
  refine Finset.prod_congr rfl fun p _ => ?_
  change (C.D / C.d (ρ (t.tree.name (t.gate.cycle p).out))) ^ 2 =
    (C.D / C.d (ρ (t.tree.name p))) ^ 2
  rw [Gate.cycle, cycleOut t.gate.perm t.tree.name t.gate.name_perm]

end UMTC.Circuit
