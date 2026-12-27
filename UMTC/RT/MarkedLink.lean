module

public import UMTC.Circuit.Marked
public import UMTC.Embedding.ArtinMatrix

/-!
# Marked geometric surgery links

A marking is assigned to an embedded component of the oriented link.
A named component has its prescribed simple color and an unnamed
component carries the normalized Kirby color.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC

variable {A : Type}

/-- An oriented braid closure with a marking of its geometric components. -/
structure MarkedLink (A : Type) where
  braid : FramedBraid
  mark : braid.link.Component → Option A

namespace MarkedLink

variable (L : MarkedLink A)

abbrev link : Embedding.FramedLink := L.braid.link

/-- Evaluate the marked link with the full integer framings in the diagram.
The closed braid already supplies the blackboard twists. -/
def value (C : UMTC.Category) (ρ : A → C.Label) : ℂ :=
  ∑ x : L.link.Component → C.Label,
    (∏ k, Circuit.markWeight C ρ (L.mark k) (x k) *
      C.twist (x k) ^ (L.link.framing k - L.braid.blackboard k)) *
        Model.closedBraid C L.braid.word (x ∘ Crossing.cycle L.braid.word)

theorem value_eq (C : UMTC.Category) (ρ : A → C.Label) :
    L.value C ρ = L.braid.marked C L.mark ρ := by
  unfold value FramedBraid.marked
  refine Finset.sum_congr rfl fun x _ => congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
  erw [FramedBraid.link_framing, add_sub_cancel_left]

end MarkedLink

end UMTC
