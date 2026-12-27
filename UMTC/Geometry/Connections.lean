module

public import UMTC.Geometry.Marks

/-!
# The connections in a band presentation

A band runs from its interval on a base circle to the marked component.
A tube runs between two trivalent vertices in the same network.
Standalone meridians surrounding the elementary trace pieces are already local.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC

namespace Piece

variable {A : Type}

def Split : Piece A → Type
  | .network N => Wiring.Out N.word
  | _ => Empty

def Merge : Piece A → Type
  | .network N => Wiring.In N.word
  | _ => Empty

instance splitFinite (p : Piece A) : Fintype p.Split := by
  cases p <;> simp only [Split] <;> infer_instance

instance mergeFinite (p : Piece A) : Fintype p.Merge := by
  cases p <;> simp only [Merge] <;> infer_instance

def matchVertices : (p : Piece A) → p.Split ≃ p.Merge
  | .network N => N.pair
  | .vacuum _ | .cylinder .. | .pants .. | .twist _ => Equiv.refl Empty

def splitPort : (p : Piece A) → p.Split → p.Port
  | .network _, i => i
  | .vacuum _, i | .cylinder .., i | .pants .., i | .twist _, i => nomatch i

def mergeChannel : (p : Piece A) → p.Merge → Channel A
  | .network N, i => Wiring.tgt N.word i
  | .vacuum _, i | .cylinder .., i | .pants .., i | .twist _, i => nomatch i

theorem splitPort_injective (p : Piece A) : Function.Injective p.splitPort := by
  cases p <;> simp only [Split, Port]
  all_goals exact fun _ _ h => by first | exact h | exact Subsingleton.elim _ _

theorem match_channel (p : Piece A) (i : p.Split) :
    p.cable (p.splitPort i) = .tube (p.mergeChannel (p.matchVertices i)) := by
  cases p with
  | network N => exact congrArg Cable.tube (N.valid i)
  | _ => exact Empty.elim i

end Piece

namespace Cable

variable {A : Type}

/-- Exactly these cables use a new band or a tube. -/
def connecting : Cable A → Prop
  | .band _ | .tube _ => True
  | _ => False

end Cable

namespace BandLink

variable (L : BandLink)

/-- First ends are marked positions on base circles and splitting vertices. -/
abbrev Connection := L.BasePort ⊕ (Σ j : L.Ball, (L.pieces.get j).Split)

/-- Second ends are marks on the original pieces and merging vertices. -/
abbrev Destination := (Σ j : L.Ball, (L.pieces.get j).Component) ⊕
  (Σ j : L.Ball, (L.pieces.get j).Merge)

abbrev Attachment := L.Connection ⊕ L.Destination

/-- No mark or vertex is used twice, and none is omitted. -/
def partner : L.Connection ≃ L.Destination :=
  Equiv.sumCongr L.markEquiv (Equiv.sigmaCongrRight fun j => (L.pieces.get j).matchVertices)

def connectionPort : L.Connection → L.Port :=
  Sum.map id (Sigma.map id (fun j => (L.pieces.get j).splitPort))

theorem connectionPort_injective : Function.Injective L.connectionPort :=
  Sum.map_injective.mpr ⟨Function.injective_id,
    Function.injective_id.sigma_map (fun j => (L.pieces.get j).splitPort_injective)⟩

/-- Read the ordered cable at its second end. -/
def destinationCable : L.Destination → Cable L.Var
  | .inl ⟨j,x⟩ => .band ((L.pieces.get j).color x)
  | .inr ⟨j,y⟩ => .tube ((L.pieces.get j).mergeChannel y)

theorem partner_cable (i : L.Connection) :
    L.cable (L.connectionPort i) = L.destinationCable (L.partner i) := by
  rcases i with k | ⟨j,x⟩
  · exact congrArg Cable.band (L.mark_color k).symm
  · exact (L.pieces.get j).match_channel x

private theorem split_exists {A : Type} (p : Piece A) (x : p.Port)
    (h : (p.cable x).connecting) : ∃ i, p.splitPort i = x := by
  cases p with
  | network N => exact ⟨x,rfl⟩
  | twist _ => exact Empty.elim x
  | _ => contradiction

/-- The routed cores are indexed precisely by the nonlocal meridian slots. -/
theorem connectionPort_range (p : L.Port) :
    p ∈ Set.range L.connectionPort ↔ (L.cable p).connecting := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [L.partner_cable]
    rcases L.partner i with ⟨j,x⟩ | ⟨j,x⟩ <;> trivial
  · intro h
    rcases p with i | ⟨j,x⟩
    · exact ⟨.inl i,rfl⟩
    · obtain ⟨i, rfl⟩ := split_exists (L.pieces.get j) x h
      exact ⟨.inr ⟨j,i⟩,rfl⟩

end BandLink

end UMTC
