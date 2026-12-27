module

public import UMTC.Presentation.Data
import UMTC.Presentation.Projections
import UMTC.Tensor.Invariance
import UMTC.Tensor.Match
import Mathlib.Data.Fintype.EquivFin

/-!
# Reconstruction in fusion bases

Identify the two index sets by any bijection.
Equality of closed contractions yields a single matrix relating all the elementary blocks.
Its action on the metric blocks identifies the fusion summands unitarily.
-/

public section

namespace UMTC

private theorem reindex_doubled {T I J : Type} (s : Signature T) (y : s.Family J) (f : I ≃ J) :
    s.double (I := I) (fun t i j => y t (f ∘ i) (f ∘ j)) =
      fun t i j => s.double y t (f ∘ i) (f ∘ j) := by
  funext t
  rcases t with ⟨t, _ | _⟩ <;> rfl

/-- A single unitary ribbon equivalence realizes the prescribed relabeling on every block. -/
theorem ribbonEquiv_of_contracts (C B : Data) (e : C.Label ≃ B.Label)
    (hu : e C.unit = B.unit) (hd : ∀ a, C.dim a = B.dim (e a))
    (ht : ∀ a, C.twist a = B.twist (e a)) (hn : Fintype.card C.Index = Fintype.card B.Index)
    (h : (Block.sig C.Label).signed.SameContractions
      ((Block.sig C.Label).double (C.tensors id)) ((Block.sig C.Label).double (B.tensors e))) :
    Nonempty (RibbonEquiv C B) := by
  let s := Block.sig C.Label
  let f := Fintype.equivOfCardEq hn
  let y : s.Family C.Index := fun t i j => B.tensors e t (f ∘ i) (f ∘ j)
  have hc : s.signed.SameContractions (s.double (C.tensors id)) (s.double y) := by
    intro n w g
    unfold y
    rw [reindex_doubled, s.signed.contract_reindex]
    exact h n w g
  obtain ⟨U, hU⟩ := s.exists_move (C.tensors id) y hc
  have hp : ∀ t : Channel C.Label, Tensor.move U (C.projection t) =
      fun i j => B.projection (Channel.map e t) (f ∘ i) (f ∘ j) := by
    rintro ⟨a, b, c⟩
    have hm := hU (.metric a b c)
    unfold y at hm
    rw [C.tensors_metric, B.tensors_metric] at hm
    exact hm
  obtain ⟨hunitary, hchannel⟩ := C.unitary_and_respects B e f hp
  exact ⟨⟨e, hu, hd, ht, f, U, hunitary, hchannel, hU⟩⟩

end UMTC
