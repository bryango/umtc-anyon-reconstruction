module

public import UMTC.Presentation.Blocks
import UMTC.Tensor.Invariance
import UMTC.Tensor.Unitary

/-!
# Transport of ribbon graphs

Each fusion channel is a summand of the common space of basis vectors.
A unitary tensorator preserves its dimension and cancels on every internal wire.
-/

public section

namespace UMTC.RibbonEquiv

open scoped Classical

variable {C B : Data} (E : RibbonEquiv C B)

/-- Intertwining extends to every assignment of labels to the diagram variables. -/
theorem tensors {A : Type} (ρ : A → C.Label) (t : Block A) :
    Tensor.move E.U (C.tensors ρ t) =
      fun i j => B.tensors (E.label ∘ ρ) t (E.basis ∘ i) (E.basis ∘ j) := by
  have h := E.intertwines (t.map ρ)
  unfold Data.tensors at h ⊢
  cases t <;>
    simp only [Block.map, Data.raw, Block.positive, Block.negative,
      apply_ite (Channel.map _)] at h ⊢ <;> exact h

/-- The adjoints of the elementary graphs transform by the same tensorator. -/
private theorem double_tensors {A : Type} (ρ : A → C.Label) :
    (fun t => Tensor.move E.U ((Block.sig A).double (C.tensors ρ) t)) =
    (fun t i j => (Block.sig A).double (B.tensors (E.label ∘ ρ)) t
      (E.basis ∘ i) (E.basis ∘ j)) := by
  funext t
  rcases t with ⟨t, _ | _⟩
  · exact E.tensors ρ t
  · exact (Tensor.move_adj E.U (C.tensors ρ t)).trans
      (congrArg Tensor.adj (E.tensors ρ t))

/-- Every complete contraction is invariant under a unitary ribbon equivalence. -/
theorem contractions {A : Type} (ρ : A → C.Label) :
    (Block.sig A).signed.SameContractions
      ((Block.sig A).double (C.tensors ρ))
      ((Block.sig A).double (B.tensors (E.label ∘ ρ))) := by
  intro n w e
  rw [← Signature.contract_move _ _ E.unitary, E.double_tensors ρ,
    Signature.contract_reindex]

/-- A unitary tensorator preserves every fusion multiplicity. -/
theorem mult (t : Channel C.Label) : C.mult t = B.mult (Channel.map E.label t) := by
  rw [← C.finrank_fusionSpace, ← B.finrank_fusionSpace]
  exact (E.fusionIsometry t).toLinearEquiv.finrank_eq

end UMTC.RibbonEquiv
