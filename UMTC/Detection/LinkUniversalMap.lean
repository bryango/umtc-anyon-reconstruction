module

public import UMTC.Surgery.Network
import UMTC.Tensor.Invariance

/-!
# Changing the names of a wiring

Substitution may identify different formal channels.
It leaves the positions of their vertices fixed.
Transport the matching along the induced bijections of splitting and
merging vertices, then sum over the same basis index on each wire.
-/

@[expose] public section

noncomputable section

namespace UMTC.Wiring

open scoped Classical

variable {A B : Type} {n : ℕ}
  (w : Fin n → Block.Signed A) (p : Out w ≃ In w) (r : A → B)

def mapWord (k : Fin n) : Block.Signed B := ((w k).1.map r, (w k).2)

def mapPositive (t : Block.Signed A) :
    Fin ((Block.sig A).signed.pos t) ≃ Fin ((Block.sig B).signed.pos (t.1.map r, t.2)) :=
  finCongr (by rcases t with ⟨t, _ | _⟩ <;> cases t <;> rfl)

def mapNegative (t : Block.Signed A) :
    Fin ((Block.sig A).signed.neg t) ≃ Fin ((Block.sig B).signed.neg (t.1.map r, t.2)) :=
  finCongr (by rcases t with ⟨t, _ | _⟩ <;> cases t <;> rfl)

def mapOut : Out w ≃ Out (mapWord w r) :=
  Equiv.sigmaCongrRight fun k => mapPositive r (w k)

def mapIn : In w ≃ In (mapWord w r) :=
  Equiv.sigmaCongrRight fun k => mapNegative r (w k)

/-- Relabel the two ends of each wire, keeping the pairing. -/
def mapPair : Out (mapWord w r) ≃ In (mapWord w r) :=
  ((mapOut w r).symm.trans p).trans (mapIn w r)

private theorem source_map (t : Block.Signed A) (i : Fin ((Block.sig A).signed.pos t)) :
    Block.source (t.1.map r, t.2) (mapPositive r t i) = Channel.map r (Block.source t i) := by
  rcases t with ⟨t, _ | _⟩ <;> cases t <;>
    simp only [Block.source, Block.map, Block.positive, Block.negative, apply_ite (Channel.map _)]
      <;> rfl

private theorem target_map (t : Block.Signed A) (i : Fin ((Block.sig A).signed.neg t)) :
    Block.target (t.1.map r, t.2) (mapNegative r t i) = Channel.map r (Block.target t i) := by
  rcases t with ⟨t, _ | _⟩ <;> cases t <;>
    simp only [Block.target, Block.map, Block.positive, Block.negative, apply_ite (Channel.map _)]
      <;> rfl

theorem src_map (i : Out w) :
    src (mapWord w r) (mapOut w r i) = Channel.map r (src w i) :=
  source_map r (w i.1) i.2

theorem tgt_map (i : In w) :
    tgt (mapWord w r) (mapIn w r i) = Channel.map r (tgt w i) :=
  target_map r (w i.1) i.2

theorem mapPair_apply (i : Out w) :
    mapPair w p r (mapOut w r i) = mapIn w r (p i) := by
  simp only [mapPair, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem mapPair_symm_apply (i : In w) :
    (mapPair w p r).symm (mapIn w r i) = mapOut w r (p.symm i) := by
  simp only [mapPair, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_symm]

/-- Compatibility is precisely channel equality after the substitution. -/
theorem mapCompatible_iff :
    Compatible (mapWord w r) (mapPair w p r) ↔
      ∀ i, Channel.map r (src w i) = Channel.map r (tgt w (p i)) := by
  unfold Compatible
  rw [← (mapOut w r).forall_congr_right]
  simp only [src_map, mapPair_apply, tgt_map]

private theorem double_map (t : Block.Signed A) (C : Data) (ρ : B → C.Label)
    (i : Fin ((Block.sig B).signed.pos (t.1.map r, t.2)) → C.Index)
    (j : Fin ((Block.sig B).signed.neg (t.1.map r, t.2)) → C.Index) :
    (Block.sig B).double (C.tensors ρ) (t.1.map r, t.2) i j =
      (Block.sig A).double (C.tensors (ρ ∘ r)) t (i ∘ mapPositive r t) (j ∘ mapNegative r t) := by
  unfold Data.tensors
  rcases t with ⟨t, _ | _⟩ <;> cases t <;>
    simp only [Signature.double, Tensor.adj, Block.map, Data.raw,
      Block.positive, Block.negative, apply_ite (Channel.map _)] <;> rfl

private theorem sum_over_wires {I J K : Type} [Fintype (I → K)] [Fintype (J → K)]
    (e : I ≃ J) (f : (J → K) → ℂ) (g : (I → K) → ℂ)
    (h : ∀ x, f x = g (x ∘ e)) : ∑ x, f x = ∑ x, g x :=
  Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl K)) f g h

/-- Evaluating a renamed wiring agrees with pulling the simple colors back
along the substitution. This holds for every function of names. -/
theorem contract_map (C : Data) (ρ : B → C.Label) :
    (Block.sig B).signed.contract ((Block.sig B).double (C.tensors ρ))
      (mapWord w r) (mapPair w p r) =
    (Block.sig A).signed.contract ((Block.sig A).double (C.tensors (ρ ∘ r))) w p := by
  rw [Signature.contract_eq_sum, Signature.contract_eq_sum]
  refine @sum_over_wires _ _ C.Index ?_ ?_ (mapOut w r) _ _ fun x => ?_
  unfold Signature.coeff
  refine Finset.prod_congr rfl fun k _ => ?_
  refine (double_map r (w k) C ρ (fun a => x ⟨k, a⟩)
    (fun b => x ((mapPair w p r).symm ⟨k, b⟩))).trans ?_
  apply congrArg
  funext b
  exact congrArg x (mapPair_symm_apply w p r ⟨k, b⟩)

end UMTC.Wiring
