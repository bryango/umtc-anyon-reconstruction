module

public import UMTC.Braid.Definitions
import UMTC.Braid.Composition
import UMTC.Braid.Product
import UMTC.Braid.Path
import UMTC.Tensor.Unitary
import UMTC.Presentation.Normalization

/-!
# The Kirby sum is invariant under a unitary ribbon equivalence

Conjugate the operator on the complete space of fusion paths,
then take its weighted trace and sum over the colors of the braid cycles.
-/

public section

namespace UMTC

open scoped Classical

namespace Kernel

theorem matches_sum {C B : Data} {n : ℕ} {E : RibbonEquiv C B}
    {A A' : Type} [Fintype A] [Fintype A'] (e : A ≃ A')
    (x : A → Kernel C.Index n) (y : A' → Kernel B.Index n)
    (h : ∀ k, Matches E (x k) (y (e k))) :
    Matches E (∑ k, x k) (∑ k, y k) := by
  unfold Matches at *
  rw [Tensor.move_sum]
  funext i j
  simp only [Finset.sum_apply]
  refine Fintype.sum_equiv e _ _ fun k => ?_
  rw [h]

end Kernel

namespace RibbonEquiv

variable {C B : Data} (E : RibbonEquiv C B) {n : ℕ}

theorem assocOp_matches : Kernel.Matches E C.assocOp B.assocOp := by
  apply Kernel.matches_sum (Equiv.arrowCongr (Equiv.refl (Fin 6)) E.label)
  intro x
  have h := E.intertwines (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
  unfold Kernel.Matches
  simp only [Data.tensors, Data.raw, Block.positive, Block.negative, apply_ite (Channel.map _)]
    at h ⊢
  exact h

theorem braidOp_matches : Kernel.Matches E C.braidOp B.braidOp := by
  apply Kernel.matches_sum (Equiv.arrowCongr (Equiv.refl (Fin 3)) E.label)
  intro x
  exact E.intertwines (.braid (x 0) (x 1) (x 2))

theorem adjacentOp_matches : Kernel.Matches E C.adjacentOp B.adjacentOp :=
  (E.assocOp_matches.comp (E.braidOp_matches.prod (Kernel.matches_ident E 1))).comp
    E.assocOp_matches.adj

theorem crossingOp_matches (g : Crossing n) :
    Kernel.Matches E (C.crossingOp g) (B.crossingOp g) := by
  have h : Kernel.Matches E (if g.inverse then Tensor.adj C.adjacentOp else C.adjacentOp)
      (if g.inverse then Tensor.adj B.adjacentOp else B.adjacentOp) := by
    split
    · exact E.adjacentOp_matches.adj
    · exact E.adjacentOp_matches
  exact (((Kernel.matches_ident E g.left).prod h).prod
    (Kernel.matches_ident E g.right)).slots (finCongr g.width)

theorem wordOp_matches (w : List (Crossing n)) :
    Kernel.Matches E (C.wordOp w) (B.wordOp w) := by
  induction w with
  | nil => exact Kernel.matches_ident E n
  | cons g w ih => exact (E.crossingOp_matches g).comp ih

theorem traceWeight_eq (s : Fin n → C.Label) :
    C.traceWeight s = B.traceWeight (E.label ∘ s) := by
  unfold Data.traceWeight
  split
  · exact E.d_eq _
  · rfl

theorem braidTrace_eq (w : List (Crossing n)) (x : Fin n → C.Label) :
    C.braidTrace w x = B.braidTrace w (E.label ∘ x) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) E.label) _ _ fun s => ?_
  exact congrArg₂ (· * ·) (E.traceWeight_eq s)
    ((E.path_matches x s).comp (E.wordOp_matches w)).tr

include E in
/-- Equality for arbitrary framed braid closures, with one Kirby weight per component. -/
theorem braidSum_eq (b : FramedBraid) : C.braidSum b = B.braidSum b := by
  unfold Data.braidSum
  rw [E.D_eq]
  congr 1
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (Equiv.refl (Crossing.Cycle b.word)) E.label) _ _ fun x => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_)
    (E.braidTrace_eq _ _)
  rw [E.d_eq, E.twist]
  rfl

end RibbonEquiv

end UMTC
