module

public import UMTC.Markov.Basic
import UMTC.Braid.Evaluation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Component bijections and framing corrections

A change of braid presentation can alter the blackboard framing.
If the colored trace changes by the corresponding twist, subtracting that
integer from the additional framing preserves every summand.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.Markov

variable {n m : ℕ}

/-- Transfer the framing, subtracting the change in blackboard writhe. -/
def transport (u : List (Crossing m)) (w : List (Crossing n))
    (e : Crossing.Cycle u ≃ Crossing.Cycle w)
    (framing shift : Crossing.Cycle w → ℤ) : FramedBraid :=
  ⟨m, u, fun k => framing (e k) - shift (e k)⟩

theorem braidSum_transport (C : UMTC.Category) (u : List (Crossing m)) (w : List (Crossing n))
    (e : Crossing.Cycle u ≃ Crossing.Cycle w) (framing shift : Crossing.Cycle w → ℤ)
    (he : ∀ x : Crossing.Cycle w → C.Label,
      Model.closedBraid C u ((x ∘ e) ∘ Crossing.cycle u) =
        (∏ k, C.twist (x k) ^ shift k) * Model.closedBraid C w (x ∘ Crossing.cycle w)) :
    C.toData.braidSum (transport u w e framing shift) =
      C.toData.braidSum ⟨n, w, framing⟩ := by
  rw [← Model.surgeryBraid_eq, ← Model.surgeryBraid_eq]
  change (C.D ^ (Fintype.card (Crossing.Cycle u) + 1))⁻¹ *
      (∑ x : Crossing.Cycle u → C.Label,
        (∏ k, C.d (x k) * C.twist (x k) ^ (framing (e k) - shift (e k))) *
        Model.closedBraid C u (x ∘ Crossing.cycle u)) =
    (C.D ^ (Fintype.card (Crossing.Cycle w) + 1))⁻¹ *
      (∑ x : Crossing.Cycle w → C.Label,
        (∏ k, C.d (x k) * C.twist (x k) ^ framing k) *
        Model.closedBraid C w (x ∘ Crossing.cycle w))
  rw [Fintype.card_congr e]
  symm
  refine congrArg ((C.D ^ (Fintype.card (Crossing.Cycle w) + 1))⁻¹ * ·) (Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl C.Label))
    _ _ fun x => ?_)
  change _ = (∏ k, C.d (x (e k)) * C.twist (x (e k)) ^ (framing (e k) - shift (e k))) *
    Model.closedBraid C u ((x ∘ e) ∘ Crossing.cycle u)
  rw [e.prod_comp (fun k => C.d (x k) * C.twist (x k) ^ (framing k - shift k)),
    he, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
  rw [mul_assoc, ← zpow_add₀ (left_ne_zero_of_mul_eq_one (C.coherent.ribbon.twist_unitary _)),
    sub_add_cancel]

end UMTC.Markov
