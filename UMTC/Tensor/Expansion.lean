module

public import UMTC.Tensor.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Expansion in a common frame

Distributing the product of local basis changes gives a sum over assignments
to all positive ports and all negative ports.
-/

public section

namespace UMTC.Signature

open scoped Classical

/-- Expand a product of transformed tensor entries in the original basis. -/
theorem expand {T I K : Type} [Fintype I] [Fintype K] (s : Signature T) (x : s.Family I)
    (U : I → I → ℂ) (w : K → T) (a : s.Plus w → I) (b : s.Minus w → I) :
    s.coeff (fun t => Tensor.move U (x t)) w a b =
      ∑ i : s.Plus w → I, ∑ j : s.Minus w → I,
        s.coeff x w i j * (∏ u, U (a u) (i u)) * ∏ v, star (U (b v) (j v)) := by
  unfold coeff Tensor.move
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry (fun k (_ : Fin (s.pos (w k))) => I)).symm _ _ ?_
  intro i
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry (fun k (_ : Fin (s.neg (w k))) => I)).symm _ _ ?_
  intro j
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Fintype.prod_sigma (fun u : s.Plus w => U (a u) _),
    Fintype.prod_sigma (fun v : s.Minus w => star (U (b v) _))]
  rfl

end UMTC.Signature
