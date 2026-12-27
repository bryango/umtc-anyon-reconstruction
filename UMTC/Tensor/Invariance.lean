module

public import UMTC.Tensor.Basic
import UMTC.Tensor.Expansion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Invariance of closed diagrams

A wire identifies two basis labels.
A simultaneous unitary change of basis contributes two conjugate matrix entries
whose sum along the wire gives the same Kronecker delta.
-/

public section

namespace UMTC.Signature

open scoped Classical

variable {T I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- Choose one basis label on each wire, using its positive end. -/
theorem contract_eq_sum (s : Signature T) (x : s.Family I) (w : K → T)
    (e : s.Plus w ≃ s.Minus w) :
    s.contract x w e = ∑ i : s.Plus w → I, s.coeff x w i (fun b => i (e.symm b)) := by
  unfold contract
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (fun b => i (e.symm b))]
  · simp [Tensor.delta]
  · intro j hj
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hj
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ (e.symm b))
    simp [Tensor.delta, Ne.symm hb]

/-- The basis indexing set may be replaced by any equivalent type. -/
theorem contract_reindex (s : Signature T)
    (x : s.Family J) (f : I ≃ J) (w : K → T) (e : s.Plus w ≃ s.Minus w) :
    s.contract (I := I) (fun t i j => x t (f ∘ i) (f ∘ j)) w e = s.contract x w e := by
  rw [contract_eq_sum, contract_eq_sum]
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (s.Plus w)) f) _ _ fun _ => rfl

private theorem pair_columns {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {U : I → I → ℂ} (h : Tensor.IsUnitary U) (e : A ≃ B) (i : A → I) (j : B → I) :
    (∑ a : A → I, (∏ u, U (a u) (i u)) * ∏ v, star (U (a (e.symm v)) (j v))) =
      ∏ u, Tensor.delta (i u) (j (e u)) := by
  simp_rw [← h.2]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simpa using (e.prod_comp (fun v => star (U (a (e.symm v)) (j v)))).symm

/-- Closed contractions are invariant under a common unitary change of basis. -/
theorem contract_move (s : Signature T) (x : s.Family I) {U : I → I → ℂ}
    (h : Tensor.IsUnitary U) (w : K → T) (e : s.Plus w ≃ s.Minus w) :
    s.contract (fun t => Tensor.move U (x t)) w e = s.contract x w e := by
  rw [contract_eq_sum]
  simp_rw [s.expand]
  rw [Finset.sum_comm]
  unfold contract
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, pair_columns h e i j]

end UMTC.Signature
