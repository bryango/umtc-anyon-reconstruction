module

public import UMTC.Foundation.Rigidity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positive normalization of the total dimension
-/

public section

noncomputable section

namespace UMTC.Foundation.Raw.Basis.Duality

variable {A : Raw} {B : A.Basis} (D : B.Duality)

theorem sum_sq_pos : 0 < ∑ a, D.dim a ^ 2 :=
  Finset.sum_pos (fun a _ => pow_pos (D.dim_pos a) 2) ⟨A.unit, Finset.mem_univ _⟩

theorem total_pos : 0 < D.total := Real.sqrt_pos_of_pos D.sum_sq_pos

theorem total_sq : (∑ a, D.dim a ^ 2) = D.total ^ 2 :=
  (Real.sq_sqrt D.sum_sq_pos.le).symm

theorem total_ne : D.totalC ≠ 0 := Complex.ofReal_ne_zero.mpr D.total_pos.ne'

end UMTC.Foundation.Raw.Basis.Duality
