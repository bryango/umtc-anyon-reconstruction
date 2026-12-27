module

public import UMTC.Braid.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Juxtaposition of operators on fusion paths
-/

public section

namespace UMTC.Kernel

open scoped Classical

variable {C B : Data} {m n : ℕ} {E : RibbonEquiv C B}
  {x : Kernel C.Index m} {y : Kernel C.Index n}
  {x' : Kernel B.Index m} {y' : Kernel B.Index n}

private theorem move_product {I : Type} [Fintype I] (U : I → I → ℂ)
    (x : Kernel I m) (y : Kernel I n) :
    Tensor.move U (prod x y) = prod (Tensor.move U x) (Tensor.move U y) := by
  funext a b
  unfold Tensor.move
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (Fin.appendEquiv m n).sum_comp
    (fun j => _ * (∏ v, star (U (b v) (j v))))]
  simp only [Fintype.sum_prod_type, prod, Fin.appendEquiv, Equiv.coe_fn_mk,
    Function.comp_def, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem Matches.prod (hx : Matches E x x') (hy : Matches E y y') :
    Matches E (prod x y) (prod x' y') := by
  unfold Matches at *
  rw [move_product, hx, hy]
  rfl

private theorem move_slots {I : Type} [Fintype I] (U : I → I → ℂ)
    (x : Kernel I m) (e : Fin m ≃ Fin n) :
    Tensor.move U (slots e x) = slots e (Tensor.move U x) := by
  funext a b
  unfold slots Tensor.move
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl I)) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl I)) _ _ fun j => ?_
  rw [← e.prod_comp (fun u => U (a u) (i u)),
    ← e.prod_comp (fun v => star (U (b v) (j v)))]
  rfl

theorem Matches.slots (hx : Matches E x x') (e : Fin m ≃ Fin n) :
    Matches E (slots e x) (slots e x') := by
  unfold Matches at *
  rw [move_slots, hx]
  rfl

end UMTC.Kernel
