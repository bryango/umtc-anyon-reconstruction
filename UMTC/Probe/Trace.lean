module

public import UMTC.Calculus.Trace
import UMTC.Calculus.Hopf
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Closing a product of two endomorphisms

A tensor product of two diagrams closes to a disjoint union.
The dimension identity for the fusion rules makes the trace multiplicative.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

theorem qtrace_smul (r : ℂ) (f : X ⟶ X) : qtrace (r • f) = r * qtrace f := by
  simp only [qtrace, entry_smul, Finset.mul_sum, mul_left_comm r]

theorem qtrace_tensor (f : X ⟶ X) (g : Y ⟶ Y) :
    qtrace (f ⊗ₘ g) = qtrace f * qtrace g := by
  change qtrace (tensorMap f g) = _
  simp only [qtrace, entry_tensorMap, ite_true]
  refine (sum_pair_outputs X Y (fun x y c => C.d c * (entry f x x * entry g y y))).trans ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, C.coherent.ribbon.tensor_dim]
  ac_rfl

end UMTC.Model
