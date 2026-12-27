module

public import UMTC.Calculus.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The trace of a self-braiding

Closing a crossing identifies the two external summands.
On each remaining summand the spin–statistics relation evaluates
the trace over fusion channels as a single twist.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

private theorem diagonal_crossing {X : Obj C} (f : X ⟶ X) (p : Pair X X) :
    entry (tensorMap f (𝟙 X) ≫ braidMap X X) p p =
      if p.x = p.y then entry f p.x p.x * C.r p.i p.i else 0 := by
  rw [entry_comp]
  erw [braidMap_sum_right p (fun x y i =>
    if p.i = i then entry f p.x x * entry (𝟙 X) p.y y else 0)]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq, entry_id]
  by_cases h : p.x = p.y
  · simp [h]
  · simp [h, Ne.symm h]

/-- Taking the partial quantum trace of the self-braiding gives the twist,
as tested against any endomorphism of the remaining strand. -/
theorem trace_braid_spin (X : Obj C) (f : X ⟶ X) :
    qtrace (tensorMap f (𝟙 X) ≫ braidMap X X) = qtrace (f ≫ twistMap X) := by
  let k := fun (x y : X.ι) (i : C.Index) =>
    if x = y then entry f x x *
      (if (C.channel i).1 = X.grade x ∧ (C.channel i).2.1 = X.grade x
       then C.r i i * C.d (C.channel i).2.2 else 0)
    else 0
  have hk (x y : X.ι) (i : C.Index) (h : k x y i ≠ 0) :
      (C.channel i).1 = X.grade x ∧ (C.channel i).2.1 = X.grade y := by
    unfold k at h
    split at h
    · subst y
      split at h
      · assumption
      · simp at h
    · contradiction
  calc
    _ = ∑ p : Pair X X, k p.x p.y p.i := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [diagonal_crossing, Pair.grade]
      by_cases h : p.x = p.y
      · simp only [k, p.left, p.right, h, and_self, ite_true]
        ac_rfl
      · simp [k, h]
    _ = _ := by
      rw [pair_sum k hk, qtrace]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [k, ← Finset.ite_sum_zero, Fintype.sum_ite_eq, ← Finset.mul_sum,
        C.coherent.ribbon.spin]
      simp only [entry_comp, entry_twistMap, mul_ite, mul_zero, Fintype.sum_ite_eq']
      ac_rfl

end UMTC.Model
