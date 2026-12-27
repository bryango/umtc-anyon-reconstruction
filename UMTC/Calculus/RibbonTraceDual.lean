module

public import UMTC.Calculus.Trace
import UMTC.Calculus.Hopf
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Traces on dual objects

A summand and its dual have the same quantum dimension.
Closing the dual leg of the standard cup or cap therefore computes
the quantum trace on the dual object.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

theorem qtrace_dual_id (X : Obj C) : qtrace (𝟙 (dual X)) = qtrace (𝟙 X) := by
  simp only [qtrace, entry_id, ite_true, mul_one]
  exact Finset.sum_congr rfl fun _ _ => C.coherent.ribbon.dual_dim _

theorem qtrace_tensor_id (X Y : Obj C) :
    qtrace (𝟙 (tensor X Y)) = qtrace (𝟙 X) * qtrace (𝟙 Y) := by
  simp only [qtrace, entry_id, ite_true, mul_one]
  refine (sum_pair_outputs X Y (fun _ _ c => C.d c)).trans ?_
  simp only [C.coherent.ribbon.tensor_dim, Finset.sum_mul_sum]

/-- Close a dual endomorphism with the cup and its adjoint. -/
theorem cup_trace_dual (X : Obj C) (f : dual X ⟶ dual X) :
    qtrace f = entry (cup X ≫ tensorMap (𝟙 X) f ≫ dagger (cup X)) () () := by
  erw [qtrace, entry_comp]
  have hi : Function.Injective (cupPoint X) := fun _ _ h => congrArg Pair.x h
  refine Fintype.sum_of_injective (cupPoint X) hi _ _ ?_ ?_
  · intro p hp
    have h : p ≠ cupPoint X p.x := fun e => hp ⟨p.x, e.symm⟩
    rw [entry_cup X () p, ite_eq_right h, zero_mul]
  · intro x
    erw [dual_grade, C.coherent.ribbon.dual_dim, entry_cupPoint X () x, entry_comp,
      Fintype.sum_eq_single (cupPoint X x)]
    · have hs : star (rootDim C (X.grade x)) = rootDim C (X.grade x) := by
        simp [rootDim, Complex.star_def]
      erw [entry_tensorMap, entry_id, ite_eq_left rfl, ite_eq_left rfl, one_mul,
        entry_dagger, entry_cupPoint X () x, hs, ← rootDim_sq, sq]
      change _ = rootDim C (X.grade x) * (entry f x x * rootDim C (X.grade x))
      ac_rfl
    · intro p hp
      erw [entry_dagger, entry_cup X () p]
      split
      · rename_i he
        have h : (cupPoint X x).x ≠ p.x :=
          fun hx => hp (he.trans (congrArg (cupPoint X) hx.symm))
        rw [entry_tensorMap, entry_id, ite_eq_right h, zero_mul, ite_self, zero_mul]
      · rw [star_zero, mul_zero]

/-- Close a dual endomorphism with the cap and its adjoint. -/
theorem cap_trace_dual (X : Obj C) (f : dual X ⟶ dual X) :
    qtrace f = entry (dagger (cap X) ≫ tensorMap f (𝟙 X) ≫ cap X) () () := by
  erw [qtrace, entry_comp]
  have hi : Function.Injective (capPoint X) := fun _ _ h => congrArg Pair.y h
  refine Fintype.sum_of_injective (capPoint X) hi _ _ ?_ ?_
  · intro p hp
    have h : p ≠ capPoint X p.y := fun e => hp ⟨p.y, e.symm⟩
    erw [entry_dagger, entry_cap X p (), ite_eq_right h, star_zero, zero_mul]
  · intro x
    erw [dual_grade, C.coherent.ribbon.dual_dim, entry_dagger, entry_capPoint X x (),
      entry_comp, Fintype.sum_eq_single (capPoint X x)]
    · erw [entry_tensorMap, entry_id, ite_eq_left rfl, ite_eq_left rfl, mul_one,
        entry_capPoint X x (), ← capCoeff_norm]
      change _ = star (capCoeff C (X.grade x)) * (entry f x x * capCoeff C (X.grade x))
      ac_rfl
    · intro p hp
      rw [entry_cap X p ()]
      split
      · rename_i he
        have h : (capPoint X x).y ≠ p.y :=
          fun hx => hp (he.trans (congrArg (capPoint X) hx.symm))
        rw [entry_tensorMap, entry_id, ite_eq_right h, mul_zero, ite_self, zero_mul]
      · rw [mul_zero]

end UMTC.Model
