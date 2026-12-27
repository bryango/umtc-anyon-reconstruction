module

public import UMTC.Calculus.Definitions
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The quantum trace

Closing an endomorphism with the cup and its adjoint recovers the sum of the
diagonal entries weighted by their quantum dimensions.
The cap and its adjoint give the same trace from the other side.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

theorem qtrace_cyclic (f : X ⟶ Y) (g : Y ⟶ X) :
    qtrace (f ≫ g) = qtrace (g ≫ f) := by
  simp only [qtrace, entry_comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : entry f x y = 0
  · simp [h]
  · rw [support h, mul_comm (entry f x y)]

theorem qtrace_dagger (f : X ⟶ X) : qtrace (dagger f) = star (qtrace f) := by
  simp [qtrace, star_sum, star_mul', Data.d, Complex.star_def]

private theorem star_rootDim (C : UMTC.Category) (a : C.Label) :
    star (rootDim C a) = rootDim C a := by
  simp [rootDim, Complex.star_def]

/-- Close the second tensor factor with the adjoint of the cup. -/
theorem qtrace_cup (f : X ⟶ X) :
    qtrace f = entry (cup X ≫ tensorMap f (𝟙 (dual X)) ≫ dagger (cup X)) () () := by
  erw [qtrace, entry_comp]
  have hi : Function.Injective (cupPoint X) := fun _ _ h => congrArg Pair.x h
  refine Fintype.sum_of_injective (cupPoint X) hi _ _ ?_ ?_
  · intro p hp
    have h : p ≠ cupPoint X p.x := fun e => hp ⟨p.x, e.symm⟩
    rw [entry_cup X () p, ite_eq_right h, zero_mul]
  · intro x
    erw [entry_cupPoint X () x, entry_comp, Fintype.sum_eq_single (cupPoint X x)]
    · erw [entry_tensorMap, entry_id, ite_eq_left rfl, ite_eq_left rfl, mul_one,
        entry_dagger, entry_cupPoint X () x, star_rootDim, ← rootDim_sq, sq]
      change _ = rootDim C (X.grade x) * (entry f x x * rootDim C (X.grade x))
      ac_rfl
    · intro p hp
      erw [entry_dagger, entry_cup X () p]
      split
      · rename_i he
        have h : (cupPoint X x).y ≠ p.y := by
          intro hx
          have hy : p.y = p.x := congrArg Pair.y he
          exact hp (he.trans (congrArg (cupPoint X) (hx.trans hy).symm))
        rw [entry_tensorMap, entry_id, ite_eq_right h, mul_zero, ite_self, zero_mul]
      · rw [star_zero, mul_zero]

/-- The phase chosen by the first zigzag has the required norm for the other closure. -/
theorem capCoeff_norm (C : UMTC.Category) (a : C.Label) :
    star (capCoeff C a) * capCoeff C a = C.d a := by
  have h : overlap C a * star (overlap C a) * C.d a ^ 2 = 1 := C.coherent.snake a
  rw [capCoeff, star_inv₀, ← mul_inv]
  apply inv_eq_of_mul_eq_one_right
  rw [star_mul', star_rootDim, ← h]
  rw [← rootDim_sq, sq, sq]
  ac_rfl

/-- Close the first tensor factor with the adjoint of the cap. -/
theorem qtrace_cap (f : X ⟶ X) :
    qtrace f = entry (dagger (cap X) ≫ tensorMap (𝟙 (dual X)) f ≫ cap X) () () := by
  erw [qtrace, entry_comp]
  have hi : Function.Injective (capPoint X) := fun _ _ h => congrArg Pair.y h
  refine Fintype.sum_of_injective (capPoint X) hi _ _ ?_ ?_
  · intro p hp
    have h : p ≠ capPoint X p.y := fun e => hp ⟨p.y, e.symm⟩
    erw [entry_dagger, entry_cap X p (), ite_eq_right h, star_zero, zero_mul]
  · intro x
    erw [entry_dagger, entry_capPoint X x (), entry_comp, Fintype.sum_eq_single (capPoint X x)]
    · erw [entry_tensorMap, entry_id, ite_eq_left rfl, ite_eq_left rfl, one_mul,
        entry_capPoint X x (), ← capCoeff_norm]
      change _ = star (capCoeff C (X.grade x)) * (entry f x x * capCoeff C (X.grade x))
      ac_rfl
    · intro p hp
      rw [entry_cap X p ()]
      split
      · rename_i he
        have h : (capPoint X x).x ≠ p.x := by
          intro hx
          have hy : p.x = p.y := congrArg Pair.x he
          exact hp (he.trans (congrArg (capPoint X) (hx.trans hy).symm))
        rw [entry_tensorMap, entry_id, ite_eq_right h, zero_mul, ite_self, zero_mul]
      · rw [mul_zero]

end UMTC.Model
