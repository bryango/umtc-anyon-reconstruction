module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The handle slide as a change of charges

The distinguished component carries a parallel copy of component `a`.
Its total charge is the sum of the two, and every other charge is
unchanged. Subtraction gives the inverse over the integers.
-/

@[expose] public section

namespace UMTC.SlideForm

variable {A I J R : Type} [CommRing R] (a : A)

/-- Add the charge on the sliding component to the distinguished charge. -/
def shear : (Option A → R) ≃ₗ[R] (Option A → R) where
  toFun x := fun i => i.elim (x (some a) + x none) (fun b => x (some b))
  invFun x := fun i => i.elim (x none - x (some a)) (fun b => x (some b))
  left_inv x := by
    funext i
    cases i with
    | none => exact add_sub_cancel_left _ _
    | some b => rfl
  right_inv x := by
    funext i
    cases i with
    | none => exact add_sub_cancel _ _
    | some b => rfl
  map_add' x y := by
    funext i
    cases i with
    | none => exact add_add_add_comm _ _ _ _
    | some b => rfl
  map_smul' r x := by
    funext i
    cases i with
    | none => exact (mul_add _ _ _).symm
    | some b => rfl

theorem shear_none (x : Option A → R) : shear a x none = x (some a) + x none := rfl

theorem shear_some (x : Option A → R) (b : A) : shear a x (some b) = x (some b) := rfl

variable (src : I ≃ Option A) (tgt : J ≃ Option A)

/-- Pull the charges of the slid diagram back to the original components. -/
def change : (J → R) ≃ₗ[R] (I → R) :=
  ((LinearEquiv.funCongrLeft R R tgt.symm).trans (shear a)).trans
    (LinearEquiv.funCongrLeft R R src)

theorem change_apply (x : J → R) :
    change a src tgt x = shear a (x ∘ tgt.symm) ∘ src := rfl

end UMTC.SlideForm
