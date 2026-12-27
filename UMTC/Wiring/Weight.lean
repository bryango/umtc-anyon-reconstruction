module

public import UMTC.Wiring.Shapes
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The scalar multiplying a closed contraction

The ordered cables contribute a factor D/d for each vacuum projector.
Closing the output of each elementary graph contributes its dimension.
Both factors depend only on the quantum dimensions.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder

namespace UMTC

variable {A I : Type}

namespace Wiring

theorem scale_pos (C : UMTC.Category) (ρ : A → C.Label) (X : Circuit.Tree (Tag A I)) :
    0 < scale C ρ X := by
  induction X with
  | empty => exact zero_lt_one
  | leaf t =>
    exact div_pos (Complex.zero_lt_real.mpr C.total_pos) (Complex.zero_lt_real.mpr (C.dim_pos _))
  | pair _ _ ih jh => exact mul_pos ih jh

theorem scale_ne (C : UMTC.Category) (ρ : A → C.Label) (X : Circuit.Tree (Tag A I)) :
    scale C ρ X ≠ 0 :=
  (scale_pos C ρ X).ne'

theorem scale_eq {C B : UMTC.Category} {ρ : A → C.Label} {σ : A → B.Label}
    (hD : C.D = B.D) (hd : ∀ a, C.d (ρ a) = B.d (σ a)) (X : Circuit.Tree (Tag A I)) :
    scale C ρ X = scale B σ X := by
  induction X with
  | empty => rfl
  | leaf t => exact congrArg₂ (· / ·) hD (hd (charge t))
  | pair _ _ ih jh => exact congrArg₂ (· * ·) ih jh

end Wiring

namespace Network

variable (N : Network A)

def weight (C : UMTC.Category) (ρ : A → C.Label) : ℂ :=
  Wiring.scale C ρ (Wiring.inputs N) * ∏ k, C.d (ρ (N.word k).1.output)

/-- The product of projector factors and output dimensions is strictly positive real. -/
theorem weight_pos (C : UMTC.Category) (ρ : A → C.Label) : 0 < N.weight C ρ :=
  mul_pos (Wiring.scale_pos C ρ _)
    (Finset.prod_pos fun _ _ => Complex.zero_lt_real.mpr (C.dim_pos _))

theorem weight_ne (C : UMTC.Category) (ρ : A → C.Label) : N.weight C ρ ≠ 0 :=
  (N.weight_pos C ρ).ne'

theorem weight_eq {C B : UMTC.Category} {ρ : A → C.Label} {σ : A → B.Label}
    (hD : C.D = B.D) (hd : ∀ a, C.d (ρ a) = B.d (σ a)) :
    N.weight C ρ = N.weight B σ :=
  congrArg₂ (· * ·) (Wiring.scale_eq hD hd _) (Finset.prod_congr rfl fun _ _ => hd _)

end Network

end UMTC
