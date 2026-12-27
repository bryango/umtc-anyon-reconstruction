module

public import UMTC.Calculus.RibbonTraceComparison
public import UMTC.Calculus.RibbonTraceNorm
public import UMTC.Calculus.Hopf
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Partial quantum trace

Closing the rightmost strand of a product with the cup and its adjoint
gives the unique endomorphism with the expected pairings against all coupons.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Model

variable {C : UMTC.Category}

/-- The dimension normalization makes the comparison with the nested dual unitary. -/
theorem dualTensor_unitary (X Y : Obj C) :
    IsUnitary (rightDualIso (dualPair (X ⊗ Y)) (nested (dualPair X) (dualPair Y))).hom :=
  comparison_unitary _ (nested_cup_norm X Y) (nested_cap_norm X Y)

/-- Nested closure agrees with closure of the tensor product. -/
theorem qtrace_partialTrace (X Y : Obj C) (f : X ⊗ Y ⟶ X ⊗ Y) :
    qtrace f = qtrace (partialTrace X Y f) := by
  rw [qtrace_pair _ (dualTensor_unitary X Y), qtrace_cup (partialTrace X Y f)]
  exact congrArg (fun g : unitObj C ⟶ unitObj C => entry g () ())
    (nested_close (dualPair X) (dualPair Y) f)

private theorem insertCup_slide {A : Type*} [CategoryTheory.Category A] [MonoidalCategory A]
    (X Y Z : A) (e : 𝟙_ A ⟶ Y ⊗ Z) (g : X ⟶ X) :
    insertCup X e ≫ (g ▷ Y) ▷ Z = g ≫ insertCup X e := by
  unfold insertCup
  calc
    _ = (ρ_ X).inv ≫ (X ◁ e ≫ g ▷ (Y ⊗ Z)) ≫ (α_ X Y Z).inv := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem partialTrace_comp (X Y : Obj C) (g : X ⟶ X) (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTrace X Y (g ▷ Y ≫ f) = g ≫ partialTrace X Y f := by
  unfold partialTrace
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc, insertCup_slide, Category.assoc]

theorem qtrace_partialTrace_comp (X Y : Obj C) (g : X ⟶ X) (f : X ⊗ Y ⟶ X ⊗ Y) :
    qtrace (g ▷ Y ≫ f) = qtrace (g ≫ partialTrace X Y f) := by
  rw [qtrace_partialTrace X Y, partialTrace_comp]

end UMTC.Model
