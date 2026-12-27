module

public import UMTC.Calculus.RibbonTrace
public import UMTC.Model.Summands
public import UMTC.Model.Linear

/-!
# The parallel of a Kirby component

Rotating the V-leg identifies a splitting into V and B with an arrow
from the dual of V tensored with the original input. The band sum
exchanges the external V strand with the parallel V strand on the cable.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Slide

variable {C : UMTC.Category} {V J B : Obj C}

/-- Rotate the first output to the input using a cap. -/
def rotate (v : J ⟶ V ⊗ B) : dual V ⊗ J ⟶ B :=
  dual V ◁ v ≫ removeCap B (cap V)

/-- Expose the same output with a cup. -/
def unrotate (h : dual V ⊗ J ⟶ B) : J ⟶ V ⊗ B :=
  (λ_ J).inv ≫ cup V ▷ J ≫ (α_ V (dual V) J).hom ≫ V ◁ h

/-- A crossing joining the parallel copy to the external strand. -/
def cross (V B : Obj C) : V ⊗ (V ⊗ B) ⟶ V ⊗ (V ⊗ B) :=
  (α_ V V B).inv ≫ (β_ V V).hom ▷ B ≫ (α_ V V B).hom

/-- A tangle with a distinguished open component B, natural in its cable color. -/
structure Family (V : Obj C) where
  act (B : Obj C) : V ⊗ B ⟶ V ⊗ B
  natural : ∀ {B B' : Obj C} (h : B ⟶ B'), V ◁ h ≫ act B' = act B ≫ V ◁ h

end UMTC.Slide
