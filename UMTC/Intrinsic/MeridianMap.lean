module

public import UMTC.Intrinsic.Meridian
public import UMTC.Ambient.Classification
public import UMTC.Calculus.Exterior
import UMTC.Intrinsic.ClosureMap
import UMTC.Calculus.RibbonTrace

/-!
# Realization of the meridian

The two evaluations agree after transporting the open cable.
The right dual comparison appears only on the strand being closed.
-/

public section

open CategoryTheory MonoidalCategory

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- The realized simple meridian acts by the ribbon partial trace in the given category. -/
theorem map_meridian (X : Model.Obj C.system) (s : C.system.Label) :
    C.realization.F.map (LinkExterior.meridian X s) = C.meridian (C.realization.F.obj X) s := by
  let Y := Model.simple C.system s
  have h : LinkExterior.meridian X s =
      Closure.partialTrace X Y ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [LinkExterior.meridian, Model.partialTrace_ribbon]
    simp only [Closure.partialTrace, Closure.openLeg, Closure.closeLeg, Category.assoc]
    rfl
  rw [h]
  exact Closure.map_doubleBraiding C.realization.F C.realization.twist X Y

/-- The encircled cable can be changed by any morphism at either end. -/
@[reassoc]
theorem meridian_naturality {X Y : C.Carrier} (u : X ⟶ Y) (s : C.system.Label) :
    u ≫ C.meridian Y s = C.meridian X s ≫ u := by
  unfold meridian
  apply Closure.partialTrace_naturality
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right,
    Category.assoc]

end UMTC.PresentedCategory
