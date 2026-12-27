module

public import UMTC.Intrinsic.Trace
public import UMTC.Ambient.Classification
public import UMTC.Calculus.RibbonTrace
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Balanced

/-!
# Preservation of the ribbon trace under realization

A braided functor preserving the twist is pivotal for the induced pivotal structures.
The unit comparison then transports a scalar multiple of the identity to the same scalar.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.PresentedCategory

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable (C : PresentedCategory)

/-- The actual ribbon trace agrees with the finite sum over fusion paths. -/
theorem qtrace_map {X : Model.Obj C.system} (f : X ⟶ X) :
    C.qtrace (C.realization.F.map f) = Model.qtrace f := by
  let _ : C.realization.F.IsPivotal :=
    C.realization.F.isPivotal_pivotalOfBalanced_iff.mpr ⟨C.realization.twist⟩
  apply C.qtrace_eq_of_trace
  rw [C.realization.F.trace_map, Model.ribbon_trace_eq_smul, C.realization.F.map_smul,
    C.realization.F.map_id (Model.unitObj C.system), Linear.smul_comp, Linear.comp_smul]
  erw [CategoryTheory.Category.id_comp, Functor.Monoidal.ε_η]

end UMTC.PresentedCategory
