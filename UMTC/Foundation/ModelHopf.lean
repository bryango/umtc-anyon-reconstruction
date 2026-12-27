module

public import UMTC.Calculus.RibbonTrace
import UMTC.Calculus.Hopf
import UMTC.Calculus.Elementary

/-!
# Closing simple strands of the additive model

The categorical ribbon trace of an unknot is its positive dimension.
A Hopf link is the trace of the double braiding and gives the normalized
Hopf matrix multiplied by the total dimension.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Foundation

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

theorem model_dim_trace (C : UMTC.Category) (a : C.Label) :
    TauCeti.trace (𝟙 (simple C a)) = C.d a • 𝟙 (𝟙_ (Obj C)) := by
  rw [ribbon_trace_eq_smul, qtrace_id_simple]
  rfl

theorem model_hopf_trace (C : UMTC.Category) (a b : C.Label) :
    TauCeti.trace ((β_ (simple C a) (simple C b)).hom ≫ (β_ (simple C b) (simple C a)).hom) =
      (C.D * C.S a b) • 𝟙 (𝟙_ (Obj C)) := by
  have ht := encircle_trace a (𝟙 (simple C b))
  erw [tensorMap_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
    qtrace_simple, encircle, entry_central, ite_eq_left rfl] at ht
  change qtrace _ = C.d b * (C.D * C.S a b / C.d b) at ht
  rw [mul_div_cancel₀ _ (C.d_ne b)] at ht
  rw [ribbon_trace_eq_smul]
  exact congrArg (fun z : ℂ => z • 𝟙 (unitObj C)) ht

end UMTC.Foundation
