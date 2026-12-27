module

public import UMTC.Foundation.Standard
public import UMTC.Foundation.Model
public import UMTC.Foundation.ModelHopf
import UMTC.Calculus.Elementary

/-!
# The standard unitary modular category of a fusion system

The orthogonal additive model has the positive dimensions, twist scalars,
normalized Hopf pairing and multiplicative central charge of the system.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Foundation

namespace UMTC.UnitaryModularCategory

variable (C : UMTC.Category)

/-- Realize the fusion system as a finite semisimple unitary ribbon category. -/
abbrev model : UnitaryModularCategory where
  A := Semisimple.model C
  sums := Semisimple.modelSums C
  dim := C.dim
  dim_pos := C.dim_pos
  dim_trace := model_dim_trace C
  hopf := C.S
  hopf_trace a b := by
    change _ = ((Real.sqrt (∑ i, C.dim i ^ 2) : ℂ) * C.S a b) • 𝟙 (𝟙_ (Model.Obj C))
    rw [C.total_sq, Real.sqrt_sq C.total_pos.le]
    exact model_hopf_trace C a b
  columns := C.coherent.modular.columns

theorem model_D : (model C).D = C.D := by
  change (Real.sqrt (∑ i, C.dim i ^ 2) : ℂ) = C.D
  rw [C.total_sq, Real.sqrt_sq C.total_pos.le]
  rfl

theorem model_qtrace {X : Model.Obj C} (f : X ⟶ X) :
    (model C).qtrace f = Model.qtrace f :=
  ((model C).unit_schur _).unique ((model C).trace_eq_smul f) (Model.ribbon_trace_eq_smul f)

theorem model_twist (a : C.Label) : (model C).twist a = C.twist a := by
  change (model C).qtrace (Model.twistMap (Model.simple C a)) / C.d a = _
  rw [model_qtrace, Model.qtrace_twist, mul_div_cancel_left₀ _ (C.d_ne a)]

theorem model_anomaly : (model C).anomaly = C.anomaly := by
  rw [anomaly, model_D]
  change (∑ a : C.Label, C.d a ^ 2 * (model C).twist a) / C.D = _
  simp only [model_twist, Data.anomaly]

end UMTC.UnitaryModularCategory
