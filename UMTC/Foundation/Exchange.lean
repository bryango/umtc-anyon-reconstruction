module

public import UMTC.Foundation.Rigidity
import UMTC.Foundation.TraceSum
import UMTC.Foundation.Local
import UMTC.Foundation.Spin

/-!
# The exchange phases of a simple object

Resolve the trace of the self-crossing into diagonal coefficients in
the fusion basis. Its ribbon closure is a single positively twisted circle.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)

/-- The exchange trace in fusion coordinates gives the topological spin. -/
theorem spin {r : B.fusion.RM} (hr : B.fusion.REntries r) (a : A.Label) :
    (∑ i, if A.a i = a ∧ A.b i = a then r i i * D.d (A.c i) else 0) = M.twist a * D.d a := by
  have h := D.trace_of_coeff a a (β_ (A.S a) (A.S a)).hom (fun i => r i i)
    (B.localR_diag hr a)
  rw [trace_braid, M.twist_hom, TauCeti.trace_smul, Functor.id_obj, D.dim_trace, smul_smul] at h
  exact smul_left_injective ℂ B.unit_id_ne h.symm

end UMTC.Foundation.Raw.Basis.Duality.Modular
