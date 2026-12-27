module

public import UMTC.Intrinsic.Weights
public import UMTC.Intrinsic.TraceMap
import UMTC.Calculus.Elementary
import UMTC.Presentation.Normalization

/-!
# Fusion coordinates of the surgery weights

Preservation of the identity and twist determines both traces of a simple strand.
The positive square root fixes the normalization of the Gauss sum.
-/

public section

open CategoryTheory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

theorem d_eq (a : C.system.Label) : C.d a = C.system.d a := by
  have h := C.qtrace_map (𝟙 (Model.simple C.system a))
  rw [C.realization.F.map_id, Model.qtrace_id_simple] at h
  exact h

theorem qtrace_twist (a : C.system.Label) :
    C.qtrace (BalancedCategory.twist.hom.app (C.strand a)) =
      C.system.d a * C.system.twist a := by
  have h := C.qtrace_map (BalancedCategory.twist.hom.app (Model.simple C.system a))
  rw [C.realization.twist] at h
  exact h.trans (Model.qtrace_twist C.system a)

theorem twist_eq (a : C.system.Label) : C.twist a = C.system.twist a := by
  rw [twist, qtrace_twist, d_eq, mul_div_cancel_left₀ _ (C.system.d_ne a)]

theorem D_eq : C.D = C.system.D := by
  simp only [D, d_eq, Data.d, Complex.normSq_ofReal, ← sq, C.system.total_sq,
    Real.sqrt_sq C.system.total_pos.le, Data.D]

theorem anomaly_eq : C.anomaly = C.system.anomaly := by
  simp only [anomaly, d_eq, twist_eq, D_eq, Data.anomaly]

end UMTC.PresentedCategory
