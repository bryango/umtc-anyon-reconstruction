module

public import UMTC.Intrinsic.Bases
public import UMTC.Intrinsic.Trace
public import Mathlib.Analysis.Real.Sqrt

/-!
# Intrinsic surgery weights

An untwisted circle gives the dimension. The ratio of a once-twisted circle
to the untwisted one gives the twist eigenvalue.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- Quantum dimension of a simple strand. -/
def d (a : C.system.Label) : ℂ := C.qtrace (𝟙 (C.strand a))

/-- Twist eigenvalue of a simple strand. -/
def twist (a : C.system.Label) : ℂ :=
  C.qtrace (BalancedCategory.twist.hom.app (C.strand a)) / C.d a

/-- Positive total quantum dimension. -/
def D : ℂ := Real.sqrt (∑ a, Complex.normSq (C.d a))

/-- Normalized positive Gauss sum. -/
def anomaly : ℂ := (∑ a, C.d a ^ 2 * C.twist a) / C.D

end UMTC.PresentedCategory
