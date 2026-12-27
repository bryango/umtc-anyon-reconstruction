module

public import UMTC.Smoothing.Realization
public import UMTC.Filling.Blackboard

/-!
# Oriented smoothing and the meridian equation for the same surgery
-/

public section

namespace UMTC

/-- Smooth surgery with the meridian slope of the integer-framed link. -/
noncomputable def FramedBraid.surgery (b : FramedBraid) : b.Surgery :=
  ⟨Filling.relativeSmoothing.choose b, b.surgery_meridian_absolute⟩

end UMTC
