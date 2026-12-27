module

public import UMTC.Blowup.Matrix

/-!
# Absolute framings in the split union

The diagonal of the integral linking matrix gives the surgery framings
including all self-crossings in the chosen projection.
-/

public section

noncomputable section

namespace UMTC.FramedBraid

open Blowup

/-- The original components retain their absolute framings,
and the new circle has absolute framing `p`. -/
theorem addUnknot_link_framing (b : FramedBraid) (p : ℤ)
    (c : Crossing.Cycle b.word ⊕ Unit) :
    (b.addUnknot p).link.framing ((components b.word).symm c) =
      Sum.elim (fun i : Crossing.Cycle b.word => b.link.framing i) (fun _ => p) c := by
  erw [← linkingMatrix_diag, linkingMatrix_addUnknot]
  rcases c with c | ⟨⟩
  · exact b.linkingMatrix_diag c
  · rfl

end UMTC.FramedBraid
