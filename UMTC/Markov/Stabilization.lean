module

public import UMTC.Markov.Presentation
public import UMTC.Markov.Projector

/-!
# The second Markov move

The new strand lies in the cycle of the old rightmost strand.
The twist from closing the final crossing is exactly cancelled by changing
the extra framing of that component by the opposite integer.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory UMTC.Model UMTC.Compiler UMTC.Crossing
open scoped Classical

namespace UMTC.Markov

variable (C : UMTC.Category) {n : ℕ}

theorem closedBraid_stabilize (w : List (Crossing (n+1))) (neg : Bool)
    (x : Fin (n+1) → C.Label) (y : Fin (n+2) → C.Label)
    (hi : Fin.init y = x) (hl : y (Fin.last (n+1)) = x (Fin.last n)) :
    closedBraid C (stabilizeWord w neg) y = C.twist (x (Fin.last n)) ^ sign neg *
      closedBraid C w x := by
  have he : braidMapWord C (stabilizeWord w neg) =
      braidMapWord C w ▷ generator C ≫ signedBraid (comb C n) neg := by
    rw [stabilizeWord, eval_append]
    exact congrArg₂ (· ≫ ·) (Word.eval_snoc (.mk w) C) (Word.eval_last n neg C)
  rw [closedBraid, closedBraid, he, colorMap, hi, hl, colorMap]
  exact projected_spin (comb C n) (x (Fin.last n)) neg (colorMap C n (Fin.init x))
    (braidMapWord C w)

private theorem shift_factor (w : List (Crossing (n+1))) (neg : Bool)
    (x : Crossing.Cycle w → C.Label) :
    (∏ k, C.twist (x k) ^ shift w neg k) =
      C.twist (x (cycle w (Fin.last n))) ^ sign neg := by
  rw [Finset.prod_eq_single (cycle w (Fin.last n))]
  · rw [shift, ite_eq_left rfl]
  · intro k _ hk
    rw [shift, ite_eq_right hk, zpow_zero]
  · simp

/-- The uncorrected Kirby sum is unchanged by either compensated stabilization. -/
theorem braidSum_stabilize (w : List (Crossing (n+1))) (f : Crossing.Cycle w → ℤ) (neg : Bool) :
    C.toData.braidSum (stabilize w f neg) = C.toData.braidSum ⟨n+1,w,f⟩ := by
  apply braidSum_transport
  intro x
  rw [shift_factor]
  apply closedBraid_stabilize C w neg (x ∘ cycle w)
  · exact funext fun i => congrArg x (stabilizedCycles_castSucc w neg i)
  · exact congrArg x (stabilizedCycles_last w neg)

end UMTC.Markov
