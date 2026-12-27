module

public import UMTC.Kirby.Moves
public import UMTC.RT.Partition
import UMTC.Blowup.Kirby
import UMTC.Markov.RT
import UMTC.Slide.Invariant

/-!
# Descent through the Kirby moves

The anomaly compensates a unit-framed blow-up. In a handle slide both
the uncorrected sum and the signature remain unchanged separately.
-/

@[expose] public section

noncomputable section

namespace UMTC.Kirby

variable (C : UnitaryModularCategory) {b d : FramedBraid}

theorem invariant_step (h : Move b d) : C.braidRT b = C.braidRT d := by
  cases h with
  | markov h => exact Markov.braidRT_eq C (.rel _ _ h)
  | blowup _ p hp => exact C.braidRT_addUnknot _ p hp
  | slide a g labels hg t => exact Slide.braidRT_slide a g labels hg t C

theorem invariant (h : Equivalent b d) : C.braidRT b = C.braidRT d := by
  induction h with
  | rel _ _ h => exact invariant_step C h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- The RT sum as a function on the quotient by the explicit moves. -/
def partition : SurgeryClass → ℂ :=
  Quotient.lift C.braidRT (fun _ _ h => invariant C h)

@[simp] theorem partition_ofBraid (b : FramedBraid) :
    partition C (ofBraid b) = C.braidRT b := rfl

/-- The topological completeness theorem gives presentation independence
for every category, with no additional input about its RT sum. -/
theorem independence (h : Complete) : SurgeryIndependence C :=
  fun b s d t e => invariant C (h b s d t e)

end UMTC.Kirby
