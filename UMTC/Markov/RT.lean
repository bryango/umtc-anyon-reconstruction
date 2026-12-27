module

public import UMTC.Markov.Matrix
public import UMTC.RT.Statement
public import UMTC.Intrinsic.BraidMap
import UMTC.Foundation.BraidMap
import UMTC.BraidColor.Evaluation
import UMTC.Braid.Evaluation

/-!
# The RT sum on framed Markov classes

The intrinsic sum of colored categorical traces and the signature of the
integral linking matrix descend separately. Hence the full oriented
surgery formula descends for any value of the framing anomaly.
-/

@[expose] public section

noncomputable section

namespace UMTC.Markov

variable {b d : FramedBraid}

theorem linkingSignature_eq (h : Equivalent b d) : b.linkingSignature = d.linkingSignature :=
  (show b.signature = b.linkingSignature from b.signature_linkingMatrix).symm.trans
    ((signature_eq h).trans d.signature_linkingMatrix)

theorem surgeryBraid_eq (C : PresentedCategory) (h : Equivalent b d) :
    C.surgeryBraid b = C.surgeryBraid d := by
  rw [C.surgeryBraid_eq, C.surgeryBraid_eq, Model.surgeryBraid_eq, Model.surgeryBraid_eq,
    braidSum_eq C.system h]

variable (C : UnitaryModularCategory)

/-- The intrinsic Kirby sum of colored closures is Markov invariant. -/
theorem coloredSurgery_eq (h : Equivalent b d) : C.coloredSurgery b = C.coloredSurgery d := by
  rw [← C.surgeryBraid_eq_coloredSurgery, ← C.surgeryBraid_eq_coloredSurgery,
    C.surgeryBraid_eq, C.surgeryBraid_eq, surgeryBraid_eq C.presentation h]

/-- Arbitrary framed Markov moves preserve the signature-corrected surgery formula. -/
theorem braidRT_eq (h : Equivalent b d) : C.braidRT b = C.braidRT d := by
  rw [UnitaryModularCategory.braidRT, UnitaryModularCategory.braidRT, linkingSignature_eq h,
    coloredSurgery_eq C h]

/-- The RT surgery weight on the quotient by framed Markov equivalence. -/
def partition : Link → ℂ :=
  Quotient.lift C.braidRT (fun _ _ h => braidRT_eq C h)

@[simp] theorem partition_closure (b : FramedBraid) :
    partition C (closure b) = C.braidRT b := rfl

theorem forall_partition_iff (D : UnitaryModularCategory) :
    (∀ L : Link, partition C L = partition D L) ↔ ∀ b : FramedBraid, C.braidRT b = D.braidRT b :=
  ⟨fun h b => h (closure b), fun h L => Quotient.inductionOn L h⟩

end UMTC.Markov
