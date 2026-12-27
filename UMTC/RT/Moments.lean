module

public import UMTC.RT.Geometric
public import UMTC.RT.Statement
public import UMTC.Detection.LinkMoments
import UMTC.BraidColor.Evaluation
import UMTC.Braid.Evaluation
import UMTC.Intrinsic.BraidMap

/-!
# Measuring marked links by a single unmarked surgery

A list of blackboard-framed links with any pattern of common labels
determines an ordinary surgery on one smooth oriented three-manifold.
The same manifold works simultaneously for all input categories.
-/

@[expose] public section

noncomputable section

namespace UMTC

namespace MarkedLink

variable {A : Type} [Fintype A] (l : List (MarkedLink A))
    (h : ∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k)

/-- Choose the unmarked diagram before specifying the category.
In particular its choice is independent of both category universes. -/
def momentBraid : FramedBraid := (moment l h).choose

/-- One geometric Kirby sum computes the moment in the original category. -/
theorem momentBraid_eval (C : UnitaryModularCategory) :
    C.coloredSurgery (momentBraid l h) = C.D⁻¹ * C.jointMoment l := by
  rw [← C.surgeryBraid_eq_coloredSurgery, C.surgeryBraid_eq, C.presentation.surgeryBraid_eq,
    Model.surgeryBraid_eq, C.total_in_coordinates, C.jointMoment_eq]
  exact (moment l h).choose_spec C.presentation.system

theorem momentBraid_surgery (C : UnitaryModularCategory)
    (Z : OrientedThreeManifold.{0} → ℂ) (hZ : RTFormula C Z) :
    Z ((momentBraid l h).surgeryClass (momentBraid l h).surgery.smoothing) =
      (C.anomaly ^ (momentBraid l h).linkingSignature)⁻¹ * (C.D⁻¹ * C.jointMoment l) := by
  rw [hZ, UnitaryModularCategory.braidRT, momentBraid_eval]

end MarkedLink

/-- A single diagram measures the joint moment in every category. -/
theorem jointMoment_link {A : Type} [Fintype A] (l : List (MarkedLink A))
    (h : ∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) :
    ∃ b : FramedBraid, ∀ C : UnitaryModularCategory,
      C.coloredSurgery b = C.D⁻¹ * C.jointMoment l :=
  ⟨MarkedLink.momentBraid l h, MarkedLink.momentBraid_eval l h⟩

/-- All framing corrections refer to the linking matrix of the one
unmarked surgery. No evaluation of a colored manifold is required. -/
theorem jointMoment_surgery {A : Type} [Fintype A] (l : List (MarkedLink A))
    (h : ∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) :
    ∃ (b : FramedBraid) (s : b.Surgery), ∀ (C : UnitaryModularCategory)
        (Z : OrientedThreeManifold.{0} → ℂ), RTFormula C Z →
      Z (b.surgeryClass s.smoothing) =
        (C.anomaly ^ b.linkingSignature)⁻¹ * (C.D⁻¹ * C.jointMoment l) :=
  ⟨_, (MarkedLink.momentBraid l h).surgery, MarkedLink.momentBraid_surgery l h⟩

end UMTC
