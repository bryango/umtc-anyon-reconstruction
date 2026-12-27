module

public import UMTC.RT.Unmarked
public import UMTC.RT.WeightedObservation
public import UMTC.RT.Reconstruction
import UMTC.Presentation.Anomaly
import UMTC.Presentation.Unit

/-!
# Joint surgery with duality constraints

All factors in a mixed moment share the same assignment of simple
objects to names, and the same assignment of duals to the second copy.
Removing the signature and sphere factors gives the moment itself.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

/-- A blackboard-framed link whose marks specify names and their duals. -/
abbrev DualProbe (A : Type) := {L : MarkedLink (A ⊕ A) //
  ∀ k, L.link.framing k = L.braid.blackboard k}

namespace DualProbe

variable {A : Type} [Fintype A] (l : List (DualProbe A))

omit [Fintype A] in
theorem blackboard : ∀ L ∈ l.map Subtype.val, ∀ k, L.link.framing k = L.braid.blackboard k := by
  intro L hL
  obtain ⟨P, _, rfl⟩ := List.mem_map.mp hL
  exact P.property

/-- The braid depends only on the list of probes. -/
def surgeryBraid : FramedBraid :=
  (MarkedLink.joint_dual_moment (l.map Subtype.val) (blackboard l)).choose

variable (C : UnitaryModularCategory)

/-- Evaluate a probe in the given category on an assignment and its dual. -/
def value (ρ : A → C.Label) (P : DualProbe A) : ℂ :=
  C.observation P.val (Sum.elim ρ (C.presentation.system.duality.dual ∘ ρ))

/-- The product of the base weights and duality tests, one factor per name. -/
def weight (ρ : A → C.Label) : ℂ :=
  ∏ a : A, C.presentation.system.D * C.presentation.system.d (ρ a) ^ 2

/-- Remove the two standard normalization factors on the actual smooth surgery. -/
def measured (Z : OrientedThreeManifold.{0} → ℂ) : ℂ :=
  let b := surgeryBraid l
  C.D * (C.anomaly ^ b.linkingSignature * Z (b.surgeryClass b.surgery.smoothing))

theorem measured_eq (Z : OrientedThreeManifold.{0} → ℂ) (hZ : RTFormula C Z) :
    measured l C Z =
      ∑ ρ : A → C.Label, weight C ρ * (l.map (value C ρ)).prod := by
  have h := (MarkedLink.joint_dual_moment (l.map Subtype.val) (blackboard l)).choose_spec
    C.presentation.system
  unfold measured
  dsimp only
  rw [hZ, C.braidRT_eq, Category.braidRT, C.anomaly_eq,
    ← show (surgeryBraid l).signature = (surgeryBraid l).linkingSignature from
        (surgeryBraid l).signature_linkingMatrix,
    mul_inv_cancel_left₀ (zpow_ne_zero _ C.presentation.system.anomaly_ne),
    C.total_in_coordinates, surgeryBraid, h, mul_inv_cancel_left₀ C.presentation.system.D_ne]
  have hv (ρ : A → C.Label) : value C ρ = fun P : DualProbe A =>
      P.val.observe C.presentation.system
        (Sum.elim ρ (C.presentation.system.duality.dual ∘ ρ)) :=
    funext fun P => C.observation_eq P.val _
  simp only [List.map_map, Function.comp_def, weight, hv]
  rfl

end DualProbe

end UMTC
