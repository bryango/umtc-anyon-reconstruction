module

public import UMTC.Topology.BasicInputs

/-!
# Contraction of the boundary torus to its core

In each transverse disk the straight radius joins the meridian to the origin.
The longitude stays fixed throughout the homotopy.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry

/-- Collapse the meridional circles to the core inside the closed tube. -/
theorem radial_homotopy {L : OrientedLink} (T : L.Tubes) (c : L.Component) :
    ∃ H : Time × Torus → Point, Continuous H ∧
      (∀ x, H (0,x) = T.boundary c x) ∧ (∀ x, H (1,x) = L.circle c x.1) ∧
      ∀ p, H p ∈ closure (T.inside c) := by
  let z : Time × Torus → ℂ := fun p => (1 - p.1.val) • (T.meridian c p.2.2).val
  have hz (p : Time × Torus) : ‖z p‖ ≤ T.radius c := by
    unfold z
    rw [norm_smul, T.meridian_norm,
      Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2)]
    exact mul_le_of_le_one_left (T.radius_pos c).le (sub_le_self _ p.1.property.1)
  let d : Time × Torus → RoundDisk := fun p => ⟨z p, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hz p).trans (T.radius_lt_one c).le⟩
  refine ⟨fun p => T.coord c (p.2.1, d p), ?_, ?_, ?_, ?_⟩
  · have hc : Continuous z :=
      (continuous_const.sub continuous_fst.subtypeVal).smul
        (((T.meridian_continuous c).comp continuous_snd.snd).subtypeVal)
    exact (T.embedding c).continuous.comp (continuous_snd.fst.prodMk (hc.subtype_mk _))
  · intro x
    apply congrArg (fun w => T.coord c (x.1, w))
    exact Subtype.ext (by simp [d, z])
  · intro x
    rw [← T.core c x.1]
    apply congrArg (fun w => T.coord c (x.1, w))
    exact Subtype.ext (by simp [d, z, roundOrigin])
  · intro p
    rw [T.closure_inside]
    exact ⟨(p.2.1, d p), hz p, rfl⟩

end UMTC.Topology
