module

public import UMTC.Embedding.Parallel
public import UMTC.Embedding.Twist

/-!
# Twisting a closed braid in its product neighborhoods

Increasing braid angle, increasing log radius and decreasing height
form a positive frame. We use these last two directions as the transverse
coordinates, so a positive integer gives positive turns of the ribbon.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

open Geometry

/-- Convert a positive transverse frame to the radius and height coordinates. -/
def page (v : Plane) : Plane := (v.1, -v.2)

theorem page_involutive : Function.Involutive page := by
  intro v
  simp [page]

theorem page_norm (v : Plane) : ‖page v‖ = ‖v‖ := by
  simp [page, Prod.norm_def]

def pageDisk (z : Disk) : Disk :=
  ⟨page z.val, by
    simpa only [Metric.mem_closedBall, dist_zero_right, page_norm] using z.property⟩

theorem pageDisk_embedding : Topology.IsClosedEmbedding pageDisk := by
  have hc : Continuous pageDisk :=
    (((continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_snd.comp continuous_subtypeVal).neg)).subtype_mk _
  exact hc.isClosedEmbedding fun _ _ h =>
    Subtype.ext (page_involutive.injective (congrArg Subtype.val h))

@[simp] theorem pageDisk_origin : pageDisk origin = origin := by
  apply Subtype.ext
  simp [pageDisk, origin, page]

namespace Braid

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (k : Cycles.Component σ → ℤ)

/-- A tube with the prescribed twist relative to the page framing. -/
def twisted (c : Cycles.Component σ) (x : Loop × RoundDisk) : Point :=
  B.solid c (x.1, pageDisk (rotateDisk (k c) x.1 x.2))

theorem twisted_core (c : Cycles.Component σ) (θ : Loop) :
    B.twisted k c (θ,roundOrigin) = B.closure.circle c θ := by
  simp only [twisted, rotateDisk_origin, pageDisk_origin, B.solid_core]

theorem twisted_embedding (c : Cycles.Component σ) :
    Topology.IsClosedEmbedding (B.twisted k c) :=
  (B.solid_embedding c).comp
    ((Topology.IsClosedEmbedding.id.prodMap pageDisk_embedding).comp (rotateDisk_embedding (k c)))

theorem twisted_disjoint :
    Pairwise fun a b => Disjoint (Set.range (B.twisted k a)) (Set.range (B.twisted k b)) := by
  intro a b hab
  exact (B.solid_disjoint hab).mono
    (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _)

theorem twisted_edge (c : Cycles.Component σ) (i : Fin ((cycleIndex σ).length c))
    (t : Time) (z : RoundDisk) :
    B.twisted k c (wrap (slot i t),z) =
      torus (wrap t) (B.strand ((cycleIndex σ).edge ⟨c,i⟩) t +
        B.radius • page (rotateDisk (k c) (wrap (slot i t)) z).val) :=
  B.solid_edge c i t _

private theorem offset_mem (c : Cycles.Component σ) (θ : Loop) {p q : Plane}
    (h : dist p q < B.radius / 2) :
    ∃ z : RoundDisk, q + B.radius • page (rotateDisk (k c) θ z).val = p := by
  let v := B.radius⁻¹ • (p - q)
  have hv : ‖page v‖ ≤ 1 / 2 := by
    rw [page_norm, show v = _ from rfl, norm_smul, norm_inv, Real.norm_of_nonneg B.radius_pos.le,
      ← dist_eq_norm, inv_mul_le_iff₀ B.radius_pos]
    simpa only [mul_one_div] using h.le
  obtain ⟨z,hz⟩ := rotateDisk_small (k c) θ (page v) hv
  refine ⟨z,?_⟩
  rw [hz, page_involutive _, smul_inv_smul₀ B.radius_pos.ne', add_sub_cancel]

theorem page_mem_twisted (i : ι) (t : Time) (p : Plane)
    (h : dist p (B.strand i t) < B.radius / 2) :
    torus (wrap t) p ∈ Set.range (B.twisted k ((cycleIndex σ).component i)) := by
  obtain ⟨⟨c,j⟩,rfl⟩ := (cycleIndex σ).edge.surjective i
  rw [CycleIndex.component_edge]
  obtain ⟨z,hz⟩ := B.offset_mem k c (wrap (slot j t)) h
  exact ⟨(wrap (slot j t),z), (B.twisted_edge k c j t z).trans (congrArg _ hz)⟩

end Braid

end UMTC.Embedding
