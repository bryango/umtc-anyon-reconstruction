module

public import UMTC.Filling.Collar
public import UMTC.Filling.OuterCollar
public import UMTC.Filling.InnerCollar
public import UMTC.Filling.Smooth

/-!
# The topological manifold obtained by Dehn filling

Off the attaching tori the pieces retain their original local coordinates.
Across each gluing torus the two collar depths give one signed coordinate,
so every point has a chart in three-space, including points on the seam.
-/

@[expose] public section

noncomputable section

namespace UMTC.Filling.Gluing

open Set

variable {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (G : Gluing A X Y)

theorem local_inl {x : X} (hx : x ∉ range G.left) (h : Local3 x) : Local3 (G.inl x) := by
  refine (Local3.iff_of_embedding G.inl_embedding.toIsEmbedding ?_).mp h
  exact mem_interior.mpr ⟨_,image_subset_range _ _,
    G.isOpenMap_inl _ G.left_embedding.isClosed_range.isOpen_compl disjoint_compl_left,
    mem_image_of_mem _ hx⟩

theorem local_inr {y : Y} (hy : y ∉ range G.right) (h : Local3 y) : Local3 (G.inr y) := by
  refine (Local3.iff_of_embedding G.inr_embedding.toIsEmbedding ?_).mp h
  exact mem_interior.mpr ⟨_,image_subset_range _ _,
    G.isOpenMap_inr _ G.right_embedding.isClosed_range.isOpen_compl disjoint_compl_left,
    mem_image_of_mem _ hy⟩

end UMTC.Filling.Gluing

namespace UMTC.Embedding.OrientedLink

open Filling Set Topology

variable {L : OrientedLink}

theorem tori_local (x : L.Tori × ℝ) : Local3 x := by
  obtain ⟨⟨c,a⟩,t⟩ := x
  have e : IsOpenEmbedding (fun y : Loop × Loop => (⟨c,y⟩ : L.Tori)) :=
    IsOpenEmbedding.sigmaMk (σ := fun _ : L.Component => Loop × Loop)
  exact (collar_local (a,t)).map (e.prodMap IsOpenEmbedding.id)

theorem plugs_local (x : L.Plugs) (hx : x ∉ range L.rimMap) : Local3 x := by
  obtain ⟨c,p⟩ := x
  have hlt : ‖p.2.val‖ < 1 := by
    have hle : ‖p.2.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
    exact lt_of_le_of_ne hle fun he => by
      obtain ⟨a,rfl⟩ := (mem_range_rim p).mpr he
      exact hx ⟨⟨c,a⟩,rfl⟩
  have e : IsOpenEmbedding (fun y : Loop × RoundDisk => (⟨c,y⟩ : L.Plugs)) :=
    IsOpenEmbedding.sigmaMk (σ := fun _ : L.Component => Loop × RoundDisk)
  apply Local3.map (x := p) (hf := e)
  let f : Loop × RoundDisk → Loop × ℂ := fun y => (y.1,y.2.val)
  have hf : IsEmbedding f := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  refine (Local3.iff_of_embedding hf ?_).mpr (solid_local _)
  refine mem_interior.mpr ⟨univ ×ˢ Metric.ball (0 : ℂ) 1, ?_,
    isOpen_univ.prod Metric.isOpen_ball, mem_univ _, ?_⟩
  · rintro ⟨θ,z⟩ ⟨_,hz⟩
    exact ⟨(θ,⟨z,Metric.ball_subset_closedBall hz⟩),rfl⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using hlt

namespace Tubes

variable (T : L.Tubes) (k : L.Component → ℤ)

theorem exterior_local (x : T.Exterior) (hx : x ∉ range (T.attach k)) : Local3 x := by
  have hm : x.val ∉ frontier T.exteriorSet := by
    rw [← T.attach_range k]
    rintro ⟨a,h⟩
    exact hx ⟨a,Subtype.ext h⟩
  have hi : x.val ∈ interior T.exteriorSet :=
    by_contra fun h => hm ⟨subset_closure x.property,h⟩
  refine (Local3.iff_of_embedding IsEmbedding.subtypeVal ?_).mpr (sphere_local _)
  rwa [Subtype.range_coe]

theorem local_seam (a : L.Tori) : Local3 (T.includeExterior k (T.attach k a)) :=
  (T.filling k).seam_local (T.outerCollar k) L.innerCollar
    (T.outerCollar_embedding k) L.innerCollar_embedding (T.outerCollar_zero k)
    L.innerCollar_zero (T.outerCollar_thick k) L.innerCollar_thick tori_local a

theorem filled_local (p : T.Filled k) : Local3 p := by
  rcases (T.filling k).cases p with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · by_cases hx : x ∈ range (T.attach k)
    · obtain ⟨a,rfl⟩ := hx
      exact T.local_seam k a
    · exact (T.filling k).local_inl hx (T.exterior_local k x hx)
  · by_cases hy : y ∈ range L.rimMap
    · obtain ⟨a,rfl⟩ := hy
      exact (T.filling k).seam a ▸ T.local_seam k a
    · exact (T.filling k).local_inr hy (plugs_local y hy)

/-- The quotient is a closed connected topological three-manifold. -/
@[instance_reducible] def topologicalCharts : ChartedSpace Model3 (T.Filled k) :=
  atlasOfLocal (T.filled_local k)

end Tubes

end UMTC.Embedding.OrientedLink
