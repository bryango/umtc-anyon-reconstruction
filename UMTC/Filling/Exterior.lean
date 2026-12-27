module

public import UMTC.Filling.Boundary
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The link exterior in the three-sphere

Use the oriented three-space chart and the point at infinity. Every removed
open solid torus has compact closure in this chart. Its frontier is exactly
the image of the corresponding parametrized boundary torus.
-/

@[expose] public section

noncomputable section

namespace UMTC.Filling

open Geometry

abbrev Sphere3 := OnePoint Point

/-- The compactified chart is homeomorphic to the unit three-sphere in four-space. -/
def sphereHomeomorph :
    Sphere3 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

instance sphereSecondCountable : SecondCountableTopology Sphere3 :=
  sphereHomeomorph.secondCountableTopology

end UMTC.Filling

namespace UMTC.Embedding.OrientedLink.Tubes

open Geometry Filling

variable {L : OrientedLink} (T : L.Tubes)

/-- The open subset of the sphere removed at one component. -/
def removed (c : L.Component) : Set Sphere3 := OnePoint.some '' T.inside c

theorem removed_open (c : L.Component) : IsOpen (T.removed c) :=
  OnePoint.isOpenMap_coe _ (T.inside_open c)

theorem removed_disjoint : Pairwise fun c d => Disjoint (T.removed c) (T.removed d) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  obtain rfl := OnePoint.coe_injective h
  exact Set.disjoint_left.mp (T.disjoint hcd) (T.inside_subset c hx) (T.inside_subset d hy)

theorem closure_removed (c : L.Component) :
    closure (T.removed c) = OnePoint.some '' closure (T.inside c) := by
  have hcompact := (isCompact_range (T.embedding c).continuous).closure_of_subset
    (T.inside_subset c)
  exact Set.Subset.antisymm (closure_minimal (Set.image_mono subset_closure)
    (hcompact.image OnePoint.continuous_coe).isClosed)
    (image_closure_subset_closure_image OnePoint.continuous_coe)

theorem frontier_removed (c : L.Component) :
    frontier (T.removed c) = Set.range (OnePoint.some ∘ T.boundary c) := by
  rw [frontier, (T.removed_open c).interior_eq, T.closure_removed, removed,
    ← Set.image_sdiff OnePoint.coe_injective, Set.range_comp, T.boundary_range,
    frontier, (T.inside_open c).interior_eq]

theorem frontier_preconnected (c : L.Component) : IsPreconnected (frontier (T.removed c)) := by
  rw [T.frontier_removed]
  exact isPreconnected_range (OnePoint.continuous_coe.comp (T.boundary_embedding c).continuous)

/-- The exterior retains the point at infinity and all the boundary tori. -/
def exteriorSet : Set Sphere3 := (⋃ c, T.removed c)ᶜ

abbrev Exterior := ↥T.exteriorSet

theorem exterior_closed : IsClosed T.exteriorSet :=
  (isOpen_iUnion T.removed_open).isClosed_compl

instance exteriorCompact : CompactSpace T.Exterior :=
  isCompact_iff_compactSpace.mp T.exterior_closed.isCompact

theorem infinity_mem : OnePoint.infty ∈ T.exteriorSet := by
  intro h
  obtain ⟨_,hx⟩ := Set.mem_iUnion.mp h
  exact OnePoint.infty_notMem_image_coe hx

def infinity : T.Exterior := ⟨OnePoint.infty,T.infinity_mem⟩

theorem boundary_mem (c : L.Component) (x : Loop × Loop) :
    OnePoint.some (T.boundary c x) ∈ T.exteriorSet := by
  intro h
  obtain ⟨d,y,hy,he⟩ := Set.mem_iUnion.mp h
  obtain rfl := OnePoint.coe_injective he
  by_cases hdc : d = c
  · subst d
    have hp : T.boundary c x ∈ frontier (T.inside c) :=
      T.boundary_range c ▸ Set.mem_range_self x
    exact hp.2 ((T.inside_open c).interior_eq.symm ▸ hy)
  · exact Set.disjoint_left.mp (T.disjoint hdc) (T.inside_subset d hy)
      (T.boundary_subset c (Set.mem_range_self x))

def site (c : L.Component) (x : Loop × Loop) : T.Exterior :=
  ⟨OnePoint.some (T.boundary c x), T.boundary_mem c x⟩

theorem site_embedding (c : L.Component) : Topology.IsClosedEmbedding (T.site c) := by
  have hc : Continuous (T.site c) :=
    (OnePoint.continuous_coe.comp (T.boundary_embedding c).continuous).subtype_mk _
  exact hc.isClosedEmbedding fun _ _ h =>
    (T.boundary_embedding c).injective (OnePoint.coe_injective (congrArg Subtype.val h))

theorem site_disjoint : Pairwise fun c d => Disjoint (Set.range (T.site c))
    (Set.range (T.site d)) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  have he : T.boundary d y = T.boundary c x :=
    OnePoint.coe_injective (congrArg Subtype.val h)
  exact Set.disjoint_left.mp (T.disjoint hcd)
    (T.boundary_subset c (Set.mem_range_self x)) (T.boundary_subset d ⟨y,he⟩)

end UMTC.Embedding.OrientedLink.Tubes
