module

public import UMTC.Filling.Exterior
public import UMTC.Filling.Connected
public import UMTC.Filling.Slope
public import UMTC.Filling.Pushout

/-!
# Dehn surgery as a topological quotient

Take the link exterior in the three-sphere and one incoming solid torus
for each component. Identify the two copies of every boundary torus by
an integral slope, measured from the longitude supplied by the framing.
With coefficient zero the incoming meridian follows that longitude.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.OrientedLink

open Filling Geometry

abbrev Tori (L : OrientedLink) := Σ _ : L.Component, Loop × Loop
abbrev Plugs (L : OrientedLink) := Σ _ : L.Component, Loop × RoundDisk

def rimMap (L : OrientedLink) (p : L.Tori) : L.Plugs := ⟨p.1, rim p.2⟩

theorem rimMap_embedding (L : OrientedLink) : Topology.IsClosedEmbedding L.rimMap := by
  have hc : Continuous L.rimMap :=
    continuous_sigma_iff.mpr fun c => continuous_sigmaMk.comp rim_embedding.continuous
  apply hc.isClosedEmbedding
  rintro ⟨c,x⟩ ⟨d,y⟩ h
  obtain ⟨rfl,hxy⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk c) (rim_embedding.injective (eq_of_heq hxy))

namespace Tubes

variable {L : OrientedLink} (T : L.Tubes)

instance exteriorConnected : ConnectedSpace T.Exterior :=
  isConnected_iff_connectedSpace.mp ⟨⟨_,T.infinity_mem⟩,exterior_preconnected T.removed
    T.removed_open T.frontier_preconnected T.removed_disjoint⟩

theorem frontier_exterior :
    frontier T.exteriorSet = ⋃ c, Set.range (OnePoint.some ∘ T.boundary c) := by
  rw [exteriorSet, frontier_compl, frontier, (isOpen_iUnion T.removed_open).interior_eq,
    closure_iUnion_of_finite]
  ext p
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨c,?_⟩
    rw [← T.frontier_removed, frontier, (T.removed_open c).interior_eq]
    exact ⟨hc, fun h => hm (Set.mem_iUnion.mpr ⟨c,h⟩)⟩
  · intro hp
    obtain ⟨c,x,rfl⟩ := Set.mem_iUnion.mp hp
    refine ⟨Set.mem_iUnion.mpr ⟨c,?_⟩, T.boundary_mem c x⟩
    exact frontier_subset_closure (by rw [T.frontier_removed]; exact Set.mem_range_self x)

variable (k : L.Component → ℤ)

/-- Attach each incoming boundary along its own component. -/
def attach (p : L.Tori) : T.Exterior := T.site p.1 (slope (k p.1) p.2)

theorem attach_embedding : Topology.IsClosedEmbedding (T.attach k) := by
  have hc : Continuous (T.attach k) := continuous_sigma_iff.mpr fun c =>
    (T.site_embedding c).continuous.comp (slope (k c)).continuous
  apply hc.isClosedEmbedding
  rintro ⟨c,x⟩ ⟨d,y⟩ h
  have he : c = d := by
    by_contra hcd
    exact Set.disjoint_left.mp (T.site_disjoint hcd)
      ⟨slope (k c) x,h⟩ ⟨slope (k d) y,rfl⟩
  subst d
  exact congrArg (Sigma.mk c) ((slope (k c)).injective ((T.site_embedding c).injective h))

theorem attach_range :
    Set.range (Subtype.val ∘ T.attach k) = frontier T.exteriorSet := by
  rw [T.frontier_exterior]
  ext p
  constructor
  · rintro ⟨⟨c,x⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨c,slope (k c) x,rfl⟩
  · intro h
    obtain ⟨c,x,rfl⟩ := Set.mem_iUnion.mp h
    obtain ⟨y,rfl⟩ := (slope (k c)).surjective x
    exact ⟨⟨c,y⟩,rfl⟩

def filling : Gluing L.Tori T.Exterior L.Plugs where
  left := T.attach k
  right := L.rimMap
  left_embedding := T.attach_embedding k
  right_embedding := L.rimMap_embedding

/-- The quotient of the exterior and the incoming solid tori. -/
abbrev Filled := (T.filling k).Space

instance filledConnected : ConnectedSpace (T.Filled k) := by
  have : ConnectedSpace RoundDisk := isConnected_iff_connectedSpace.mp
    ((convex_closedBall (0 : ℂ) 1).isConnected ⟨_,roundOrigin.property⟩)
  apply (T.filling k).connectedSpace
  rintro ⟨c,y⟩
  let atComponent : Loop × RoundDisk → L.Plugs := fun z => ⟨c,z⟩
  have hc : Continuous atComponent :=
    continuous_sigmaMk (σ := fun _ : L.Component => Loop × RoundDisk) (i := c)
  exact ⟨⟨c,0⟩, Set.range atComponent, isPreconnected_range hc,
    ⟨y,rfl⟩, ⟨rim 0,rfl⟩⟩

def includeExterior : T.Exterior → T.Filled k := (T.filling k).inl

def plug (c : L.Component) (x : Loop × RoundDisk) : T.Filled k :=
  (T.filling k).inr ⟨c,x⟩

theorem includeExterior_embedding : Topology.IsClosedEmbedding (T.includeExterior k) :=
  (T.filling k).inl_embedding

theorem plug_embedding (c : L.Component) : Topology.IsClosedEmbedding (T.plug k c) := by
  have hc : Continuous (T.plug k c) :=
    (T.filling k).inr_embedding.continuous.comp continuous_sigmaMk
  exact hc.isClosedEmbedding fun _ _ h =>
    eq_of_heq (Sigma.mk.inj ((T.filling k).inr_injective h)).2

theorem filled_cases (p : T.Filled k) :
    (∃ x, T.includeExterior k x = p) ∨ (∃ c y, T.plug k c y = p) := by
  rcases (T.filling k).cases p with h | ⟨⟨c,y⟩,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨c,y,h⟩

/-- No interior point is identified with a point on the opposite side. -/
theorem include_eq_plug_iff (x : T.Exterior) (c : L.Component) (y : Loop × RoundDisk) :
    T.includeExterior k x = T.plug k c y ↔
      ∃ a, T.site c (slope (k c) a) = x ∧ rim a = y := by
  rw [includeExterior, plug, Gluing.eq_iff]
  constructor
  · rintro ⟨⟨d,a⟩,hx,hy⟩
    obtain ⟨rfl,ha⟩ := Sigma.mk.inj hy
    exact ⟨a,hx,eq_of_heq ha⟩
  · rintro ⟨a,hx,rfl⟩
    exact ⟨⟨c,a⟩,hx,rfl⟩

theorem seam (c : L.Component) (x : Loop × Loop) :
    T.includeExterior k (T.site c (slope (k c) x)) = T.plug k c (rim x) :=
  (T.filling k).seam ⟨c,x⟩

theorem incoming_meridian (c : L.Component) (t : Loop) :
    T.plug k c (rim (0,t)) = T.includeExterior k (T.site c (t,k c • t)) := by
  rw [← T.seam, slope_meridian]

theorem incoming_longitude (c : L.Component) (t : Loop) :
    T.plug k c (rim (t,0)) = T.includeExterior k (T.site c (0,-t)) := by
  rw [← T.seam, slope_longitude]

/-- The map used by the quotient has determinant minus one on the oriented
boundary lattices. The formula describes the image of every winding curve. -/
theorem boundary_orientation (c : L.Component) :
    (boundaryMatrix (k c)).det = -1 ∧ ∀ (v : Fin 2 → ℤ) (t : Loop),
      T.plug k c (rim (winding v t).swap) =
        T.includeExterior k (T.site c (winding ((boundaryMatrix (k c)).mulVec v) t)) := by
  refine ⟨boundaryMatrix_det _,fun v t => ?_⟩
  rw [← T.seam, slope_boundary_winding]

end Tubes

end UMTC.Embedding.OrientedLink
