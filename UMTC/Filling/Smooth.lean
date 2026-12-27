module

public import UMTC.Filling.Dehn
public import UMTC.Geometry.Manifold

/-!
# Oriented smooth realizations of the filling quotient

The exterior of all the original solid tori contains a nonempty open
subset of ordinary three-space. Its standard coordinates give a chart
of the quotient. Requiring this chart in the oriented smooth atlas fixes
the orientation independently of any choice of charts at the seams.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.OrientedLink.Tubes

open Geometry Filling
open scoped Manifold ContDiff

variable {L : OrientedLink} (T : L.Tubes)

/-- Points of the original three-space chart away from all the tubes. -/
def outside : Set Point := (⋃ c, Set.range (T.coord c))ᶜ

theorem outside_open : IsOpen T.outside :=
  (isClosed_iUnion_of_finite fun c => (T.embedding c).isClosed_range).isOpen_compl

instance outsideNonempty : Nonempty T.outside :=
  (Set.nonempty_compl.mpr (isCompact_iUnion fun c =>
    isCompact_range (T.embedding c).continuous).ne_univ).to_subtype

theorem outside_mem (x : T.outside) : OnePoint.some x.val ∈ T.exteriorSet := by
  intro h
  obtain ⟨c,y,hy,he⟩ := Set.mem_iUnion.mp h
  exact x.property (Set.mem_iUnion.mpr ⟨c,OnePoint.coe_injective he ▸ T.inside_subset c hy⟩)

def outsidePoint (x : T.outside) : T.Exterior := ⟨OnePoint.some x.val, T.outside_mem x⟩

theorem outsidePoint_open : IsOpenMap T.outsidePoint :=
  (OnePoint.isOpenMap_coe.comp T.outside_open.isOpenEmbedding_subtypeVal.isOpenMap).codRestrict
    T.outside_mem

variable (k : L.Component → ℤ)

/-- The original Cartesian chart survives unchanged outside surgery. -/
def untouched (x : T.outside) : T.Filled k := T.includeExterior k (T.outsidePoint x)

theorem untouched_embedding : Topology.IsOpenEmbedding (T.untouched k) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (T.includeExterior_embedding k).continuous.comp
      ((OnePoint.continuous_coe.comp continuous_subtypeVal).subtype_mk T.outside_mem)
  · intro x y h
    exact Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val
      ((T.includeExterior_embedding k).injective h)))
  · intro s hs
    change IsOpen (((T.filling k).inl ∘ T.outsidePoint) '' s)
    rw [Set.image_comp]
    apply (T.filling k).isOpenMap_inl _ (T.outsidePoint_open _ hs)
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨⟨c,u⟩,he⟩
    have hp : T.boundary c (slope (k c) u) = x.val :=
      OnePoint.coe_injective (congrArg Subtype.val he)
    exact x.property (Set.mem_iUnion.mpr ⟨c,T.boundary_subset c ⟨_,hp⟩⟩)

local notation "E" => EuclideanSpace ℝ (Fin 3)

def cartesian : Point ≃ₜ E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph

def fixedChart : OpenPartialHomeomorph (T.Filled k) E :=
  (((T.untouched_embedding k).toOpenPartialHomeomorph _).symm.trans
    (T.outside_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).transHomeomorph
      cartesian

theorem fixedChart_source : (T.fixedChart k).source = Set.range (T.untouched k) := by
  simp only [fixedChart, OpenPartialHomeomorph.transHomeomorph_source,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    Set.preimage_univ, Set.inter_univ]

theorem fixedChart_apply (x : T.outside) : T.fixedChart k (T.untouched k x) = cartesian x.val := by
  rw [fixedChart, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
    OpenPartialHomeomorph.trans_apply, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- A smooth atlas on the quotient, oriented by the original Cartesian chart. -/
structure Smooth where
  [charts : ChartedSpace E (T.Filled k)]
  [smooth : IsManifold (𝓡 3) ∞ (T.Filled k)]
  oriented : ∀ e ∈ atlas E (T.Filled k), ∀ f ∈ atlas E (T.Filled k),
    ∀ x ∈ e.source ∩ f.source,
      0 < LinearMap.det (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap
  standard : T.fixedChart k ∈ atlas E (T.Filled k)

namespace Smooth

variable {T k} (s : T.Smooth k)

/-- The topology, compactness and connectedness come from the filling itself. -/
def manifold : ClosedThreeManifold where
  Carrier := T.Filled k
  charts := s.charts
  smooth := s.smooth
  oriented := s.oriented

def toClass : OrientedThreeManifold := s.manifold.toClass

theorem toClass_eq_iff (M : ClosedThreeManifold) :
    s.toClass = M.toClass ↔ s.manifold.OrientedDiffeomorphic M :=
  ClosedThreeManifold.toClass_eq_iff _ _

end Smooth

end UMTC.Embedding.OrientedLink.Tubes
