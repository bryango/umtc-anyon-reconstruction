module

public import UMTC.Smoothing.Sphere
public import UMTC.Smoothing.Pullback

/-!
# Exterior charts of a smoothed filling

Away from the attaching tori, the exterior embeds openly both into the
sphere and into the filling quotient. We transport the two sphere charts
along these embeddings, after applying the homeomorphism that straightens
the braid. On the untouched part the original Cartesian chart agrees
with the transported finite chart.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Embedding UMTC.Filling Set Topology

variable {L : OrientedLink} (T : L.Tubes)

abbrev OpenExterior := ↥((range (T.attach 0))ᶜ : Set T.Exterior)

theorem outside_not_attached (x : T.outside) : T.outsidePoint x ∉ range (T.attach 0) := by
  rintro ⟨⟨c,u⟩,he⟩
  have hp : T.boundary c (slope 0 u) = x.val :=
    OnePoint.coe_injective (congrArg Subtype.val he)
  exact x.property (mem_iUnion.mpr ⟨c,T.boundary_subset c ⟨_,hp⟩⟩)

instance openExteriorNonempty : Nonempty (OpenExterior T) := by
  obtain ⟨x⟩ := T.outsideNonempty
  exact ⟨⟨T.outsidePoint x, outside_not_attached T x⟩⟩

def inFilling (x : OpenExterior T) : T.Filled 0 := T.includeExterior 0 x.val

def inSphere (x : OpenExterior T) : Sphere3 := x.val.val

theorem inFilling_open : IsOpenEmbedding (inFilling T) := by
  refine ⟨(T.includeExterior_embedding 0).toIsEmbedding.comp IsEmbedding.subtypeVal,?_⟩
  change IsOpen (range ((T.filling 0).inl ∘ (Subtype.val : OpenExterior T → T.Exterior)))
  rw [range_comp, Subtype.range_coe]
  exact (T.filling 0).isOpenMap_inl _ (T.attach_embedding 0).isClosed_range.isOpen_compl
    disjoint_compl_left

theorem inSphere_range : range (inSphere T) = interior T.exteriorSet := by
  ext x
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    change p.val ∈ interior T.exteriorSet
    by_contra he
    have hf : p.val ∈ frontier T.exteriorSet := ⟨subset_closure p.property,he⟩
    rw [← T.attach_range 0] at hf
    obtain ⟨a,ha⟩ := hf
    exact hp ⟨a,Subtype.ext ha⟩
  · intro h
    refine ⟨⟨⟨x,interior_subset h⟩,?_⟩,rfl⟩
    rintro ⟨a,ha⟩
    have hf : x ∈ frontier T.exteriorSet := by
      rw [← T.attach_range 0]
      exact ⟨a,congrArg Subtype.val ha⟩
    exact hf.2 h

theorem inSphere_open : IsOpenEmbedding (inSphere T) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  rw [inSphere_range]
  exact isOpen_interior

variable (H : Sphere3 ≃ₜ Sphere3)

/-- The open embedding of the corrected exterior, viewed in both spaces. -/
def bridge : OpenPartialHomeomorph (T.Filled 0) Sphere3 :=
  (((inFilling_open T).toOpenPartialHomeomorph _).symm.trans
    ((inSphere_open T).toOpenPartialHomeomorph _)).transHomeomorph H

theorem bridge_source : (bridge T H).source = range (inFilling T) := by
  simp only [bridge, OpenPartialHomeomorph.transHomeomorph_source,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]

theorem bridge_apply (x : T.Exterior) (hx : x ∉ range (T.attach 0)) :
    bridge T H (T.includeExterior 0 x) = H x.val := by
  change bridge T H (inFilling T ⟨x,hx⟩) = _
  rw [bridge, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
    OpenPartialHomeomorph.trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

def exteriorChart (e : OpenPartialHomeomorph Sphere3 Model3) :=
  (bridge T H).trans e

theorem exteriorChart_mem (e : OpenPartialHomeomorph Sphere3 Model3) (p : T.Filled 0) :
    p ∈ (exteriorChart T H e).source ↔
      ∃ x : T.Exterior, x ∉ range (T.attach 0) ∧ T.includeExterior 0 x = p ∧ H x.val ∈ e.source := by
  rw [exteriorChart, OpenPartialHomeomorph.trans_source, bridge_source]
  constructor
  · rintro ⟨⟨⟨x,hx⟩,rfl⟩,h⟩
    refine ⟨x,hx,rfl,?_⟩
    rwa [← bridge_apply T H x hx]
  · rintro ⟨x,hx,rfl,h⟩
    exact ⟨⟨⟨x,hx⟩,rfl⟩, show bridge T H (T.includeExterior 0 x) ∈ e.source by
      rwa [bridge_apply T H x hx]⟩

theorem exteriorChart_apply (e : OpenPartialHomeomorph Sphere3 Model3) (x : T.Exterior)
    (hx : x ∉ range (T.attach 0)) :
    exteriorChart T H e (T.includeExterior 0 x) = e (H x.val) := by
  rw [exteriorChart, OpenPartialHomeomorph.trans_apply, bridge_apply T H x hx]

/-- Both transported charts, together with the prescribed chart at infinity's complement. -/
def exteriorFamily : Set (OpenPartialHomeomorph (T.Filled 0) Model3) :=
  insert (T.fixedChart 0) (exteriorChart T H '' {finiteChart,infinityChart})

theorem finite_mem_family : exteriorChart T H finiteChart ∈ exteriorFamily T H :=
  Or.inr ⟨finiteChart,Or.inl rfl,rfl⟩

theorem exteriorFamily_at {e} (he : e ∈ exteriorFamily T H) {p} (hp : p ∈ e.source) :
    ∃ x : T.Exterior, x ∉ range (T.attach 0) ∧ T.includeExterior 0 x = p := by
  rcases he with rfl | ⟨f,_,rfl⟩
  · rw [T.fixedChart_source] at hp
    obtain ⟨x,rfl⟩ := hp
    exact ⟨_,outside_not_attached T x,rfl⟩
  · obtain ⟨x,hx,h,_⟩ := (exteriorChart_mem T H f p).mp hp
    exact ⟨x,hx,h⟩

theorem exteriorFamily_cover (x : T.Exterior) (hx : x ∉ range (T.attach 0)) :
    ∃ e ∈ exteriorFamily T H, T.includeExterior 0 x ∈ e.source := by
  rcases charts_cover (H x.val) with h | h
  · exact ⟨_,finite_mem_family T H,(exteriorChart_mem T H _ _).mpr ⟨x,hx,rfl,h⟩⟩
  · exact ⟨exteriorChart T H infinityChart,Or.inr ⟨_,Or.inr rfl,rfl⟩,
      (exteriorChart_mem T H _ _).mpr ⟨x,hx,rfl,h⟩⟩

variable (hfix : ∀ x : T.outside, H (OnePoint.some x.val) = OnePoint.some x.val)

include hfix in
private theorem exterior_descends {e} (he : e ∈ exteriorFamily T H) :
    ∃ f ∈ ({finiteChart,infinityChart} : Set _), MapsTo (bridge T H) e.source f.source ∧
      EqOn e (f ∘ bridge T H) e.source := by
  rcases he with rfl | ⟨f,hf,rfl⟩
  · refine ⟨finiteChart,Or.inl rfl,?_,?_⟩
    · intro p hp
      rw [T.fixedChart_source] at hp
      obtain ⟨x,rfl⟩ := hp
      change bridge T H (T.includeExterior 0 (T.outsidePoint x)) ∈ finiteChart.source
      rw [bridge_apply T H _ (outside_not_attached T x), finiteChart_source]
      exact ⟨x.val,(hfix x).symm⟩
    · intro p hp
      rw [T.fixedChart_source] at hp
      obtain ⟨x,rfl⟩ := hp
      rw [T.fixedChart_apply, Function.comp_apply]
      change OrientedLink.Tubes.cartesian x.val =
        finiteChart (bridge T H (T.includeExterior 0 (T.outsidePoint x)))
      rw [bridge_apply T H _ (outside_not_attached T x)]
      exact ((congrArg finiteChart (hfix x)).trans (finiteChart_apply x.val)).symm
  · exact ⟨f,hf,fun _ h => h.2,fun _ _ => rfl⟩

include hfix in
theorem exterior_compatible {e f} (he : e ∈ exteriorFamily T H) (hf : f ∈ exteriorFamily T H) :
    Compatible e f := by
  obtain ⟨u,hu,he',heq⟩ := exterior_descends T H hfix he
  obtain ⟨v,hv,hf',hfq⟩ := exterior_descends T H hfix hf
  have h : Compatible u v := charts_compatible u hu v hv
  exact h.pullback (bridge T H) he' heq hf' hfq

end UMTC.Smoothing
