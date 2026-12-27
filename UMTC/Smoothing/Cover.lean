module

public import UMTC.Smoothing.Exterior
public import UMTC.Smoothing.Inside

/-!
# The three families of smoothing charts

The corrected exterior and the interiors of the incoming solid tori
are disjoint. Each signed collar agrees with its plug coordinates on
the positive side. On the negative side it suffices to compare with the
corrected Cartesian chart, since the point at infinity misses all collars.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Embedding UMTC.Filling UMTC.Filling.Gluing Set

variable {L : OrientedLink} (T : L.Tubes) (H : Sphere3 ≃ₜ Sphere3)
    (a : L.Component → ℝ) (ha : ∀ c, T.radius c < a c)

/-- The collection of exterior, plug and seam charts. -/
def cover : Set (OpenPartialHomeomorph (T.Filled 0) Model3) :=
  exteriorFamily T H ∪ range (plugChart T) ∪ range (seamChart T a ha)

theorem covers (p : T.Filled 0) : ∃ e ∈ cover T H a ha, p ∈ e.source := by
  have seamAt (c : L.Component) (x : Loop × Loop) :
      ∃ e ∈ cover T H a ha, T.includeExterior 0 (T.attach 0 ⟨c,x⟩) ∈ e.source :=
    ⟨_,Or.inr (mem_range_self c),seamChart_middle T a ha c x⟩
  rcases T.filled_cases 0 p with ⟨x,rfl⟩ | ⟨c,y,rfl⟩
  · by_cases hx : x ∈ range (T.attach 0)
    · obtain ⟨⟨c,x⟩,rfl⟩ := hx
      exact seamAt c x
    · obtain ⟨e,he,hx⟩ := exteriorFamily_cover T H x hx
      exact ⟨e,Or.inl (.inl he),hx⟩
  · have hle : ‖y.2.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using y.2.property
    rcases hle.eq_or_lt with h | h
    · obtain ⟨x,rfl⟩ := (mem_range_rim y).mpr h
      rw [← T.seam]
      exact seamAt c x
    · refine ⟨plugChart T c,Or.inl (.inr (mem_range_self c)),?_⟩
      rw [plugChart_source]
      exact ⟨y,h,rfl⟩

theorem plug_outside (c : L.Component) {e} (he : e ∈ exteriorFamily T H) :
    Compatible (plugChart T c) e := by
  apply Compatible.of_disjoint
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨x,_,rfl⟩ := exteriorFamily_at T H he hq
  exact plug_exterior_disjoint T c x hp

theorem seam_side (c : L.Component) {e} (he : e ∈ exteriorFamily T H)
    {p} (hp : p ∈ (seamChart T a ha c).source ∩ e.source) :
    ∃ q, q ∈ window T a c ∧ q.2.val < 0 ∧ seamMap T c q = p := by
  obtain ⟨y,hy,he⟩ := exteriorFamily_at T H he hp.2
  obtain ⟨q,hq,hx⟩ := (seamChart_source T a ha c ▸ hp.1 : p ∈ seamMap T c '' window T a c)
  exact ⟨q,hq,seam_exterior_depth T c q y hy (hx.trans he.symm),hx⟩

variable (hfix : ∀ x : T.outside, H (OnePoint.some x.val) = OnePoint.some x.val)
    (hinfty : H OnePoint.infty = OnePoint.infty)
    (hcart : ∀ c, Compatible (seamChart T a ha c) (exteriorChart T H finiteChart))

include hfix hinfty hcart in
theorem seam_outside (c : L.Component) {e} (he : e ∈ exteriorFamily T H) :
    Compatible (seamChart T a ha c) e := by
  intro p hp
  refine (hcart c).transAt (exterior_compatible T H hfix (finite_mem_family T H) he)
    hp.1 ?_ hp.2
  obtain ⟨x,hx,hxp⟩ := exteriorFamily_at T H he hp.2
  refine (exteriorChart_mem T H _ _).mpr ⟨x,hx,hxp,?_⟩
  rw [finiteChart_source, ← OnePoint.compl_infty]
  obtain ⟨q,_,hs,hq⟩ := seam_side T H a ha c he hp
  rw [seamMap, collar, ite_eq_left hs.le] at hq
  have heq := (T.filling 0).inl_injective (hq.trans hxp.symm)
  rw [← heq]
  exact (H.injective.ne_iff' hinfty).mpr (OnePoint.coe_ne_infty _)

include hfix hinfty hcart in
theorem cover_compatible : ∀ e ∈ cover T H a ha, ∀ f ∈ cover T H a ha, Compatible e f := by
  have h := seam_outside T H a ha hfix hinfty hcart
  rintro e ((he | ⟨c,rfl⟩) | ⟨c,rfl⟩) f ((hf | ⟨d,rfl⟩) | ⟨d,rfl⟩)
  · exact exterior_compatible T H hfix he hf
  · exact (plug_outside T H d he).symm
  · exact (h d he).symm
  · exact plug_outside T H c hf
  · exact plug_compatible T c d
  · exact (seam_plug_compatible T a ha d c).symm
  · exact h c hf
  · exact seam_plug_compatible T a ha c d
  · exact seam_compatible T a ha c d

include hfix hinfty hcart in
theorem smooth_of_exterior_overlap : Nonempty (T.Smooth 0) :=
  smooth_of_cover T 0 _ (covers T H a ha) (cover_compatible T H a ha hfix hinfty hcart)
    (Or.inl (.inl (.inl rfl)))

end UMTC.Smoothing
