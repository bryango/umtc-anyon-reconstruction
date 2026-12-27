module

public import UMTC.Smoothing.Inversion

/-!
# An oriented pair of charts on the three-sphere

The finite chart agrees with the fixed Cartesian chart of the link exterior.
The second chart sends infinity to zero. On the overlap both coordinate
changes are inversion followed by central reflection.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding UMTC.Geometry Filter Topology Set
open OrientedLink.Tubes (cartesian)
open scoped ContDiff

def modelChart : OpenPartialHomeomorph (OnePoint Model3) Model3 :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _).symm

theorem modelChart_source :
    modelChart.source = ({OnePoint.infty} : Set (OnePoint Model3))ᶜ := by
  rw [modelChart, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, OnePoint.compl_infty]

theorem modelChart_apply (x : Model3) : modelChart (OnePoint.some x) = x :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _

/-- Standard Cartesian coordinates away from infinity. -/
def finiteChart : OpenPartialHomeomorph Sphere3 Model3 :=
  cartesian.onePointCongr.transOpenPartialHomeomorph modelChart

/-- Cartesian coordinates after exchanging the origin and infinity. -/
def infinityChart : OpenPartialHomeomorph Sphere3 Model3 :=
  (cartesian.onePointCongr.trans exchangeHomeomorph).transOpenPartialHomeomorph modelChart

theorem finiteChart_source : finiteChart.source = range (OnePoint.some : Point → Sphere3) := by
  rw [finiteChart, Homeomorph.transOpenPartialHomeomorph_source, modelChart_source,
    ← OnePoint.compl_infty]
  ext x
  change cartesian.onePointCongr x ≠ OnePoint.infty ↔ x ≠ OnePoint.infty
  exact cartesian.onePointCongr.injective.ne_iff' rfl

theorem infinityChart_source :
    infinityChart.source = ({OnePoint.some (0 : Point)} : Set Sphere3)ᶜ := by
  let e := cartesian.onePointCongr.trans exchangeHomeomorph
  have h0 : e (OnePoint.some 0) = OnePoint.infty := exchange_zero
  rw [infinityChart, Homeomorph.transOpenPartialHomeomorph_source, modelChart_source]
  ext x
  change e x ≠ OnePoint.infty ↔ x ≠ OnePoint.some 0
  exact e.injective.ne_iff' h0

theorem finiteChart_target : finiteChart.target = univ := rfl

theorem infinityChart_target : infinityChart.target = univ := rfl

theorem charts_cover (x : Sphere3) : x ∈ finiteChart.source ∨ x ∈ infinityChart.source := by
  rw [finiteChart_source, infinityChart_source]
  cases x using OnePoint.rec with
  | infty => exact Or.inr (OnePoint.infty_ne_coe _)
  | coe y => exact Or.inl (mem_range_self y)

theorem finiteChart_apply (x : Point) : finiteChart (OnePoint.some x) = cartesian x :=
  modelChart_apply _

theorem finiteChart_symm_apply (x : Model3) :
    finiteChart.symm x = OnePoint.some (cartesian.symm x) := rfl

theorem infinityChart_infty : infinityChart OnePoint.infty = 0 :=
  modelChart_apply 0

theorem infinityChart_apply {x : Point} (hx : x ≠ 0) :
    infinityChart (OnePoint.some x) = negInv (cartesian x) := by
  have hn : cartesian x ≠ 0 := cartesian.injective.ne hx
  change modelChart (exchange (OnePoint.some (cartesian x))) = _
  rw [exchange_some hn, modelChart_apply]

theorem finite_to_infinity {x : Model3} (hx : x ≠ 0) :
    infinityChart (finiteChart.symm x) = negInv x := by
  change modelChart (exchange (OnePoint.some (cartesian (cartesian.symm x)))) = _
  rw [Homeomorph.apply_symm_apply, exchange_some hx, modelChart_apply]

theorem infinity_to_finite {x : Model3} (hx : x ≠ 0) :
    finiteChart (infinityChart.symm x) = negInv x := by
  change modelChart (cartesian.onePointCongr
    (cartesian.onePointCongr.symm (exchange (OnePoint.some x)))) = _
  rw [Homeomorph.apply_symm_apply, exchange_some hx, modelChart_apply]

private theorem same_chart (e : OpenPartialHomeomorph Sphere3 Model3)
    (he : e.target = univ) (x : Sphere3) :
    ContDiffAt ℝ ∞ (e ∘ e.symm) (e x) ∧
      0 < LinearMap.det (fderiv ℝ (e ∘ e.symm) (e x)).toLinearMap := by
  have h : e ∘ e.symm = id := funext fun t => e.right_inv (by rw [he]; exact mem_univ t)
  rw [h]
  exact ⟨contDiffAt_id, by simp [fderiv_id]⟩

private theorem opposite_chart (e f : OpenPartialHomeomorph Sphere3 Model3)
    (ho : e.symm 0 ∉ f.source) (he : ∀ {t}, t ≠ 0 → f (e.symm t) = negInv t)
    (x : Sphere3) (hx : x ∈ e.source ∩ f.source) :
    ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) ∧
      0 < LinearMap.det (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap := by
  have hn : e x ≠ 0 := by
    intro h0
    apply ho
    rw [← h0, e.left_inv hx.1]
    exact hx.2
  have h : f ∘ e.symm =ᶠ[𝓝 (e x)] negInv := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hn] with t ht using he ht
  rw [h.fderiv_eq]
  exact ⟨(negInv_smooth hn).congr_of_eventuallyEq h, negInv_det_pos hn⟩

/-- Both overlap maps are smooth and preserve the Cartesian orientation. -/
theorem charts_compatible (e : OpenPartialHomeomorph Sphere3 Model3)
    (he : e ∈ ({finiteChart, infinityChart} : Set _))
    (f : OpenPartialHomeomorph Sphere3 Model3)
    (hf : f ∈ ({finiteChart, infinityChart} : Set _))
    (x : Sphere3) (hx : x ∈ e.source ∩ f.source) :
    ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) ∧
      0 < LinearMap.det (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap := by
  simp only [mem_insert_iff, mem_singleton_iff] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · exact same_chart _ finiteChart_target x
  · refine opposite_chart _ _ ?_ finite_to_infinity x hx
    rw [infinityChart_source]
    exact fun h => h rfl
  · refine opposite_chart _ _ ?_ infinity_to_finite x hx
    have h0 : infinityChart.symm 0 = OnePoint.infty := by
      rw [← infinityChart_infty]
      exact infinityChart.left_inv (by rw [infinityChart_source]; exact OnePoint.infty_ne_coe _)
    rw [finiteChart_source, h0, ← OnePoint.compl_infty]
    exact fun h => h rfl
  · exact same_chart _ infinityChart_target x

end UMTC.Smoothing
