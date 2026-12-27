module

public import UMTC.Filling.Atlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth oriented atlases on the filling

A smooth transition with positive determinant has a smooth local inverse
with positive determinant. Consequently chart compatibility can be tested
in either direction, or after a common oriented parametrization.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling
open scoped Topology Manifold ContDiff

/-- Smoothness and preservation of the standard orientation at a point. -/
def Good (f : Model3 → Model3) (x : Model3) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ 0 < LinearMap.det (fderiv ℝ f x).toLinearMap

namespace Good

variable {f g : Model3 → Model3} {x : Model3}

theorem id (x : Model3) : Good _root_.id x := by
  refine ⟨contDiffAt_id, ?_⟩
  rw [fderiv_id]
  change 0 < LinearMap.det (LinearMap.id : Model3 →ₗ[ℝ] Model3)
  rw [LinearMap.det_id]
  exact zero_lt_one

theorem congr (hf : Good f x) (he : f =ᶠ[𝓝 x] g) : Good g x :=
  ⟨hf.1.congr_of_eventuallyEq he.symm, he.fderiv_eq (𝕜 := ℝ) ▸ hf.2⟩

private theorem det_comp (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    LinearMap.det (fderiv ℝ (g ∘ f) x).toLinearMap =
      LinearMap.det (fderiv ℝ g (f x)).toLinearMap * LinearMap.det (fderiv ℝ f x).toLinearMap := by
  rw [fderiv_comp x (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]

theorem comp (hg : Good g (f x)) (hf : Good f x) : Good (g ∘ f) x :=
  ⟨hg.1.comp x hf.1, by rw [det_comp hg.1 hf.1]; exact mul_pos hg.2 hf.2⟩

/-- It suffices to check a transition after a smooth oriented change of variables. -/
theorem of_comp (hgf : Good (g ∘ f) x) (hf : Good f x) : Good g (f x) := by
  have hu := isUnit_iff_ne_zero.mpr hf.2.ne'
  let d := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have hd : HasFDerivAt f (d : Model3 →L[ℝ] Model3) x := by
    refine (hf.1.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => (LinearMap.equivOfIsUnitDet_apply hu v).symm
  let e := hf.1.toOpenPartialHomeomorph f hd (by simp)
  have he : f x ∈ e.target := hf.1.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hi : e.symm (f x) = x :=
    e.left_inv (hf.1.mem_toOpenPartialHomeomorph_source hd (by simp))
  have hs : ContDiffAt ℝ ∞ e.symm (f x) := by
    apply e.contDiffAt_symm (f₀' := d) he
    · rw [hi]
      exact hd
    · rw [hi]
      exact hf.1
  have hg : ContDiffAt ℝ ∞ g (f x) := by
    have hc : ContDiffAt ℝ ∞ (g ∘ f) (e.symm (f x)) := hi.symm ▸ hgf.1
    apply (hc.comp _ hs).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds he] with y hy
    exact congrArg g (e.right_inv hy).symm
  refine ⟨hg, pos_of_mul_pos_left ?_ hf.2.le⟩
  rw [← det_comp hg hf.1]
  exact hgf.2

/-- Check a transition on two local parametrizations with positive Jacobians. -/
theorem of_lifts {u v g : Model3 → Model3} {z : Model3} (hu : Good u z) (hv : Good v z)
    (he : g ∘ u =ᶠ[𝓝 z] v) : Good g (u z) :=
  (hv.congr he.symm).of_comp hu

end Good

variable {X : Type} [TopologicalSpace X]

/-- Every transition between the charts is smooth and orientation preserving. -/
def Compatible (e f : OpenPartialHomeomorph X Model3) : Prop :=
  ∀ x ∈ e.source ∩ f.source, Good (f ∘ e.symm) (e x)

namespace Compatible

variable {e f g : OpenPartialHomeomorph X Model3} {x : X}

@[refl] theorem refl (e : OpenPartialHomeomorph X Model3) : Compatible e e := by
  intro x hx
  exact (Good.id _).congr (Filter.EventuallyEq.symm (e.eventually_right_inverse' hx.1))

theorem of_disjoint (h : Disjoint e.source f.source) : Compatible e f := by
  intro x hx
  exact (Set.disjoint_left.mp h hx.1 hx.2).elim

theorem of_eqOn (h : Set.EqOn e f (e.source ∩ f.source)) : Compatible e f := by
  intro x hx
  apply (refl e x ⟨hx.1,hx.1⟩).congr
  exact (e.tendsto_symm hx.1).eventually
    (((e.open_source.inter f.open_source).eventually_mem hx).mono fun _ hy => h hy)

/-- A continuous local parametrization of the overlap can test both charts
in the same oriented coordinates. -/
theorem of_param (h : ∀ x ∈ e.source ∩ f.source, ∃ (p : Model3 → X) (v : Model3),
    p v = x ∧ ContinuousAt p v ∧ Good (e ∘ p) v ∧ Good (f ∘ p) v) : Compatible e f := by
  intro x hx
  obtain ⟨p,v,rfl,hp,he,hf⟩ := h x hx
  refine Good.of_lifts (g := f ∘ e.symm) he hf ?_
  filter_upwards [hp.eventually (e.eventually_left_inverse hx.1)] with z hz
  exact congrArg f hz

private theorem transition_eq (g : OpenPartialHomeomorph X Model3)
    (he : x ∈ e.source) (hf : x ∈ f.source) :
    ((g ∘ f.symm) ∘ (f ∘ e.symm)) =ᶠ[𝓝 (e x)] (g ∘ e.symm) := by
  filter_upwards [(e.tendsto_symm he).eventually (f.eventually_left_inverse hf)] with y hy
  exact congrArg g hy

@[symm] theorem symm (h : Compatible e f) : Compatible f e := by
  intro x hx
  have hg := (refl e x ⟨hx.2,hx.2⟩).congr (transition_eq e hx.2 hx.1).symm
  have hi := hg.of_comp (h x ⟨hx.2,hx.1⟩)
  rwa [Function.comp_apply, e.left_inv hx.2] at hi

theorem transAt (h : Compatible e f) (k : Compatible f g)
    (he : x ∈ e.source) (hf : x ∈ f.source) (hg : x ∈ g.source) :
    Good (g ∘ e.symm) (e x) := by
  have hfg : Good (g ∘ f.symm) ((f ∘ e.symm) (e x)) := by
    rw [Function.comp_apply, e.left_inv he]
    exact k x ⟨hf,hg⟩
  exact (hfg.comp (h x ⟨he,hf⟩)).congr (transition_eq g he hf)

end Compatible

/-- Assemble a covering family of compatible charts into an oriented smoothing.
The untouched chart fixes the orientation relative to the original exterior. -/
theorem smooth_of_cover {L : UMTC.Embedding.OrientedLink} (T : L.Tubes)
    (k : L.Component → ℤ) (S : Set (OpenPartialHomeomorph (T.Filled k) Model3))
    (cover : ∀ p, ∃ e ∈ S, p ∈ e.source) (comp : ∀ e ∈ S, ∀ f ∈ S, Compatible e f)
    (fixed : T.fixedChart k ∈ S) : Nonempty (T.Smooth k) := by
  let charts : ChartedSpace Model3 (T.Filled k) :=
    ⟨S,fun x => (cover x).choose,fun x => (cover x).choose_spec.2,
      fun x => (cover x).choose_spec.1⟩
  have sm : IsManifold (𝓡 3) ∞ (T.Filled k) := by
    apply isManifold_of_contDiffOn
    intro e f he hf y hy
    have hyt : y ∈ e.target := hy.1.1
    have hyf : e.symm y ∈ f.source := hy.1.2
    have hs := (comp e he f hf (e.symm y) ⟨e.map_target hyt,hyf⟩).1
    rw [e.right_inv hyt] at hs
    exact hs.contDiffWithinAt
  exact ⟨{
    charts := charts
    smooth := sm
    standard := fixed
    oriented := fun e he f hf x hx => (comp e he f hf x hx).2 }⟩

end UMTC.Smoothing
