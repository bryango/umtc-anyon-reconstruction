module

public import UMTC.Smoothing.Cover
public import UMTC.Smoothing.CorrectedProbe
public import UMTC.Smoothing.Empty

/-!
# Relative smoothings of all framed braid surgeries

Inside each tube a small homeomorphism replaces the continuous transverse
center by a smooth periodic approximation near the attaching torus.
It tapers to the identity before leaving the original tube.

A common parametrization of the overlap uses the two angular coordinates
of the incoming torus and signed depth. In these variables both the collar
chart and the corrected exterior chart are smooth and have positive
Jacobian. This supplies the remaining compatibility condition for the
oriented smooth atlas of the actual Dehn filling quotient.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding Filter Set
open scoped ContDiff Topology

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (k : Cycles.Component σ → ℤ) (H : Sphere3 ≃ₜ Sphere3)
    (a : Cycles.Component σ → ℝ) (g : Cycles.Component σ → Loop → Plane)

local notation "T" => B.neighborhood k

/-- The corrected coordinates give a smooth positive transition on the
exterior side of the collar, even for merely continuous input strands. -/
theorem seam_cartesian (ha : ∀ c, (T).radius c < a c)
    (hg : ∀ c, ContDiff ℝ ∞ (fun t : ℝ => g c (t : Loop)))
    (hH : ∀ c (θ : Loop) (z : RoundDisk), ‖z.val‖ ≤ a c →
      H (OnePoint.some ((T).coord c (θ,z))) =
        OnePoint.some (torus (((cycleIndex σ).length c) • θ)
          (g c θ + B.radius • page (rotateDisk (k c) θ z).val)))
    (c : Cycles.Component σ) :
    Compatible (seamChart T a ha c) (exteriorChart T H finiteChart) := by
  apply Compatible.of_param
  intro p hp
  obtain ⟨q,hq,hs,rfl⟩ := seam_side T H a ha c (finite_mem_family T H) hp
  obtain ⟨x,rfl,hd⟩ := liftAngles_surjective q
  have hx : x 2 ∈ Ioo (-1 : ℝ) 0 := hd.symm ▸ And.intro hq.1.1 hs
  have hN : ∀ᶠ y in 𝓝 x, y 2 ∈ Ioo (-1 : ℝ) 0 ∧ liftAngles y ∈ window T a c := by
    have hc : Continuous (fun y : Model3 => y 2) := by fun_prop
    exact ((isOpen_Ioo.preimage hc).eventually_mem hx).and
      (((window_open T a c).preimage liftAngles_continuous).eventually_mem hq)
  let f := seamMap T c ∘ liftAngles
  have hf : Continuous f := (seamMap_embedding T c).continuous.comp liftAngles_continuous
  refine ⟨f,x,rfl,hf.continuousAt,?_,?_⟩
  · apply (plugProbe_good x (hx.2.trans zero_lt_one)).congr
    filter_upwards [hN] with y hy
    exact (liftAngles_plug y ⟨hy.1.1,hy.1.2.trans zero_lt_one⟩).symm.trans
      (seamChart_apply T a ha c _ hy.2).symm
  · apply (exteriorProbe_good ((cycleIndex σ).length c) (k c) ((T).radius c) B.radius
      (fun t : ℝ => g c (t : Loop)) ((cycleIndex σ).positive c)
      ((T).radius_pos c) ((T).radius_lt_one c) B.radius_pos (hg c) x hx.2).congr
    filter_upwards [hN] with y hy
    obtain ⟨u,hu,hout,_,he⟩ := corrected_probe B k H a g hH c y hy.1 hy.2
    change _ = exteriorChart T H finiteChart (seamMap T c (liftAngles y))
    rw [hu, exteriorChart_apply T H _ u hout, he]

end UMTC.Smoothing

namespace UMTC.Embedding.Braid

open UMTC.Smoothing

/-- Every integral twist of every finite geometric braid admits an oriented
smoothing on the specified topological quotient, fixed outside its tubes. -/
theorem smoothing_exists {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (k : Cycles.Component σ → ℤ) : Nonempty ((B.neighborhood k).Smooth 0) := by
  obtain ⟨H,a,g,ha,_,hg,hfix,hinfty,hH⟩ := B.correction k
  exact smooth_of_exterior_overlap (B.neighborhood k) H a ha hfix hinfty
    (seam_cartesian B k H a g ha hg hH)

end UMTC.Embedding.Braid

namespace UMTC.Filling

/-- A relative smoothing exists for every framed braid presentation. -/
theorem relativeSmoothing : RelativeSmoothing := fun b => b.braid.smoothing_exists b.framing

end UMTC.Filling
