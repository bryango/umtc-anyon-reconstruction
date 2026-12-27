module

public import UMTC.Topology.BasicInputs

/-!
# Isotopies of a collection of boundary tori

An isotopy on each component gives a homeomorphism of the whole collar,
preserving both the component index and the collar parameter.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding

theorem collar_family {L : OrientedLink} (F : L.Component → Time → Torus ≃ₜ Torus)
    (hF : ∀ c, Continuous (fun p : Time × Torus => F c p.1 p.2)) :
    ∃ G : (L.Tori × Time) ≃ₜ (L.Tori × Time),
      ∀ c x t, G (⟨c,x⟩,t) = (⟨c,F c t x⟩, t) := by
  let e : (L.Tori × Time) ≃ (L.Tori × Time) :=
    { toFun p := (⟨p.1.1, F p.1.1 p.2 p.1.2⟩, p.2)
      invFun p := (⟨p.1.1, (F p.1.1 p.2).symm p.1.2⟩, p.2)
      left_inv := by rintro ⟨⟨c,x⟩,t⟩; simp
      right_inv := by rintro ⟨⟨c,x⟩,t⟩; simp }
  let f : (Σ _ : L.Component, Torus × Time) → L.Tori × Time :=
    fun p => e (⟨p.1,p.2.1⟩,p.2.2)
  have hf : Continuous f := by
    refine continuous_sigma_iff.mpr fun c => ?_
    exact (continuous_sigmaMk.comp ((hF c).comp continuous_swap)).prodMk continuous_snd
  have he : Continuous e := hf.comp Homeomorph.sigmaProdDistrib.continuous
  exact ⟨he.homeoOfEquivCompactToT2, fun _ _ _ => rfl⟩

end UMTC.Topology
