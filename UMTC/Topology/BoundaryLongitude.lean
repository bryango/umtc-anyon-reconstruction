module

public import UMTC.Topology.BasicInputs
import UMTC.Topology.BoundaryRadial

/-!
# The longitude projection under a change of tubular coordinates

Contract the source meridians to the oriented core. The ambient
homeomorphism carries this contraction into the closed target tube.
Reading its first coordinate gives a free homotopy on the torus.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry

/-- The first boundary coordinate follows the given parametrization of the core. -/
theorem boundary_longitude {L K : OrientedLink} (T : L.Tubes) (S : K.Tubes)
    (c : L.Component) (d : K.Component) (F : Point ≃ₜ Point)
    (hc : ∀ t, F (L.circle c t) = K.circle d t)
    (ht : F '' T.inside c = S.inside d)
    (φ : Torus ≃ₜ Torus) (hφ : ∀ x, F (T.boundary c x) = S.boundary d (φ x)) :
    TorusHomotopy (fun x => (φ x).1) Prod.fst := by
  obtain ⟨H, hH, h₀, h₁, hr⟩ := radial_homotopy T c
  have hm (p : Time × Torus) : F (H p) ∈ Set.range (S.coord d) := by
    apply closure_minimal (S.inside_subset d) (S.embedding d).isClosed_range
    rw [← ht, ← F.image_closure]
    exact ⟨H p, hr p, rfl⟩
  choose U hU using hm
  have hu : Continuous U := by
    rw [(S.embedding d).isEmbedding.continuous_iff,
      show S.coord d ∘ U = F ∘ H from funext hU]
    exact F.continuous.comp hH
  refine ⟨Prod.fst ∘ U, continuous_fst.comp hu, fun x => ?_, fun x => ?_⟩
  · have he : U (0, x) = ((φ x).1, S.meridian d (φ x).2) := by
      apply (S.embedding d).injective
      rw [hU, h₀, hφ]
      rfl
    exact congrArg Prod.fst he
  · have he : U (1, x) = (x.1, roundOrigin) := by
      apply (S.embedding d).injective
      rw [hU, h₁, hc, S.core]
    exact congrArg Prod.fst he

end UMTC.Topology
