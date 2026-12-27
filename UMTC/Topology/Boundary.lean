module

public import UMTC.Topology.BasicInputs
import UMTC.Topology.BoundaryExterior
import UMTC.Topology.BoundaryTorus
import UMTC.Topology.BoundaryLongitude

/-!
# Boundary maps induced by an ambient motion of a link

The exterior map and its boundary maps are restrictions of a single
ambient homeomorphism. Fixing the parametrizations of the cores
determines the homotopy class of the longitude projection.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry

/-- An ambient motion matching the open tubes and their oriented cores
induces a homeomorphism of exteriors preserving the longitude projection
up to homotopy on every boundary torus. -/
theorem boundary_maps {L K : OrientedLink} (T : L.Tubes) (S : K.Tubes)
    (e : L.Component ≃ K.Component) (F : Point ≃ₜ Point) (hF : CompactMotion F)
    (hc : ∀ c t, F (L.circle c t) = K.circle (e c) t)
    (ht : ∀ c, F '' T.inside c = S.inside (e c)) :
    ∃ (f : T.Exterior ≃ₜ S.Exterior) (φ : L.Component → Torus ≃ₜ Torus),
      FixedNearInfinity T S f ∧
      (∀ c x, f (T.site c x) = S.site (e c) (φ c x)) ∧
      ∀ c, TorusHomotopy (fun x => (φ c x).1) Prod.fst := by
  obtain ⟨f, hfixed, hf⟩ := exterior_map T S e F hF ht
  choose φ hφ using fun c => boundary_torus T S c (e c) F (ht c)
  refine ⟨f, φ, hfixed, ?_, fun c => boundary_longitude T S c (e c) F
    (hc c) (ht c) (φ c) (hφ c)⟩
  intro c x
  apply Subtype.ext
  exact (hf (T.site c x) (T.boundary c x) rfl).trans (congrArg OnePoint.some (hφ c x))

end UMTC.Topology
