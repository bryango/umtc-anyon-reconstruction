module

public import UMTC.Filling.Realization

/-!
# Topological inputs for surgery presentations

The surgery theorem concerns arbitrary smooth links in the three-sphere.
The framed braid theorem compares link exteriors before any surgery, with
a prescribed longitude on each boundary torus. Uniqueness of smoothing
is a statement about arbitrary closed oriented smooth three-manifolds.
-/

@[expose] public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry UMTC.Filling
open scoped ContDiff

/-- The open product tubes are smooth, with positive coordinates given
by the oriented core and the real and imaginary axes in the disk. -/
def SmoothPositive {L : OrientedLink} (T : L.Tubes) : Prop :=
  ∀ c : L.Component, ∃ F : Point → Point,
    ∀ (x : Point) (hx : ‖(⟨x 1,x 2⟩ : ℂ)‖ < 1),
      F x = T.coord c ((x 0 : Loop), ⟨⟨x 1,x 2⟩,
        by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le⟩) ∧
      ContDiffAt ℝ ∞ F x ∧ 0 < LinearMap.det (fderiv ℝ F x).toLinearMap

/-- The oriented Lickorish–Wallace theorem with framed tubular neighborhoods.
The coefficient is measured from the chosen longitude of each tube. -/
def LickorishWallace : Prop :=
  ∀ M : ClosedThreeManifold.{0}, ∃ (L : OrientedLink) (T : L.Tubes),
    SmoothPositive T ∧ ∃ (k : L.Component → ℤ) (s : T.Smooth k),
      s.manifold.OrientedDiffeomorphic M

/-- The link motion has compact support in the original three-space. -/
def FixedNearInfinity {L K : OrientedLink} (T : L.Tubes) (S : K.Tubes)
    (f : T.Exterior ≃ₜ S.Exterior) : Prop :=
  ∃ B : Set Point, IsCompact B ∧ ∀ (x : T.Exterior) (p : Point),
    x.val = OnePoint.some p → p ∉ B → (f x).val = x.val

/-- Framed Alexander theorem in exterior coordinates. A braid longitude
follows the prescribed framing, and a positive meridian remains a positive
meridian. This uses tubular neighborhood uniqueness after braiding the link. -/
def FramedAlexander : Prop :=
  ∀ (L : OrientedLink) (T : L.Tubes), SmoothPositive T → ∀ k : L.Component → ℤ,
    ∃ (b : FramedBraid) (e : b.link.Component ≃ L.Component)
      (f : b.tubes.Exterior ≃ₜ T.Exterior), FixedNearInfinity b.tubes T f ∧
      ∀ (c : b.link.Component) (x : Loop × Loop),
        f (b.tubes.site c x) = T.site (e c) (x.1,x.2 + k (e c) • x.1)

/-- Agreement in oriented coordinates on a nonempty open patch fixes the sign
of a homeomorphism of connected manifolds. -/
def CommonPatch (M N : ClosedThreeManifold.{0}) (g : M.Carrier ≃ₜ N.Carrier) : Prop :=
  ∃ e ∈ atlas Model3 M.Carrier, ∃ h ∈ atlas Model3 N.Carrier,
    ∃ U : Set M.Carrier, IsOpen U ∧ U.Nonempty ∧ U ⊆ e.source ∧
      g '' U ⊆ h.source ∧ ∀ x ∈ U, h (g x) = e x

/-- The oriented uniqueness theorem for smooth structures in dimension three,
in the special case where the sign is witnessed on a coordinate patch. -/
def MoiseUniqueness : Prop :=
  ∀ (M N : ClosedThreeManifold.{0}) (g : M.Carrier ≃ₜ N.Carrier),
    CommonPatch M N g → M.OrientedDiffeomorphic N

end UMTC.Topology
