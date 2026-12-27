module

public import UMTC.Geometry.Manifold
public import UMTC.Geometry.TorusAtlas
public import UMTC.Geometry.TorusProjection

/-!
# The oriented three-torus

The quotient of Euclidean three-space by the standard integer lattice
has an atlas of local inverse sheets with positive Jacobian.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace UMTC.FlatTorus

universe u

/-- Construct the oriented manifold from the projection of Euclidean space. -/
def ofProjection {T : Type u} [TopologicalSpace T] [AddCommGroup T]
    [T2Space T] [SecondCountableTopology T] [CompactSpace T]
    (p : EuclideanSpace ℝ (Fin 3) →+ T) (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) : ClosedThreeManifold.{u} :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) T := hp.chartedSpace hs
  letI : IsManifold (𝓡 3) ∞ T := hp.isManifold hs (smoothTransitions p)
  { Carrier := T
    connected := hs.connectedSpace hp.continuous
    oriented := by
      intro e he f hf x hx
      rw [transition_derivative p hp hs e he f hf x hx]
      change 0 < LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
      rw [LinearMap.det_id]
      exact zero_lt_one }

/-- The closed connected oriented manifold ℝ³/ℤ³. -/
def manifold : ClosedThreeManifold.{0} :=
  ofProjection projection localHomeo surjective

/-- The same torus with its points in an arbitrary universe. -/
def lift : ClosedThreeManifold.{u} :=
  ofProjection (T := ULift.{u} Space) (AddEquiv.ulift.symm.toAddMonoidHom.comp projection)
    (Homeomorph.ulift.symm.isLocalHomeomorph.comp localHomeo)
    (Homeomorph.ulift.symm.surjective.comp surjective)

instance : Nonempty ClosedThreeManifold.{u} := ⟨lift⟩

instance : Nonempty OrientedThreeManifold.{u} := ⟨lift.toClass⟩

end UMTC.FlatTorus
