module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The projection from Euclidean space to the unit three-torus

Each coordinate is taken modulo one. A product of three local inverses
of the circle projection provides a local inverse of the torus projection.
-/

@[expose] public section

noncomputable section

namespace UMTC.FlatTorus

/-- Three copies of the additive circle of period one. -/
abbrev Space := UnitAddTorus (Fin 3)

/-- Reduction modulo the integer lattice. -/
def projection : EuclideanSpace ℝ (Fin 3) →+ Space where
  toFun x i := (x i : UnitAddCircle)
  map_add' x y := by
    funext i
    exact AddCircle.coe_add (1 : ℝ) (x i) (y i)
  map_zero' := by
    funext i
    exact AddCircle.coe_zero (1 : ℝ)

theorem surjective : Function.Surjective projection := by
  intro y
  choose x hx using fun i => QuotientAddGroup.mk_surjective (y i)
  exact ⟨WithLp.toLp 2 x, funext hx⟩

theorem localHomeo : IsLocalHomeomorph projection := by
  have h : IsLocalHomeomorph (fun (x : Fin 3 → ℝ) i => (x i : UnitAddCircle)) := by
    intro x
    choose e he hcoe using fun i => AddCircle.isLocalHomeomorph_coe (1 : ℝ) (x i)
    refine ⟨OpenPartialHomeomorph.pi e, fun i _ => he i, ?_⟩
    exact funext fun y => funext fun i => congrFun (hcoe i) (y i)
  exact h.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isLocalHomeomorph

end UMTC.FlatTorus
