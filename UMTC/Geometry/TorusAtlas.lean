module

public import Mathlib.Geometry.Manifold.ContMDiffTransitions
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Determinant

/-!
# The translation atlas of a flat three-torus

Local inverses of an additive covering differ locally by a translation
through an element of the kernel. Their transition maps have identity derivative.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace UMTC.FlatTorus

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {T : Type*} [TopologicalSpace T] [AddCommGroup T] (p : E →+ T)

omit [TopologicalSpace T] in
theorem smoothTransitions : ContMDiffTransitions (𝓡 3) ∞ p := by
  intro x y hxy
  refine ⟨fun z => z + (y - x), (add_comm x (y - x)).trans (sub_add_cancel _ _), ?_, ?_⟩
  · exact (contDiffAt_id.add contDiffAt_const).contMDiffAt
  · exact Filter.EventuallyEq.of_eq (by funext z; simp [hxy])

variable (hp : IsLocalHomeomorph p)

/-- An inverse sheet of the covering is locally a translation after projection. -/
theorem sheet_translation (y z : E) (h : p z ∈ (hp.localInverseAt y).source) :
    (hp.localInverseAt y) ∘ p =ᶠ[𝓝 z] fun w => w + (hp.localInverseAt y (p z) - z) := by
  let e := hp.localInverseAt y
  have he : p (e (p z)) = p z := hp.apply_localInverseAt_of_mem h
  have ht : ContinuousAt (fun w => w + (e (p z) - z)) z := continuousAt_id.add continuousAt_const
  have hmem : z + (e (p z) - z) ∈ e.target := by
    rw [add_comm, sub_add_cancel]
    exact e.map_source h
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h),
    ht.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with w hw hw'
  apply hp.injOn_localInverseAt_target (e.map_source hw) hw'
  change p (e (p w)) = p (w + (e (p z) - z))
  rw [map_add, map_sub, he, sub_self, add_zero]
  exact hp.apply_localInverseAt_of_mem hw

/-- The derivative of every overlap map in the pushed-forward atlas is the identity. -/
theorem transition_derivative (hs : Function.Surjective p) :
    letI : ChartedSpace E T := hp.chartedSpace hs
    ∀ e ∈ atlas E T, ∀ f ∈ atlas E T, ∀ x ∈ e.source ∩ f.source,
      fderiv ℝ (f ∘ e.symm) (e x) = ContinuousLinearMap.id ℝ E := by
  let : ChartedSpace E T := hp.chartedSpace hs
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x ⟨hx, hx'⟩
  simp only [chartAt_self_eq, OpenPartialHomeomorph.trans_refl] at hx hx' ⊢
  rw [hp.localInverseAt_symm]
  rw [(sheet_translation p hp _ _ (by rw [hp.apply_localInverseAt_of_mem hx]; exact hx')).fderiv_eq]
  exact (hasFDerivAt_id _).add_const _ |>.fderiv

end UMTC.FlatTorus
