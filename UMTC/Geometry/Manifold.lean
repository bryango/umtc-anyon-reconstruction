module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Determinant

/-!
# Closed connected oriented three-manifolds

An oriented smooth atlas is a choice of charts whose transition functions
have positive Jacobian determinant. The model space is all of Euclidean
three-space, so there is no boundary. Connectedness includes nonemptiness.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace UMTC

universe u

/-- A closed connected smooth three-manifold with an oriented atlas. -/
structure ClosedThreeManifold where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [hausdorff : T2Space Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [compact : CompactSpace Carrier]
  [connected : ConnectedSpace Carrier]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Carrier]
  [smooth : IsManifold (𝓡 3) ∞ Carrier]
  oriented : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) Carrier,
    ∀ f ∈ atlas (EuclideanSpace ℝ (Fin 3)) Carrier,
    ∀ x ∈ e.source ∩ f.source,
      0 < LinearMap.det (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap

attribute [instance] ClosedThreeManifold.topology ClosedThreeManifold.hausdorff
  ClosedThreeManifold.secondCountable ClosedThreeManifold.compact ClosedThreeManifold.connected
  ClosedThreeManifold.charts ClosedThreeManifold.smooth

namespace ClosedThreeManifold

variable {M N P : ClosedThreeManifold.{u}}

/-- Jacobian of a smooth map, evaluated in the preferred oriented charts. -/
def jacobian (f : M.Carrier → N.Carrier) (x : M.Carrier) : ℝ :=
  LinearMap.det
    ((tangentSpaceCastModel (𝓡 3) (f x)).toLinearEquiv.toLinearMap ∘ₗ
      (mfderiv (𝓡 3) (𝓡 3) f x).toLinearMap ∘ₗ
      (tangentSpaceCastModel (𝓡 3) x).symm.toLinearEquiv.toLinearMap)

/-- A smooth diffeomorphism with positive Jacobian everywhere. -/
def OrientedDiffeomorphic (M N : ClosedThreeManifold.{u}) : Prop :=
  ∃ f : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier, ∀ x, 0 < jacobian f x

theorem jacobian_id (x : M.Carrier) : jacobian (N := M) id x = 1 := by
  unfold jacobian
  rw [mfderiv_id]
  exact LinearMap.det_id

theorem jacobian_trans (f : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier)
    (g : N.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P.Carrier) (x : M.Carrier) :
    jacobian (f.trans g) x = jacobian g (f x) * jacobian f x := by
  unfold jacobian
  rw [Diffeomorph.coe_trans, mfderiv_comp x (g.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x), ← LinearMap.det_comp]
  rfl

@[refl] theorem OrientedDiffeomorphic.refl (M : ClosedThreeManifold.{u}) :
    M.OrientedDiffeomorphic M := by
  refine ⟨Diffeomorph.refl (𝓡 3) M.Carrier ∞, fun x => ?_⟩
  rw [Diffeomorph.coe_refl, jacobian_id]
  exact zero_lt_one

@[symm] theorem OrientedDiffeomorphic.symm (h : M.OrientedDiffeomorphic N) :
    N.OrientedDiffeomorphic M := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun y => pos_of_mul_pos_right ?_ (hf (f.symm y)).le⟩
  rw [← jacobian_trans, Diffeomorph.symm_trans_self, Diffeomorph.coe_refl, jacobian_id]
  exact zero_lt_one

theorem OrientedDiffeomorphic.trans (h : M.OrientedDiffeomorphic N) (k : N.OrientedDiffeomorphic P) :
    M.OrientedDiffeomorphic P := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  refine ⟨f.trans g, fun x => ?_⟩
  rw [jacobian_trans]
  exact mul_pos (hg (f x)) (hf x)

section Charts

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- In the preferred charts the manifold Jacobian is the ordinary Jacobian. -/
theorem jacobian_eq (f : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) (x : M.Carrier) :
    jacobian f x =
      LinearMap.det (fderiv ℝ (chartAt E (f x) ∘ f ∘ (chartAt E x).symm)
        (chartAt E x x)).toLinearMap := by
  have h := (f.mdifferentiable (by simp) x).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  exact congrArg (fun T : E →L[ℝ] E => LinearMap.det T.toLinearMap) h.fderiv.symm

private theorem positive_comp {g h : E → E} {x : E}
    (hg : 0 < LinearMap.det (fderiv ℝ g (h x)).toLinearMap)
    (hh : 0 < LinearMap.det (fderiv ℝ h x).toLinearMap) :
    0 < LinearMap.det (fderiv ℝ (g ∘ h) x).toLinearMap := by
  have diff {k : E → E} {y : E} (h : 0 < LinearMap.det (fderiv ℝ k y).toLinearMap) :
      DifferentiableAt ℝ k y := by
    by_contra hn
    rw [fderiv_zero_of_not_differentiableAt hn] at h
    simp [LinearMap.det_zero] at h
  rw [fderiv_comp x (diff hg) (diff hh), ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos hg hh

/-- Positivity in the preferred charts is equivalent to positivity in all oriented charts. -/
theorem jacobian_pos_iff (f : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) (x : M.Carrier) :
    0 < jacobian f x ↔ ∀ a ∈ atlas E M.Carrier, ∀ b ∈ atlas E N.Carrier,
      x ∈ a.source → f x ∈ b.source →
      0 < LinearMap.det (fderiv ℝ (b ∘ f ∘ a.symm) (a x)).toLinearMap := by
  rw [jacobian_eq]
  constructor
  · intro hf a ha b hb hx hy
    let p := chartAt E x
    let q := chartAt E (f x)
    have hp : x ∈ p.source := mem_chart_source _ _
    have hq : f x ∈ q.source := mem_chart_source _ _
    have h₁ := M.oriented a ha p (chart_mem_atlas _ _) x ⟨hx, hp⟩
    have h₂ := N.oriented q (chart_mem_atlas _ _) b hb (f x) ⟨hq, hy⟩
    have hax := (a.continuousAt_symm (a.map_source hx)).tendsto
    rw [a.left_inv hx] at hax
    have he : b ∘ f ∘ a.symm =ᶠ[𝓝 (a x)]
        (b ∘ q.symm) ∘ (q ∘ f ∘ p.symm) ∘ (p ∘ a.symm) := by
      have hfy := (f.continuous.tendsto x).comp hax
      filter_upwards [hax.eventually (p.open_source.mem_nhds hp),
        hfy.eventually (q.open_source.mem_nhds hq)] with y u v
      change a.symm y ∈ p.source at u
      change f (a.symm y) ∈ q.source at v
      simp only [Function.comp_apply, p.left_inv u, q.left_inv v]
    rw [he.fderiv_eq]
    apply positive_comp
    · simp only [Function.comp_apply, a.left_inv hx, p.left_inv hp]
      exact h₂
    · apply positive_comp _ h₁
      rw [Function.comp_apply, a.left_inv hx]
      exact hf
  · exact fun h => h _ (chart_mem_atlas _ x) _ (chart_mem_atlas _ (f x))
      (mem_chart_source _ x) (mem_chart_source _ (f x))

end Charts

/-- The relation used when passing from smooth manifolds to their oriented classes. -/
def orientedSetoid : Setoid ClosedThreeManifold.{u} where
  r := OrientedDiffeomorphic
  iseqv := ⟨OrientedDiffeomorphic.refl, OrientedDiffeomorphic.symm, OrientedDiffeomorphic.trans⟩

end ClosedThreeManifold

/-- Oriented diffeomorphism classes of closed connected smooth three-manifolds. -/
abbrev OrientedThreeManifold := Quotient ClosedThreeManifold.orientedSetoid.{u}

/-- The oriented diffeomorphism class of a closed connected three-manifold. -/
def ClosedThreeManifold.toClass (M : ClosedThreeManifold.{u}) : OrientedThreeManifold.{u} :=
  Quotient.mk ClosedThreeManifold.orientedSetoid M

theorem ClosedThreeManifold.toClass_eq_iff (M N : ClosedThreeManifold.{u}) :
    M.toClass = N.toClass ↔ M.OrientedDiffeomorphic N := Quotient.eq

/-- Every oriented class has a smooth representative. -/
theorem ClosedThreeManifold.toClass_surjective :
    Function.Surjective ClosedThreeManifold.toClass.{u} :=
  Quotient.mk_surjective

end UMTC
