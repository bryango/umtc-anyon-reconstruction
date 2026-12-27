module

public import UMTC.Filling.Atlas
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# Orientation-preserving inversion in three dimensions

Inversion in the unit sphere reverses orientation. Following it by
central reflection restores orientation in odd dimension. The composite
extends to an involution of the compactification interchanging zero
and the point at infinity.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling EuclideanGeometry Filter Topology Set
open scoped ContDiff InnerProductSpace Classical

def negInv (x : Model3) : Model3 := -inversion 0 1 x

@[simp] theorem negInv_zero : negInv 0 = 0 := by simp [negInv]

theorem negInv_involutive : Function.Involutive negInv := by
  intro x
  have ho (y : Model3) : inversion 0 1 (-y) = -inversion 0 1 y := by
    simp [inversion, dist_zero_right]
  rw [negInv, negInv, ho, neg_neg, inversion_inversion _ one_ne_zero]

theorem negInv_ne_zero {x : Model3} (hx : x ≠ 0) : negInv x ≠ 0 :=
  fun h => hx (negInv_involutive.injective (h.trans negInv_zero.symm))

theorem negInv_norm (x : Model3) : ‖negInv x‖ = ‖x‖⁻¹ := by
  simpa [negInv, dist_zero_right, one_div] using dist_inversion_center (0 : Model3) x 1

theorem negInv_smooth {x : Model3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ negInv x :=
  (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx).neg

/-- The radial and the two transverse scale factors all have modulus ‖x‖⁻². -/
theorem negInv_det {x : Model3} (hx : x ≠ 0) :
    LinearMap.det (fderiv ℝ negInv x).toLinearMap = (‖x‖⁻¹) ^ 6 := by
  rw [show negInv = -(inversion 0 1 : Model3 → Model3) from rfl,
    (hasFDerivAt_inversion (R := 1) hx).neg.fderiv, sub_zero, dist_zero_right, one_div]
  let K : Submodule ℝ Model3 := (ℝ ∙ x)ᗮ
  change LinearMap.det (-((‖x‖⁻¹) ^ 2 • K.reflection.toLinearMap)) = _
  rw [← neg_one_smul ℝ, LinearMap.det_smul, LinearMap.det_smul, Submodule.det_reflection]
  have hr : Module.finrank ℝ Kᗮ = 1 := by
    rw [show K = (ℝ ∙ x)ᗮ from rfl, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hx]
  rw [hr, show Module.finrank ℝ Model3 = 3 by simp [Model3]]
  ring

theorem negInv_det_pos {x : Model3} (hx : x ≠ 0) :
    0 < LinearMap.det (fderiv ℝ negInv x).toLinearMap := by
  rw [negInv_det hx]
  exact pow_pos (inv_pos.mpr (norm_pos_iff.mpr hx)) _

def exchange (p : OnePoint Model3) : OnePoint Model3 :=
  p.elim (OnePoint.some 0) (fun x => if x = 0 then OnePoint.infty else OnePoint.some (negInv x))

@[simp] theorem exchange_infty : exchange OnePoint.infty = OnePoint.some 0 := rfl

@[simp] theorem exchange_zero : exchange (OnePoint.some 0) = OnePoint.infty := by
  simp [exchange]

theorem exchange_some {x : Model3} (hx : x ≠ 0) :
    exchange (OnePoint.some x) = OnePoint.some (negInv x) := by
  simp [exchange, hx]

theorem exchange_involutive : Function.Involutive exchange := by
  intro p
  cases p with
  | infty => exact exchange_zero
  | coe x =>
    by_cases hx : x = 0
    · subst x
      rw [exchange_zero, exchange_infty]
    rw [exchange_some hx, exchange_some (negInv_ne_zero hx), negInv_involutive x]

private theorem negInv_zero_limit :
    Tendsto negInv (𝓝[≠] (0 : Model3)) (coclosedCompact Model3) := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact tendsto_neg_cobounded.comp
    (tendsto_inversion_nhdsNE_center_cobounded (R := 1) one_ne_zero)

private theorem negInv_infty_limit :
    Tendsto negInv (coclosedCompact Model3) (𝓝 0) := by
  rw [coclosedCompact_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [negInv_norm]
  exact tendsto_norm_cocompact_atTop.inv_tendsto_atTop

theorem exchange_continuous : Continuous exchange := by
  rw [OnePoint.continuous_iff]
  constructor
  · refine (OnePoint.continuous_coe.continuousAt.tendsto.comp
      negInv_infty_limit).congr' ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(isCompact_singleton (x := (0 : Model3))).compl_mem_cocompact]
      with x hx using (exchange_some hx).symm
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds, exchange_zero]
      refine (OnePoint.tendsto_coe_infty.comp negInv_zero_limit).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (exchange_some hy).symm
    refine (OnePoint.continuous_coe.continuousAt.comp
      (negInv_smooth hx).continuousAt).congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact (exchange_some hy).symm

def exchangeHomeomorph : OnePoint Model3 ≃ₜ OnePoint Model3 where
  toFun := exchange
  invFun := exchange
  left_inv := exchange_involutive
  right_inv := exchange_involutive
  continuous_toFun := exchange_continuous
  continuous_invFun := exchange_continuous

end UMTC.Smoothing
