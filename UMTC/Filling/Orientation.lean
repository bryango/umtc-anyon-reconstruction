module

public import UMTC.Embedding.Solid
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Orientation of the braid coordinates

The coordinates of the tube are increasing angle in turns, logarithmic
radius, and decreasing height. The last coordinate is the reflection
used in the page framing. The Jacobian in standard Cartesian coordinates
is everywhere positive.
-/

@[expose] public section

noncomputable section

namespace UMTC.Filling

open UMTC.Embedding UMTC.Geometry Real
open scoped ContDiff

/-- The local cylindrical coordinates used to orient a transverse page. -/
def cylindrical (x : Point) : Point :=
  torus (x 0 : Loop) (page (x 1, x 2))

theorem cylindrical_apply (x : Point) :
    cylindrical x =
      ![exp (x 1) * cos (2 * π * x 0), exp (x 1) * sin (2 * π * x 0), -x 2] := by
  simp only [cylindrical, torus, page, loopHomeomorphCircle,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one,
    Circle.coe_exp, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cylindrical_smooth : ContDiff ℝ ∞ cylindrical := by
  rw [show cylindrical = _ from funext cylindrical_apply]
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

private def partialAxis (i : Fin 3) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def derivative (x : Point) : Point →L[ℝ] Point :=
  let θ := 2 * π * x 0
  let r := exp (x 1)
  let dθ := (2 * π) • partialAxis 0
  let dr := r • partialAxis 1
  ContinuousLinearMap.pi
    ![r • (-sin θ • dθ) + cos θ • dr, r • (cos θ • dθ) + sin θ • dr, -partialAxis 2]

private theorem cylindrical_hasFDerivAt (x : Point) : HasFDerivAt cylindrical (derivative x) x := by
  have hθ := ((partialAxis 0).hasFDerivAt (x := x)).const_mul (2 * π)
  have hr := ((partialAxis 1).hasFDerivAt (x := x)).exp
  rw [show cylindrical = _ from funext cylindrical_apply]
  refine hasFDerivAt_pi'.mpr ?_
  intro i
  fin_cases i
  · exact hr.mul hθ.cos
  · exact hr.mul hθ.sin
  · exact ((partialAxis 2).hasFDerivAt (x := x)).neg

theorem cylindrical_differentiable : Differentiable ℝ cylindrical :=
  fun x => (cylindrical_hasFDerivAt x).differentiableAt

theorem cylindrical_matrix (x : Point) :
    LinearMap.toMatrix' (fderiv ℝ cylindrical x).toLinearMap =
      let θ := 2 * π * x 0
      let r := exp (x 1)
      !![-2 * π * r * sin θ, r * cos θ, 0;
          2 * π * r * cos θ, r * sin θ, 0;
          0, 0, -1] := by
  rw [(cylindrical_hasFDerivAt x).fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, derivative, partialAxis] <;> ring

theorem cylindrical_det (x : Point) :
    LinearMap.det (fderiv ℝ cylindrical x).toLinearMap = 2 * π * exp (x 1) ^ 2 := by
  rw [← LinearMap.det_toMatrix', cylindrical_matrix, Matrix.det_fin_three]
  simp
  calc
    _ = 2 * π * exp (x 1) ^ 2 * (sin (2 * π * x 0) ^ 2 + cos (2 * π * x 0) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem cylindrical_det_pos (x : Point) :
    0 < LinearMap.det (fderiv ℝ cylindrical x).toLinearMap := by
  rw [cylindrical_det]
  exact mul_pos (mul_pos zero_lt_two Real.pi_pos) (pow_pos (Real.exp_pos _) _)

end UMTC.Filling
