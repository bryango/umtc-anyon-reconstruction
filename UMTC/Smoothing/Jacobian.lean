module

public import UMTC.Filling.Orientation
public import UMTC.Smoothing.Atlas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orientation in a collar of the surgery torus

The first two coordinates are turns of the longitude and meridian
of the incoming torus. The third is signed depth, positive inside the plug.
On the exterior side the longitudinal coordinate becomes the negative
of the transverse angle, up to the assigned twist.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding UMTC.Embedding.OrientedLink.Tubes UMTC.Geometry Real
open scoped ContDiff

def polarOffset (r t : ℝ) : Plane := (r * cos (2 * π * t), r * sin (2 * π * t))

/-- The plug in cylindrical coordinates, continued through the seam. -/
def plugProbe (x : Model3) : Model3 :=
  let v := polarOffset (1 - x 2 / 2) (x 1)
  cartesian (cylindrical ![x 0,v.1,v.2])

/-- The exterior coordinates for a component with n strands and k extra turns. -/
def exteriorProbe (n : ℕ) (k : ℤ) (r R : ℝ) (g : ℝ → Plane) (x : Model3) : Model3 :=
  let v := page (g (x 1)) + R • polarOffset (r - (1-r)*x 2) ((k : ℝ)*x 1 - x 0)
  cartesian (cylindrical ![(n : ℝ)*x 1,v.1,v.2])

private def axis (i : Fin 3) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def plugMap (x : Point) : Point :=
  let v := polarOffset (1 - x 2 / 2) (x 1)
  ![x 0,v.1,v.2]

private def plugDerivative (x : Point) : Point →L[ℝ] Point :=
  let θ := 2 * π * x 1
  let r := 1 - x 2 * 2⁻¹
  let dθ := (2 * π) • axis 1
  let dr := -((2 : ℝ)⁻¹ • axis 2)
  ContinuousLinearMap.pi
    ![axis 0, r • (-sin θ • dθ) + cos θ • dr, r • (cos θ • dθ) + sin θ • dr]

private theorem plug_deriv (x : Point) : HasFDerivAt plugMap (plugDerivative x) x := by
  have hθ := ((axis 1).hasFDerivAt (x := x)).const_mul (2 * π)
  have hr := (((axis 2).hasFDerivAt (x := x)).mul_const 2⁻¹).const_sub 1
  unfold plugMap polarOffset
  simp only [div_eq_mul_inv]
  refine hasFDerivAt_pi'.mpr ?_
  intro i
  fin_cases i
  · exact (axis 0).hasFDerivAt
  · exact hr.mul hθ.cos
  · exact hr.mul hθ.sin

private theorem plug_smooth : ContDiff ℝ ∞ plugMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [plugMap, polarOffset] <;> fun_prop

private theorem plug_det (x : Point) :
    LinearMap.det (fderiv ℝ plugMap x).toLinearMap = π * (1 - x 2 / 2) := by
  rw [(plug_deriv x).fderiv, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, plugDerivative, axis]
  calc
    _ = π * (1 - x 2 / 2) * (sin (2*π*x 1) ^ 2 + cos (2*π*x 1) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private def exteriorMap (n : ℕ) (k : ℤ) (r R : ℝ) (g : ℝ → Plane) (x : Point) : Point :=
  let v := page (g (x 1)) + R • polarOffset (r - (1-r)*x 2) ((k : ℝ)*x 1 - x 0)
  ![(n : ℝ)*x 1,v.1,v.2]

private def exteriorDerivative (n : ℕ) (k : ℤ) (r R : ℝ) (g : ℝ → Plane) (x : Point) :
    Point →L[ℝ] Point :=
  let θ := 2 * π * ((k : ℝ)*x 1 - x 0)
  let ρ := r - (1-r) * x 2
  let dθ := (2 * π) • ((k : ℝ) • axis 1 - axis 0)
  let dρ := -((1-r) • axis 2)
  let dg := (fderiv ℝ g (x 1)).comp (axis 1)
  ContinuousLinearMap.pi
    ![(n : ℝ) • axis 1,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp dg + R • (ρ • (-sin θ • dθ) + cos θ • dρ),
      -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp dg) + R • (ρ • (cos θ • dθ) + sin θ • dρ)]

private theorem exterior_deriv (n : ℕ) (k : ℤ) (r R : ℝ) (g : ℝ → Plane)
    (hg : ContDiff ℝ ∞ g) (x : Point) :
    HasFDerivAt (exteriorMap n k r R g) (exteriorDerivative n k r R g x) x := by
  have h1 := (axis 1).hasFDerivAt (x := x)
  have hθ := ((h1.const_mul (k : ℝ)).sub ((axis 0).hasFDerivAt (x := x))).const_mul (2 * π)
  have hρ := (((axis 2).hasFDerivAt (x := x)).const_mul (1-r)).const_sub r
  have h := ((hg.differentiable (by simp) (x 1)).hasFDerivAt).comp x h1
  refine hasFDerivAt_pi'.mpr ?_
  intro i
  fin_cases i
  · exact h1.const_mul (n : ℝ)
  · exact h.fst.add ((hρ.mul hθ.cos).const_mul R)
  · exact h.snd.neg.add ((hρ.mul hθ.sin).const_mul R)

private theorem exterior_smooth (n : ℕ) (k : ℤ) (r R : ℝ) (g : ℝ → Plane)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (exteriorMap n k r R g) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [exteriorMap, page, polarOffset] <;> fun_prop

private theorem exterior_det (n : ℕ) (k : ℤ) (r R : ℝ) (g : ℝ → Plane)
    (hg : ContDiff ℝ ∞ g) (x : Point) :
    LinearMap.det (fderiv ℝ (exteriorMap n k r R g) x).toLinearMap =
      (n : ℝ) * (2 * π) * R ^ 2 * (1-r) * (r - (1-r)*x 2) := by
  rw [(exterior_deriv n k r R g hg x).fderiv, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, exteriorDerivative, axis]
  let θ := 2 * π * ((k : ℝ)*x 1 - x 0)
  calc
    _ = (n : ℝ) * (2 * π) * R ^ 2 * (1-r) * (r - (1-r)*x 2) *
      (sin θ ^ 2 + cos θ ^ 2) := by unfold θ; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Cartesian conversion conjugates the derivative. The remaining factor
in the determinant is the positive Jacobian of the cylindrical chart. -/
private theorem cartesian_probe (f : Point → Point) (x : Model3)
    (hf : ContDiff ℝ ∞ f)
    (hp : 0 < LinearMap.det (fderiv ℝ f (cartesian.symm x)).toLinearMap) :
    Good (cartesian ∘ (cylindrical ∘ f) ∘ cartesian.symm) x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let y := e.symm x
  have hc := (cylindrical_differentiable (f y)).hasFDerivAt.comp y
    ((hf.differentiable (by simp) y).hasFDerivAt)
  have hd := e.hasFDerivAt.comp x (hc.comp x e.symm.hasFDerivAt)
  refine ⟨(e.contDiff.comp ((cylindrical_smooth.comp hf).comp e.symm.contDiff)).contDiffAt, ?_⟩
  change 0 < LinearMap.det (fderiv ℝ (e ∘ (cylindrical ∘ f) ∘ e.symm) x).toLinearMap
  rw [hd.fderiv]
  exact lt_of_lt_of_eq (mul_pos (cylindrical_det_pos (f y)) hp)
    ((LinearMap.det_comp _ _).symm.trans (LinearMap.det_conj _ e.toLinearEquiv).symm)

/-- The plug coordinates preserve orientation throughout the collar. -/
theorem plugProbe_good (x : Model3) (hs : x 2 < 1) : Good plugProbe x := by
  refine cartesian_probe plugMap x plug_smooth ?_
  rw [plug_det]
  refine mul_pos Real.pi_pos ?_
  change 0 < 1 - x 2 / 2
  linarith

/-- The two sign changes, from longitude to negative meridian and from
radial distance to signed depth, give a positive determinant. -/
theorem exteriorProbe_good (n : ℕ) (k : ℤ) (r R : ℝ) (g : ℝ → Plane)
    (hn : 0 < n) (hr : 0 < r) (hr' : r < 1) (hR : 0 < R) (hg : ContDiff ℝ ∞ g)
    (x : Model3) (hs : x 2 < 0) : Good (exteriorProbe n k r R g) x := by
  refine cartesian_probe (exteriorMap n k r R g) x (exterior_smooth _ _ _ _ g hg) ?_
  rw [exterior_det n k r R g hg]
  have hd : 0 < 1 - r := sub_pos.mpr hr'
  have ht : (1-r) * cartesian.symm x 2 < 0 := mul_neg_of_pos_of_neg hd hs
  exact mul_pos (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hn)
    (mul_pos zero_lt_two Real.pi_pos)) (pow_pos hR _)) hd) (sub_pos.mpr (ht.trans hr))

end UMTC.Smoothing
