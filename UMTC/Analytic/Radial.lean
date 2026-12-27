module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Homogeneous moments on the sphere

The direction of a standard Gaussian is uniform and independent of its radius.
For a homogeneous integrand, the radial integral contributes the same scalar
to every moment of a given degree.
-/

public section

namespace UMTC

open MeasureTheory ProbabilityTheory Metric TauCeti TauCeti.Probability

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private theorem gaussian_radial_factor (n : ℕ) (f : E → ℂ) (hf : Continuous f)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = (r : ℂ)^n * f x) :
    (∫ x, f x ∂stdGaussian E) =
      (∫ r, r ^ n ∂chiMeasure (Module.finrank ℝ E) 1) •
        ∫ u : sphere (0 : E) 1, f u.val ∂uniformSphereMeasure E := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have h₀ : ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
    rw [ae_iff, stdGaussian_eq_withDensity_norm E]
    apply withDensity_absolutelyContinuous
    simp
  let p : E → sphere (0 : E) 1 × ℝ := fun x ↦ (sphereDirection e x, ‖x‖)
  let g : sphere (0 : E) 1 × ℝ → ℂ := fun z ↦ z.2 ^ n • f z.1.val
  have hp : Measurable p := (measurable_sphereDirection e).prodMk measurable_norm
  have hg : Continuous g := by unfold g; fun_prop
  have hfg : f =ᵐ[stdGaussian E] g ∘ p := by
    filter_upwards [h₀] with x hx
    change f x = ‖x‖ ^ n • f (sphereDirection e x)
    rw [Complex.real_smul, Complex.ofReal_pow, ← hom _ (norm_pos_iff.mpr hx),
      norm_smul_sphereDirection]
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  rw [integral_congr_ae hfg, Function.comp_def,
    ← integral_map hp.aemeasurable hg.aestronglyMeasurable,
    stdGaussian_map_sphereDirection_prod_norm e, ← integral_prod_swap]
  exact integral_prod_smul (fun r : ℝ ↦ r ^ n) (fun u : sphere (0 : E) 1 ↦ f u.val)

/-- Spherical moments are proportional to Gaussian moments, uniformly in the
choice of a continuous homogeneous function of degree `n`. -/
theorem sphere_moment_of_gaussian (n : ℕ) :
    ∃ c : ℂ, ∀ f : E → ℂ, Continuous f →
      (∀ r : ℝ, 0 < r → ∀ x, f (r • x) = (r : ℂ)^n * f x) →
      (∫ x : sphere (0 : E) 1, f x.val ∂(volume : Measure E).toSphere) =
        c * ∫ x, f x ∂stdGaussian E := by
  let a := ∫ r, r ^ n ∂chiMeasure (Module.finrank ℝ E) 1
  let b := (((volume : Measure E).toSphere Set.univ)⁻¹).toReal
  have ha : 0 < a := by
    have hd : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
    rw [show a = _ from integral_pow_chiMeasure hd one_pos n]
    positivity
  have hb : 0 < b := by
    unfold b
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos
      (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _))
  refine ⟨((a * b : ℝ) : ℂ)⁻¹, fun f hf hom ↦ ?_⟩
  rw [gaussian_radial_factor E n f hf hom, uniformSphereMeasure_def,
    integral_smul_measure, smul_smul, Complex.real_smul]
  exact (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne') _).symm

end UMTC
