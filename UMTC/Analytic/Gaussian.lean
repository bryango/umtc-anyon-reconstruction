module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.CircularWick

/-!
# Mixed moments of the standard Gaussian in complex coordinates

The standard real Gaussian gives variance one to each real and imaginary part.
Thus a matched complex pair contributes two, and the two coordinates need
not be distinct within either family of factors.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate

namespace UMTC

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => EuclideanSpace ℂ I
local notation "γ" => stdGaussian V

private theorem inner_single_real (i : I) (c : ℂ) (x : V) :
    ⟪EuclideanSpace.single i c, x⟫_ℝ = (x i * conj c).re := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

omit [DecidableEq I] in
private theorem real_pair (u v : V) :
    Integrable (fun z : V => ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ) γ ∧
    (∫ z, ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ ∂γ) = ⟪u, v⟫_ℝ := by
  have hlp (x : V) := IsGaussian.memLp_dual γ (innerSL ℝ x) 2 (by simp)
  have mean (x : V) : (∫ z, ⟪x, z⟫_ℝ ∂γ) = 0 := integral_strongDual_stdGaussian (innerSL ℝ x)
  refine ⟨(hlp u).integrable_mul (hlp v), ?_⟩
  have h := covarianceBilin_apply_eq_cov (μ := γ) IsGaussian.memLp_two_id u v
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  simpa only [covariance, mean, sub_zero] using h.symm

private theorem coordinate_pair (i j : I) :
    (∫ z, z i * z j ∂γ) = 0 ∧
    (∫ z, z i * conj (z j) ∂γ) = 2 * (if i = j then 1 else 0) := by
  have pair (a b : ℂ) := real_pair (EuclideanSpace.single i a) (EuclideanSpace.single j b)
  have hrr := pair 1 1
  have hii := pair Complex.I Complex.I
  have hri := pair 1 Complex.I
  have hir := pair Complex.I 1
  simp only [inner_single_real, map_one, mul_one, Complex.conj_I, mul_neg,
    Complex.neg_re, Complex.mul_I_re, neg_neg, PiLp.single_apply] at hrr hii hri hir
  have lp (k : I) : MemLp (fun z : V => z k) 2 γ :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp
      ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ)
  have hzz : Integrable (fun z : V => z i * z j) γ := (lp i).integrable_mul (lp j)
  have hzc : Integrable (fun z : V => z i * conj (z j)) γ := (lp i).integrable_mul (lp j).star
  constructor
  · apply Complex.ext
    · rw [← RCLike.re_eq_complex_re, ← integral_re hzz, RCLike.re_eq_complex_re]
      simp only [Complex.mul_re, Complex.zero_re]
      rw [integral_sub hrr.1 hii.1, hrr.2, hii.2]
      split <;> simp
    · rw [← RCLike.im_eq_complex_im, ← integral_im hzz, RCLike.im_eq_complex_im]
      simp only [Complex.mul_im, Complex.zero_im]
      rw [integral_add hri.1 hir.1, hri.2, hir.2]
      split <;> simp
  · apply Complex.ext
    · rw [← RCLike.re_eq_complex_re, ← integral_re hzc, RCLike.re_eq_complex_re]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
      rw [integral_add hrr.1 hii.1, hrr.2, hii.2]
      split <;> simp [one_add_one_eq_two]
    · rw [← RCLike.im_eq_complex_im, ← integral_im hzc, RCLike.im_eq_complex_im]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg, neg_add_eq_sub]
      rw [integral_sub hir.1 hri.1, hir.2, hri.2]
      split <;> simp

/-- Complex Wick formula in an orthonormal coordinate system.
A matching contributes precisely when all coordinates match,
including repeated coordinates on either side. -/
theorem gaussian_wick {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (p : A → I) (q : B → I) :
    (∫ x : V, (∏ a, x (p a)) * ∏ b, star (x (q b)) ∂γ) =
      (2 : ℂ) ^ Fintype.card A * ∑ e : A ≃ B, ∏ a, if p a = q (e a) then (1 : ℂ) else 0 := by
  let L (i : I) : V →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
  have mean (i : I) : (∫ z : V, z i ∂γ) = 0 := by
    change (∫ z, L i z ∂γ) = 0
    rw [(L i).integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  have heval (i : I) (z : V) : L i z = z i := rfl
  have hpair (i j : I) : (∫ z, (L i z - ∫ t, L i t ∂γ) * (L j z - ∫ t, L j t ∂γ) ∂γ) = 0 := by
    simp only [mean, sub_zero, heval]
    exact (coordinate_pair i j).1
  have hw := IsGaussian.integral_prod_sub_mul_prod_conj_sub_eq_sum_equiv γ
    (fun a => L (p a)) (fun b => L (q b))
    (fun a a' _ => hpair _ _) (fun b b' _ => hpair _ _)
  simp only [mean, sub_zero, heval, fun i j => (coordinate_pair i j).2,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Finset.mul_sum] at hw
  exact hw

end UMTC
