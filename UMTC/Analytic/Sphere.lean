module

public import UMTC.Analytic.Radial
import UMTC.Analytic.Gaussian

/-!
# Pairings on the unit sphere

At fixed bidegree, the passage from Gaussian coordinates to the unit sphere
multiplies the sum of pairings by a single scalar independent of the coordinates.
-/

public section

open MeasureTheory

namespace UMTC

/-- Spherical Wick formula with a common coefficient for all choices of indices. -/
theorem sphere_wick (I A B : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    ∃ c : ℂ, ∀ (p : A → I) (q : B → I),
      (∫ x : Metric.sphere (0 : EuclideanSpace ℂ I) 1,
        (∏ a, x.val (p a)) * ∏ b, star (x.val (q b))
          ∂(volume : Measure (EuclideanSpace ℂ I)).toSphere) =
      c * ∑ e : A ≃ B, ∏ a, if p a = q (e a) then (1 : ℂ) else 0 := by
  obtain ⟨c, hc⟩ := sphere_moment_of_gaussian (EuclideanSpace ℂ I)
    (Fintype.card A + Fintype.card B)
  refine ⟨c * 2 ^ Fintype.card A, fun p q => ?_⟩
  let f (x : EuclideanSpace ℂ I) := (∏ a, x (p a)) * ∏ b, star (x (q b))
  have hcont : Continuous f := by unfold f; fun_prop
  have hhom (r : ℝ) (_ : 0 < r) (x : EuclideanSpace ℂ I) :
      f (r • x) = (r : ℂ) ^ (Fintype.card A + Fintype.card B) * f x := by
    simp only [f, PiLp.smul_apply, Complex.real_smul, Complex.star_def, map_mul,
      Complex.conj_ofReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_add]
    ac_rfl
  refine (hc f hcont hhom).trans ?_
  unfold f
  rw [gaussian_wick p q, mul_assoc]

end UMTC
