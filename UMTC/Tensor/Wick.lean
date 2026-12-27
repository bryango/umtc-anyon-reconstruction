module

public import UMTC.Tensor.Basic
public import UMTC.Analytic.Sphere
import UMTC.Tensor.Expansion

/-!
# Spherical moments of mixed tensors

The two matrix indices in a Wick pairing play different roles.
The row indices yield Kronecker deltas on the prescribed external labels,
while the column indices contract a copy of the network.
-/

public section

open MeasureTheory
open scoped Classical

namespace UMTC.Signature

private theorem pair_delta {I : Type} (a b i j : I) :
    (if (a, i) = (b, j) then (1 : ℂ) else 0) = Tensor.delta a b * Tensor.delta i j := by
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [Tensor.delta, hab, hij]

private theorem integral_monomials {I A B : Type} [Fintype I] [Nonempty I] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (a : A → I) (b : B → I) :
    ∃ c : ℂ, ∀ F : (A → I) → (B → I) → ℂ,
      (∫ z : Metric.sphere (0 : EuclideanSpace ℂ (I × I)) 1,
        ∑ i : A → I, ∑ j : B → I, F i j *
          (∏ u, z.val (a u, i u)) * ∏ v, star (z.val (b v, j v))
        ∂(volume : Measure (EuclideanSpace ℂ (I × I))).toSphere) =
      c * ∑ e : A ≃ B, (∏ u, Tensor.delta (a u) (b (e u))) *
        ∑ i : A → I, ∑ j : B → I, F i j * ∏ u, Tensor.delta (i u) (j (e u)) := by
  obtain ⟨c, hc⟩ := sphere_wick (I × I) A B
  refine ⟨c, fun F => ?_⟩
  have hint (i : A → I) (j : B → I) :
      Integrable (fun z : Metric.sphere (0 : EuclideanSpace ℂ (I × I)) 1 =>
        F i j * (∏ u, z.val (a u, i u)) * ∏ v, star (z.val (b v, j v)))
        (volume : Measure (EuclideanSpace ℂ (I × I))).toSphere := by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j)]
  simp_rw [mul_assoc, integral_const_mul, hc, pair_delta, Finset.prod_mul_distrib, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  ac_rfl

/-- Equality of all wirings of a word gives the corresponding moment
of arbitrary entries after a common random change of coordinates. -/
theorem integral_coeff_eq {T I K : Type} [Fintype I] [Nonempty I] [Fintype K]
    (s : Signature T) (x y : s.Family I) (w : K → T)
    (a : s.Plus w → I) (b : s.Minus w → I)
    (h : ∀ e : s.Plus w ≃ s.Minus w, s.contract x w e = s.contract y w e) :
    (∫ z : Metric.sphere (0 : EuclideanSpace ℂ (I × I)) 1,
      s.coeff (fun t => Tensor.move (fun i j => z.val (i, j)) (x t)) w a b
      ∂(volume : Measure (EuclideanSpace ℂ (I × I))).toSphere) =
    ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (I × I)) 1,
      s.coeff (fun t => Tensor.move (fun i j => z.val (i, j)) (y t)) w a b
      ∂(volume : Measure (EuclideanSpace ℂ (I × I))).toSphere := by
  obtain ⟨c, hc⟩ := integral_monomials a b
  simp_rw [s.expand]
  refine (hc (s.coeff x w)).trans (Eq.trans ?_ (hc (s.coeff y w)).symm)
  refine congrArg (c * ·) (Finset.sum_congr rfl fun e _ => ?_)
  exact congrArg (_ * ·) (h e)

end UMTC.Signature
