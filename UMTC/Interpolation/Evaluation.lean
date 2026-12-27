module

public import UMTC.Interpolation.Basis
public import UMTC.Interpolation.Indicator
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Recovering an evaluation from short mixed moments

On the fiber through a given sample, every observable has the same value.
Averaging against the normalized indicator of this fiber therefore recovers
all the observables at once. Expand the indicator in a basis of monomials
to bound both the number of moments and their degree.
-/

public section

namespace UMTC

open scoped Classical

/-- The same lists and coefficients recover every observable at the given sample. -/
theorem short_evaluation {X T : Type} [Fintype X] (p : X → ℝ) (hp : ∀ y, 0 < p y)
    (f : X → T → ℂ) (x : X) :
    ∃ (n : ℕ) (l : Fin n → List T) (c : Fin n → ℂ),
      n ≤ Fintype.card X ∧ (∀ i, (l i).length < Fintype.card X) ∧
      ∀ t : T, f x t = ∑ i, c i * (∑ y : X, (p y : ℂ) * (((l i).map (f y)).prod * f y t)) := by
  let w : ℝ := ∑ y with f y = f x, p y
  have hw : 0 < w := Finset.sum_pos (fun y _ => hp y) ⟨x, by simp⟩
  let e := fun y : X => if f y = f x then (1 : ℂ) else 0
  have hs := Submodule.smul_mem _ (w : ℂ)⁻¹ (fiber_indicator_span f x)
  obtain ⟨n,l,c,hn,hc⟩ := short_linear_combination _ _ hs
  refine ⟨n, fun i => (l i).val, c, hn, fun i => (l i).property, fun t => ?_⟩
  calc
    f x t = (w : ℂ) * ((w : ℂ)⁻¹ * f x t) := by
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw.ne'), one_mul]
    _ = ∑ y : X, (p y : ℂ) * ((((w : ℂ)⁻¹ • e) y) * f y t) := by
      rw [show (w : ℂ) = ∑ y with f y = f x, (p y : ℂ) from Complex.ofReal_sum _ _,
        Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : f y = f x <;> simp [e, hy]
    _ = _ := by
      unfold e
      rw [hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ac_rfl

end UMTC
