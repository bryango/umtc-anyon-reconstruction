module

public import UMTC.Tensor.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Orthogonal columns of the symmetric Hopf matrix

The vacuum column has unit norm and no zero entries. By symmetry,
the diagonal matrix of squared column norms commutes with the Hopf
matrix. Its vacuum row forces all the squared norms to be one.
-/

public section

namespace UMTC.Foundation

variable {I : Type} [Fintype I]

/-- Equality of characters would identify two rescaled columns.
Injectivity of the matrix therefore separates their labels. -/
theorem characters_separate (S : I → I → ℂ) (o : I) (hn : ∀ x, S o x ≠ 0)
    (hinj : Function.Injective (Matrix.of S).mulVec) (x y : I)
    (h : ∀ i, S i x / S o x = S i y / S o y) : x = y := by
  classical
  have he : (Pi.single x (S o x)⁻¹ : I → ℂ) = Pi.single y (S o y)⁻¹ := by
    apply hinj
    rw [Matrix.mulVec_single, Matrix.mulVec_single]
    funext i
    change S i x * (S o x)⁻¹ = S i y * (S o y)⁻¹
    simpa only [div_eq_mul_inv] using h i
  by_contra hxy
  have hx := congrFun he x
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hxy] at hx
  exact inv_ne_zero (hn x) hx

/-- Orthogonality and vacuum normalization imply unitarity. -/
theorem normalized_columns (S : I → I → ℂ) (o : I)
    (hs : ∀ x y, S x y = S y x) (hn : ∀ x, S o x ≠ 0)
    (ho : (∑ s, S s o * star (S s o)) = 1)
    (hortho : ∀ x y, x ≠ y → (∑ s, S s x * star (S s y)) = 0) (x y : I) :
    (∑ s, S s x * star (S s y)) = Tensor.delta x y := by
  classical
  by_cases hxy : x = y
  · subst y
    rw [Tensor.delta, ite_eq_left rfl]
    apply mul_left_cancel₀ (hn x)
    calc
      _ = ∑ t, S o t * (∑ s, S s x * star (S s t)) := by
        symm
        rw [Fintype.sum_eq_single x]
        intro t ht
        rw [hortho x t ht.symm, mul_zero]
      _ = ∑ s, S s x * (∑ t, S t o * star (S t s)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [hs o t, hs s t, mul_left_comm]
      _ = _ := by
        rw [Fintype.sum_eq_single o, ho]
        intro s hs'
        rw [hortho o s hs'.symm, mul_zero]
  · rw [hortho x y hxy, Tensor.delta, ite_eq_right hxy]

/-- Conversely, orthonormal columns make multiplication by the Hopf matrix injective. -/
theorem injective_of_columns (S : I → I → ℂ)
    (hu : ∀ x y, ∑ s, S s x * star (S s y) = Tensor.delta x y) :
    Function.Injective (Matrix.of S).mulVec := by
  classical
  have recover (v : I → ℂ) (y : I) :
      (∑ s, (Matrix.of S).mulVec v s * star (S s y)) = v y := by
    change (∑ s, (∑ x, S s x * v x) * star (S s y)) = v y
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_right_comm (S _ _) (v _), ← Finset.sum_mul, hu,
      Tensor.delta, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  intro v w h
  funext y
  rw [← recover v y, h, recover]

end UMTC.Foundation
