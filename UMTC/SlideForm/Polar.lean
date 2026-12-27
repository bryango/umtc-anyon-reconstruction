module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic.Linarith

/-!
# Integer congruence from the real linking forms

Polarization recovers each matrix entry from the quadratic form on
real charges. In particular, a change of charges with integer coefficients
induces the same congruence over the integers.
-/

public section

namespace UMTC.SlideForm

open Matrix

variable {I J : Type} [Fintype I] [Fintype J]

private theorem polar {M N : Matrix I I ℝ} (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x : I → ℝ, x ⬝ᵥ M *ᵥ x = x ⬝ᵥ N *ᵥ x) : M = N := by
  classical
  have bilinear (x y : I → ℝ) : x ⬝ᵥ M *ᵥ y = x ⬝ᵥ N *ᵥ y := by
    have hs := h (x + y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h x, h y,
      hM.dotProduct_mulVec_comm (x := y) (y := x),
      hN.dotProduct_mulVec_comm (x := y) (y := x)] at hs
    linarith only [hs]
  ext i j
  simpa only [mulVec_single_one, single_dotProduct, one_mul, col_apply] using
    bilinear (Pi.single i 1) (Pi.single j 1)

private theorem form_sum (M : Matrix I I ℤ) (x : I → ℝ) :
    x ⬝ᵥ M.map Int.cast *ᵥ x = ∑ i, ∑ j, (M i j : ℝ) * x i * x j := by
  rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
  simp only [map_apply, mul_comm (x _) (_ : ℝ)]

/-- An integral change of real charges acts by congruence on the linking matrix. -/
theorem congruence (M : Matrix I I ℤ) (N : Matrix J J ℤ) (P : Matrix I J ℤ)
    (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x : J → ℝ, (∑ i, ∑ j, (N i j : ℝ) * x i * x j) =
      ∑ i, ∑ j, (M i j : ℝ) * ((P.map Int.cast).mulVec x) i * ((P.map Int.cast).mulVec x) j) :
    N = Pᵀ * M * P := by
  have hs : (Pᵀ * M * P).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]
  apply Matrix.map_injective (Int.cast_injective (α := ℝ))
  apply polar (hN.map _) (hs.map _)
  intro x
  rw [map_mul_intCast, map_mul_intCast, transpose_map, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec, form_sum, dotProduct_mulVec, vecMul_transpose, form_sum]
  exact h x

end UMTC.SlideForm
