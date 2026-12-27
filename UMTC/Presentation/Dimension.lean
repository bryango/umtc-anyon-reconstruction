module

public import UMTC.Presentation.Category
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniqueness of the positive quantum dimensions

Compare two positive dimension functions at a simple object maximizing
their ratio. The fusion equations then bound the ratio at every simple
object by one.
-/

public section

namespace UMTC.Category

theorem tensor_dim_real (C : Category) (a b : C.Label) :
    (∑ c, (C.mult (a, b, c) : ℝ) * C.dim c) = C.dim a * C.dim b := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Data.d]
    using C.coherent.ribbon.tensor_dim a b

variable {C B : Category}

private theorem dim_le_of_mult (e : C.Label ≃ B.Label)
    (hm : ∀ a b c, C.mult (a, b, c) = B.mult (e a, e b, e c)) (a : C.Label) :
    C.dim a ≤ B.dim (e a) := by
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ
    (fun z => C.dim z / B.dim (e z)) ⟨C.unit, Finset.mem_univ _⟩
  refine le_of_mul_le_mul_right ?_ (mul_pos (C.dim_pos y) (B.dim_pos (e y)))
  calc
    _ = ∑ z, (C.mult (a, y, z) : ℝ) * (C.dim z * B.dim (e y)) := by
      rw [← mul_assoc, ← C.tensor_dim_real, Finset.sum_mul]
      simp only [mul_assoc]
    _ ≤ ∑ z, (C.mult (a, y, z) : ℝ) * (C.dim y * B.dim (e z)) := by
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (div_le_div_iff₀ (B.dim_pos (e z)) (B.dim_pos (e y))).mp (hy z hz)
    _ = (∑ t, (B.mult (e a, e y, t) : ℝ) * B.dim t) * C.dim y := by
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv e _ _ fun z => ?_
      rw [hm, mul_assoc, mul_comm (C.dim y)]
    _ = B.dim (e a) * (C.dim y * B.dim (e y)) := by
      rw [B.tensor_dim_real, mul_assoc, mul_comm (C.dim y)]

/-- A relabeling preserving the fusion multiplicities preserves positive dimensions. -/
theorem dim_of_mult (e : C.Label ≃ B.Label)
    (hm : ∀ a b c, C.mult (a, b, c) = B.mult (e a, e b, e c)) (a : C.Label) :
    C.dim a = B.dim (e a) := by
  apply le_antisymm (dim_le_of_mult e hm a)
  have hinv (i j k : B.Label) :
      B.mult (i, j, k) = C.mult (e.symm i, e.symm j, e.symm k) := by
    simp only [hm, e.apply_symm_apply]
  simpa only [e.symm_apply_apply] using dim_le_of_mult e.symm hinv (e a)

end UMTC.Category
