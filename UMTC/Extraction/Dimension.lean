module

public import UMTC.Extraction.Definitions
public import UMTC.Presentation.Dimension
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Dimensions from a natural unitary tensorator

The squared norm of the matrix of a channel counts its dimension,
whether summed first over rows or over columns.
The fusion multiplicities thus agree, and so do the positive quantum dimensions.
-/

public section

namespace UMTC.Model.VertexChange

open scoped Classical

private theorem mult_eq_sum (C : Data) (t : Channel C.Label) :
    (C.mult t : ℂ) = ∑ i, if C.channel i = t then (1 : ℂ) else 0 := by
  rw [Data.mult, Fintype.card_subtype, Finset.sum_boole]

variable {C B : Category} {A : Comparison C B} (V : VertexChange A)

include V

private theorem col_norm (j : C.Index) : ∑ i, V.U i j * star (V.U i j) = 1 := by
  simpa only [Tensor.delta, ite_true] using V.cols j j

private theorem row_norm (i : B.Index) : ∑ j, V.U i j * star (V.U i j) = 1 := by
  simpa only [Tensor.delta, ite_true] using V.rows i i

/-- The two disjoint unions of all fusion bases have the same cardinality. -/
theorem card : Fintype.card C.Index = Fintype.card B.Index := by
  apply Nat.cast_injective (R := ℂ)
  calc
    _ = ∑ j, ∑ i, V.U i j * star (V.U i j) := by
      simp_rw [V.col_norm]
      simp
    _ = ∑ i, ∑ j, V.U i j * star (V.U i j) := Finset.sum_comm
    _ = _ := by
      simp_rw [V.row_norm]
      simp

/-- Restriction to a fixed fusion channel preserves the dimension count. -/
theorem mult (a b c : C.Label) :
    C.mult (a, b, c) = B.mult (A.label a, A.label b, A.label c) := by
  apply Nat.cast_injective (R := ℂ)
  change (C.mult (a, b, c) : ℂ) = B.mult (Channel.map A.label (a, b, c))
  rw [mult_eq_sum, mult_eq_sum]
  calc
    _ = ∑ j, ∑ i, if C.channel j = (a, b, c) then V.U i j * star (V.U i j) else 0 := by
      simp_rw [← Finset.ite_sum_zero, V.col_norm]
    _ = ∑ i, ∑ j, if B.channel i = Channel.map A.label (a, b, c)
          then V.U i j * star (V.U i j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hu : V.U i j = 0
      · simp [hu]
      · have inj : Function.Injective (Channel.map A.label) :=
          (A.label.prodCongr (A.label.prodCongr A.label)).injective
        simp only [V.respects i j hu, inj.eq_iff]
    _ = _ := by simp_rw [← Finset.ite_sum_zero, V.row_norm]

theorem dim (a : C.Label) : C.dim a = B.dim (A.label a) :=
  Category.dim_of_mult A.label V.mult a

end UMTC.Model.VertexChange
