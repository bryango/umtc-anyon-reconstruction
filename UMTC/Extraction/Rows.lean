module

public import UMTC.Extraction.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summation against a natural tensorator

For fixed external summands the row and column actions of the tensorator
sum only over the internal fusion basis.
-/

public section

open scoped Classical

namespace UMTC.Model.VertexChange

variable {C B : UMTC.Category} {A : Comparison C B} (V : VertexChange A) {X Y : Obj C}

private theorem sum_pin {A D I : Type} [Fintype A] [Fintype D] [Fintype I]
    (a : A) (d : D) (f : I → ℂ) (g : A → D → I → ℂ) :
    (∑ x, ∑ y, ∑ i, (if a = x ∧ d = y then f i else 0) * g x y i) =
      ∑ i, f i * g a d i := by
  simp only [ite_and, ite_mul, zero_mul, ← Finset.ite_sum_zero, Fintype.sum_ite_eq]

private theorem sum_pin' {A D I : Type} [Fintype A] [Fintype D] [Fintype I]
    (a : A) (d : D) (f : I → ℂ) (g : A → D → I → ℂ) :
    (∑ x, ∑ y, ∑ i, g x y i * (if x = a ∧ y = d then f i else 0)) =
      ∑ i, g a d i * f i := by
  simp only [ite_and, mul_ite, mul_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq']

/-- Evaluating a sum against a row fixes the two external summands. -/
theorem tensorator_row (p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y))
    (g : X.ι → Y.ι → C.Index → ℂ) :
    (∑ q : Pair X Y, entry (A.J X Y) p q * g q.x q.y q.i) =
      ∑ i, V.U p.i i * g p.x p.y i := by
  simp only [V.entry_J]
  let k := fun (x : X.ι) (y : Y.ι) (i : C.Index) =>
    (if p.x = x ∧ p.y = y then V.U p.i i else 0) * g x y i
  change (∑ q : Pair X Y, k q.x q.y q.i) = _
  rw [pair_sum k]
  · exact sum_pin (A := X.ι) (D := Y.ι) p.x p.y (V.U p.i) g
  · intro x y i hi
    have h := left_ne_zero_of_mul hi
    change (if p.x = x ∧ p.y = y then V.U p.i i else 0) ≠ 0 at h
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      have h' := V.respects _ _ h
      exact ⟨A.label.injective ((congrArg Prod.fst h').symm.trans p.left),
        A.label.injective ((congrArg (fun t => t.2.1) h').symm.trans p.right)⟩
    · contradiction

/-- Evaluating a sum against a column fixes the two external summands. -/
theorem tensorator_col (q : Pair X Y)
    (g : X.ι → Y.ι → B.Index → ℂ) :
    (∑ p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y),
      g p.x p.y p.i * entry (A.J X Y) p q) =
      ∑ i, g q.x q.y i * V.U i q.i := by
  simp only [V.entry_J]
  let k := fun (x : X.ι) (y : Y.ι) (i : B.Index) =>
    g x y i * (if x = q.x ∧ y = q.y then V.U i q.i else 0)
  change (∑ p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y), k p.x p.y p.i) = _
  rw [pair_sum (X := (regrade A.label).obj X) (Y := (regrade A.label).obj Y) k]
  · exact sum_pin' q.x q.y (fun i => V.U i q.i) g
  · intro x y i hi
    have h := right_ne_zero_of_mul hi
    change (if x = q.x ∧ y = q.y then V.U i q.i else 0) ≠ 0 at h
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      rw [V.respects _ _ h]
      exact ⟨congrArg A.label q.left, congrArg A.label q.right⟩
    · contradiction

end UMTC.Model.VertexChange
