module

public import UMTC.Model.Associator
public import UMTC.Model.Tree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Unitarity of the associator

A row or column of the associator fixes the three external summands.
The only sums left in the product with the adjoint are over the two vertices.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y Z : Obj C}

/-- Apply one row of the associator to a function of the right fusion tree. -/
theorem assocMap_row_sum (p : Pair (tensor X Y) Z) (g : X.ι → Y.ι → Z.ι → C.Index → C.Index → ℂ) :
    (∑ q : Pair X (tensor Y Z), entry (assocMap X Y Z) p q * g q.x q.y.x q.y.y q.y.i q.i) =
      ∑ i, ∑ j, C.f p.x.i p.i i j * g p.x.x p.x.y p.y i j := by
  let k := fun x y z i j =>
    (if p.x.x = x ∧ p.x.y = y ∧ p.y = z then C.f p.x.i p.i i j else 0) * g x y z i j
  change (∑ q : Pair X (tensor Y Z), k q.x q.y.x q.y.y q.y.i q.i) = _
  rw [right_sum k]
  · simp only [k, ite_mul, zero_mul, ite_and, ← Finset.ite_sum_zero, Fintype.sum_ite_eq]
  · intro x y z i j h
    unfold k at h
    have hf := left_ne_zero_of_mul h
    split at hf
    · rename_i he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨ha, hb, hc, _, hl, _⟩ := f_labels (C := C) hf
      exact ⟨hb.symm.trans p.x.right, hc.symm.trans p.right, ha.symm.trans p.x.left, hl⟩
    · contradiction

/-- Apply one column of the associator to a function of the left fusion tree. -/
theorem assocMap_col_sum (q : Pair X (tensor Y Z)) (g : X.ι → Y.ι → Z.ι → C.Index → C.Index → ℂ) :
    (∑ p : Pair (tensor X Y) Z, entry (assocMap X Y Z) p q * g p.x.x p.x.y p.y p.x.i p.i) =
      ∑ i, ∑ j, C.f i j q.y.i q.i * g q.x q.y.x q.y.y i j := by
  let k := fun x y z i j =>
    (if x = q.x ∧ y = q.y.x ∧ z = q.y.y then C.f i j q.y.i q.i else 0) * g x y z i j
  change (∑ p : Pair (tensor X Y) Z, k p.x.x p.x.y p.y p.x.i p.i) = _
  rw [left_sum k]
  · simp only [k, ite_mul, zero_mul, ite_and, ← Finset.ite_sum_zero, Fintype.sum_ite_eq']
  · intro x y z i j h
    unfold k at h
    have hf := left_ne_zero_of_mul h
    split at hf
    · rename_i he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨ha, hb, hc, hj, _, _⟩ := f_labels (C := C) hf
      exact ⟨ha.trans q.left, hb.trans q.y.left, hj, hc.trans q.y.right⟩
    · contradiction

/-- Each tree change on orthogonal sums is unitary. -/
theorem assocMap_unitary (X Y Z : Obj C) : IsUnitary (assocMap X Y Z) := by
  rw [isUnitary_iff]
  constructor
  · apply hom_ext
    intro p q
    rw [entry_comp, entry_id]
    let g := fun x y z i j =>
      star (if q.x.x = x ∧ q.x.y = y ∧ q.y = z then C.f q.x.i q.i i j else 0)
    refine (assocMap_row_sum p g).trans ?_
    have ht : C.leftTree p.x.i p.i := p.left.symm
    simp only [g, apply_ite star, star_zero, mul_ite, mul_zero, ← Finset.ite_sum_zero,
      C.coherent.moves.assoc_rows, ite_eq_left ht, Tensor.delta, Pair.ext_iff]
    grind
  · apply hom_ext
    intro p q
    rw [entry_comp, entry_id]
    let g := fun x y z i j =>
      star (if x = p.x ∧ y = p.y.x ∧ z = p.y.y then C.f i j p.y.i p.i else 0)
    simp_rw [mul_comm (entry (dagger (assocMap X Y Z)) _ _)]
    refine (assocMap_col_sum q g).trans ?_
    have ht : C.rightTree q.y.i q.i := q.right.symm
    simp only [g, apply_ite star, star_zero, mul_ite, mul_zero, ← Finset.ite_sum_zero,
      C.coherent.moves.assoc_cols, ite_eq_left ht, Tensor.delta, Pair.ext_iff]
    grind

end UMTC.Model
