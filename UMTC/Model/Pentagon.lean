module

public import UMTC.Model.AssocUnitary
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The pentagon on arbitrary sums of simple objects

In a matrix entry the two routes keep all four external summands fixed.
They differ in the order in which the three internal vertices are recoupled.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {W X Y Z T : Obj C}

theorem tensorMap_id_row (f : X ⟶ T) (p : Pair X Y) (g : T.ι → Y.ι → C.Index → ℂ) :
    (∑ q : Pair T Y, entry (tensorMap f (𝟙 Y)) p q * g q.x q.y q.i) =
      ∑ x, entry f p.x x * g x p.y p.i := by
  let k := fun x y i =>
    (if p.i = i then entry f p.x x * (if p.y = y then 1 else 0) else 0) * g x y i
  simp only [entry_tensorMap, entry_id]
  change (∑ q : Pair T Y, k q.x q.y q.i) = _
  rw [pair_sum k]
  · simp only [k, ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
  · intro x y i hi
    have h := left_ne_zero_of_mul hi
    split at h
    · rename_i he
      have hy := right_ne_zero_of_mul h
      split at hy
      · rename_i hy'
        subst i y
        exact ⟨p.left.trans (support (left_ne_zero_of_mul h)), p.right⟩
      · contradiction
    · contradiction

private theorem short_route (p : Pair (tensor (tensor W X) Y) Z)
    (q : Pair W (tensor X (tensor Y Z))) :
    entry (assocMap (tensor W X) Y Z ≫ assocMap W X (tensor Y Z)) p q =
      if p.x.x.x = q.x ∧ p.x.x.y = q.y.x ∧ p.x.y = q.y.y.x ∧ p.y = q.y.y.y then
        ∑ u, C.f p.x.i p.i q.y.y.i u * C.f p.x.x.i u q.y.i q.i
      else 0 := by
  let g := fun (a : Pair W X) y z i j =>
    if a.x = q.x ∧ a.y = q.y.x ∧ y = q.y.y.x ∧ z = q.y.y.y ∧ i = q.y.y.i then
      C.f a.i j q.y.i q.i else 0
  have he (r : Pair (tensor W X) (tensor Y Z)) :
      entry (assocMap W X (tensor Y Z)) r q = g r.x r.y.x r.y.y r.y.i r.i := by
    simp only [entry_assocMap, g, Pair.ext_iff]
  rw [entry_comp]
  simp only [he]
  rw [assocMap_row_sum p g]
  simp only [g, ite_and, mul_ite, mul_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq']

private theorem last_moves (p : Pair (tensor W (tensor X Y)) Z)
    (q : Pair W (tensor X (tensor Y Z))) :
    entry (assocMap W (tensor X Y) Z ≫ tensorMap (𝟙 W) (assocMap X Y Z)) p q =
      if p.x.x = q.x ∧ p.x.y.x = q.y.x ∧ p.x.y.y = q.y.y.x ∧ p.y = q.y.y.y then
        ∑ v, C.f p.x.i p.i v q.i * C.f p.x.y.i v q.y.y.i q.y.i
      else 0 := by
  let g := fun (w : W.ι) (a : Pair X Y) z i j =>
    if j = q.i then (if w = q.x then (1 : ℂ) else 0) *
      (if a.x = q.y.x ∧ a.y = q.y.y.x ∧ z = q.y.y.y then C.f a.i i q.y.y.i q.y.i else 0)
    else 0
  rw [entry_comp]
  simp only [entry_tensorMap, entry_id, entry_assocMap X Y Z]
  change (∑ r : Pair W (tensor (tensor X Y) Z),
    entry (assocMap W (tensor X Y) Z) p r * g r.x r.y.x r.y.y r.y.i r.i) = _
  rw [assocMap_row_sum]
  simp only [g, ite_and, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq', ← Finset.ite_sum_zero]
  by_cases h : p.x.x = q.x <;> simp [h]

/-- The pentagon identity on four finite direct sums. -/
theorem pentagon (W X Y Z : Obj C) :
    tensorMap (assocMap W X Y) (𝟙 Z) ≫
      assocMap W (tensor X Y) Z ≫ tensorMap (𝟙 W) (assocMap X Y Z) =
      assocMap (tensor W X) Y Z ≫ assocMap W X (tensor Y Z) := by
  apply hom_ext
  intro p q
  rw [short_route, entry_comp]
  simp only [last_moves]
  let g := fun w x y z i j k =>
    if w = q.x ∧ x = q.y.x ∧ y = q.y.y.x ∧ z = q.y.y.y then
      ∑ v, C.f j k v q.i * C.f i v q.y.y.i q.y.i else 0
  let h := fun (a : Pair W (tensor X Y)) z k => g a.x a.y.x a.y.y z a.y.i a.i k
  change (∑ r : Pair (tensor W (tensor X Y)) Z,
    entry (tensorMap (assocMap W X Y) (𝟙 Z)) p r * h r.x r.y r.i) = _
  rw [tensorMap_id_row]
  change (∑ r : Pair W (tensor X Y),
    entry (assocMap W X Y) p.x r * (fun w x y i j => g w x y p.y i j p.i)
      r.x r.y.x r.y.y r.y.i r.i) = _
  rw [assocMap_row_sum p.x (fun w x y i j => g w x y p.y i j p.i)]
  simp only [g, mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.mul_sum, ← mul_assoc,
    C.coherent.pentagon p.x.x.i p.x.i p.i q.y.y.i q.y.i q.i]

end UMTC.Model
