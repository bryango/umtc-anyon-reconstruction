module

public import UMTC.Model.Unit
public import UMTC.Model.Associator

/-!
# The triangle on finite orthogonal sums
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

theorem triangle (X Y : Obj C) :
    assocMap X (unitObj C) Y ≫ tensorMap (𝟙 X) (leftMap Y) =
      tensorMap (rightMap X) (𝟙 Y) := by
  apply hom_ext
  intro p q
  let u : Pair X (tensor (unitObj C) Y) :=
    ⟨q.x, (leftEquiv Y).symm q.y, q.i, q.left, by
      rw [q.right, Pair.grade]
      change _ = (C.channel (C.duality.left (Y.grade q.y))).2.2
      rw [C.coherent.left]⟩
  have hl : (C.channel p.i).1 = X.grade p.x.x := by
    rw [p.left, Pair.grade, p.x.i_right, C.coherent.right]
  rw [entry_comp, Finset.sum_eq_single u]
  · have ht := C.coherent.triangle _ _ _ q.i hl p.right
    have hu : entry (tensorMap (𝟙 X) (leftMap Y)) u q = 1 := by
      rw [entry_tensorMap, entry_id, entry_leftMap]
      change (if q.i = q.i then (if q.x = q.x then (1 : ℂ) else 0) *
        (if q.y = q.y then 1 else 0) else 0) = 1
      simp
    rw [hu, mul_one, entry_assocMap, entry_tensorMap, entry_rightMap, entry_id]
    change (if p.x.x = q.x ∧ p.x.y = () ∧ p.y = q.y then
      C.f p.x.i p.i (C.duality.left (Y.grade q.y)) q.i else 0) = _
    have hone : p.x.y = () := Subsingleton.elim _ _
    by_cases hy : p.y = q.y
    · rw [p.x.i_right, ← hy, ht]
      by_cases hx : p.x.x = q.x
      · rw [ite_eq_left ⟨hx, hone, rfl⟩, ite_eq_left hx, ite_eq_left rfl, one_mul]
        rfl
      · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx]
        simp
    · simp [hy]
  · intro v _ hne
    have h : entry (tensorMap (𝟙 X) (leftMap Y)) v q = 0 := by
      rw [entry_tensorMap, entry_id, entry_leftMap]
      split_ifs with hi hx hy
      · exact (hne (Pair.ext hx ((leftEquiv Y).injective hy) hi)).elim
      all_goals simp
    rw [h, mul_zero]
  · simp

end UMTC.Model
