module

public import UMTC.Extraction.Rows
import UMTC.Model.Braid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reading the R-matrix equation

On two simple factors the braided functor square intertwines the two R-matrices.
Outside these channels, the support of the change of basis and of the braiding
forces both sides to vanish.
-/

public section

open scoped Classical

namespace UMTC.Model.VertexChange

variable {C B : UMTC.Category} {A : Comparison C B} (V : VertexChange A)

/-- Evaluate the braided functor square between summands with exchanged inputs. -/
private theorem braid_summands {X Y : Obj C}
    (p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y)) (q : Pair Y X)
    (hx : p.x = q.y) (hy : p.y = q.x) :
    (∑ a, V.U p.i a * C.r a q.i) = ∑ b, B.r p.i b * V.U b q.i := by
  have h := congrArg (fun f => entry f p q) (A.braid X Y)
  erw [entry_comp, entry_comp] at h
  erw [V.tensorator_row (X := X) (Y := Y) p
      (fun x y i => if x = q.y ∧ y = q.x then C.r i q.i else 0),
    V.tensorator_col (X := Y) (Y := X) q
      (fun y x i => if p.x = x ∧ p.y = y then B.r p.i i else 0)] at h
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero] at h
  split_ifs at h with ht ht
  · exact h
  all_goals exact (ht ⟨hx, hy⟩).elim

/-- The extracted matrix intertwines the braidings on the full splitting spaces. -/
theorem braid_entries (i : B.Index) (k : C.Index) :
    (∑ a, V.U i a * C.r a k) = ∑ b, B.r i b * V.U b k := by
  by_cases h : (B.channel i).1 = A.label (C.channel k).2.1 ∧
      (B.channel i).2.1 = A.label (C.channel k).1
  · let X := simple C (C.channel k).2.1
    let Y := simple C (C.channel k).1
    let p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y) :=
      ⟨(), (), i, h.1, h.2⟩
    let q : Pair Y X := ⟨(), (), k, rfl, rfl⟩
    exact V.braid_summands p q rfl rfl
  · trans 0
    · refine Finset.sum_eq_zero fun a _ => ?_
      by_contra hn
      obtain ⟨x, y, z, ha, hk⟩ := C.r_support (right_ne_zero_of_mul hn)
      apply h
      rw [V.respects i a (left_ne_zero_of_mul hn), ha, hk]
      exact ⟨rfl, rfl⟩
    · symm
      refine Finset.sum_eq_zero fun b _ => ?_
      by_contra hn
      obtain ⟨x, y, z, hi, hb⟩ := B.r_support (left_ne_zero_of_mul hn)
      have e := V.respects b k (right_ne_zero_of_mul hn)
      rw [hb] at e
      apply h
      rw [hi]
      exact ⟨congrArg (fun t => t.2.1) e, congrArg Prod.fst e⟩

end UMTC.Model.VertexChange
