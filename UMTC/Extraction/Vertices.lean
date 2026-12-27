module

public import UMTC.Extraction.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Recovering the action on splitting vertices

Let R be the sum of the simple objects, each taken once.
The tensorator on R and R is a single matrix indexed by all splitting vertices.
Naturality against projections to individual summands determines its action
on every pair of objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C B : UMTC.Category}

namespace Comparison

/-- Fusion vertices are the summands of the tensor square of the generator. -/
def sourceVertices (C : UMTC.Category) :
    C.Index ≃ Pair (generator C) (generator C) where
  toFun i := ⟨(C.channel i).1, (C.channel i).2.1, i, rfl, rfl⟩
  invFun p := p.i
  left_inv _ := rfl
  right_inv p := Pair.ext p.left p.right rfl

variable (A : Comparison C B)

/-- The same correspondence after relabeling. -/
def targetVertices :
    B.Index ≃ Pair ((regrade A.label).obj (generator C)) ((regrade A.label).obj (generator C)) where
  toFun i := ⟨A.label.symm (B.channel i).1, A.label.symm (B.channel i).2.1, i,
    (A.label.apply_symm_apply _).symm, (A.label.apply_symm_apply _).symm⟩
  invFun p := p.i
  left_inv _ := rfl
  right_inv p := Pair.ext (A.label.symm_apply_eq.mpr p.left)
    (A.label.symm_apply_eq.mpr p.right) rfl

/-- The matrix of the tensorator on the sum of all fusion channels. -/
def vertex (i : B.Index) (j : C.Index) : ℂ :=
  entry (A.J (generator C) (generator C)) (A.targetVertices i) (sourceVertices C j)

theorem vertex_rows (i k : B.Index) :
    (∑ j, A.vertex i j * star (A.vertex k j)) = Tensor.delta i k := by
  have h := congrArg (fun f => entry f (A.targetVertices i) (A.targetVertices k))
    ((isUnitary_iff _).mp (A.unitary (generator C) (generator C))).1
  simp only [entry_comp, entry_dagger, entry_id, A.targetVertices.injective.eq_iff] at h
  refine Eq.trans ?_ h
  exact (sourceVertices C).sum_comp (fun q =>
    entry (A.J (generator C) (generator C)) (A.targetVertices i) q *
      star (entry (A.J (generator C) (generator C)) (A.targetVertices k) q))

theorem vertex_cols (j l : C.Index) :
    (∑ i, A.vertex i j * star (A.vertex i l)) = Tensor.delta j l := by
  have h := congrArg (fun f => entry f (sourceVertices C l) (sourceVertices C j))
    ((isUnitary_iff _).mp (A.unitary (generator C) (generator C))).2
  erw [entry_comp, entry_id] at h
  change (∑ p, star (entry (A.J (generator C) (generator C)) p (sourceVertices C l)) *
      entry (A.J (generator C) (generator C)) p (sourceVertices C j)) =
    if sourceVertices C l = sourceVertices C j then 1 else 0 at h
  simp only [(sourceVertices C).injective.eq_iff, mul_comm (star _) _] at h
  rw [Tensor.delta, show (j = l) = (l = j) from propext eq_comm]
  refine Eq.trans ?_ h
  exact A.targetVertices.sum_comp (fun p =>
    entry (A.J (generator C) (generator C)) p (sourceVertices C j) *
      star (entry (A.J (generator C) (generator C)) p (sourceVertices C l)))

variable {X Y : Obj C}

/-- Project onto one summand and include it in the generator. -/
private def pick (X : Obj C) (x : X.ι) : X ⟶ generator C :=
  mkHom (fun z a => if z = x ∧ X.grade z = a then 1 else 0)
    (fun _ _ h => by
      split at h
      · rename_i he
        exact he.2
      · contradiction)

private theorem pick_col (q r : Pair X Y) :
    entry (tensorMap (pick X q.x) (pick Y q.y)) r (sourceVertices C q.i) =
      if r = q then 1 else 0 := by
  rw [entry_tensorMap]
  change (if r.i = q.i then
    (if r.x = q.x ∧ X.grade r.x = (C.channel q.i).1 then 1 else 0) *
    (if r.y = q.y ∧ Y.grade r.y = (C.channel q.i).2.1 then 1 else 0) else 0) = _
  rw [q.left, q.right, Pair.ext_iff]
  grind

private theorem pick_row
    (p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y))
    (q : Pair X Y) (i : B.Index) :
    entry (tensorMap ((regrade A.label).map (pick X q.x))
        ((regrade A.label).map (pick Y q.y))) p (A.targetVertices i) =
      if p.i = i then if p.x = q.x ∧ p.y = q.y then 1 else 0 else 0 := by
  rw [entry_tensorMap]
  change (if p.i = i then
    (if p.x = q.x ∧ X.grade p.x = A.label.symm (B.channel i).1 then 1 else 0) *
    (if p.y = q.y ∧ Y.grade p.y = A.label.symm (B.channel i).2.1 then 1 else 0) else 0) = _
  by_cases h : p.i = i
  · subst i
    have hl : A.label.symm (B.channel p.i).1 = X.grade p.x := A.label.symm_apply_eq.mpr p.left
    have hr : A.label.symm (B.channel p.i).2.1 = Y.grade p.y := A.label.symm_apply_eq.mpr p.right
    simp only [ite_true, hl, hr,
      and_true, ite_and, ite_mul, one_mul, zero_mul]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Naturality with the two projections identifies every matrix element. -/
theorem vertex_entry
    (p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y)) (q : Pair X Y) :
    entry (A.J X Y) p q = if p.x = q.x ∧ p.y = q.y then A.vertex p.i q.i else 0 := by
  have h := congrArg (fun f => entry f p (sourceVertices C q.i))
    (A.natural (pick X q.x) (pick Y q.y))
  erw [entry_comp, entry_comp, ← A.targetVertices.sum_comp] at h
  change _ = ∑ r : Pair X Y, entry (A.J X Y) p r *
    entry (tensorMap (pick X q.x) (pick Y q.y)) r (sourceVertices C q.i) at h
  simp only [A.pick_row p q, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq,
    pick_col, mul_ite, mul_one, mul_zero] at h
  exact (Fintype.sum_ite_eq' q (fun r => entry (A.J X Y) p r)).symm.trans h.symm

/-- The output grade follows from the grading on arrows.
The two input grades follow from naturality. -/
theorem vertex_respects (i : B.Index) (j : C.Index) (h : A.vertex i j ≠ 0) :
    B.channel i = Channel.map A.label (C.channel j) := by
  have hout : (B.channel i).2.2 = A.label (C.channel j).2.2 :=
    support (f := A.J (generator C) (generator C)) (x := A.targetVertices i)
      (y := sourceVertices C j) h
  have he := A.vertex_entry (X := generator C) (Y := generator C)
    (A.targetVertices i) (sourceVertices C j)
  split at he
  · rename_i hh
    exact Prod.ext (A.label.symm_apply_eq.mp hh.1)
      (Prod.ext (A.label.symm_apply_eq.mp hh.2) hout)
  · exact (h he).elim

/-- The change of fusion bases determined by the natural unitary tensorator. -/
def vertices : VertexChange A where
  U := A.vertex
  respects := A.vertex_respects
  rows := A.vertex_rows
  cols := A.vertex_cols
  entry_J := A.vertex_entry

end Comparison
end UMTC.Model
