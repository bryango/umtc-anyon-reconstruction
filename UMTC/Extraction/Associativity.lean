module

public import UMTC.Extraction.Definitions
import UMTC.Extraction.Rows
import UMTC.Model.AssocUnitary
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Associativity in fusion coordinates

On three simple objects the external summands are unique.
Evaluating the tensorator diagram on two fusion paths therefore gives
the intertwining identity for the associator. Each side vanishes when
the paths fail to share three external labels.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model.VertexChange

variable {C B : UMTC.Category} {A : Comparison C B} (V : VertexChange A)

section

variable {X Y Z : Obj C} [Subsingleton X.ι] [Subsingleton Y.ι] [Subsingleton Z.ι]

private theorem vertex
    (p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y)) (q : Pair X Y) :
    entry (A.J X Y) p q = V.U p.i q.i :=
  (V.entry_J p q).trans (ite_eq_left ⟨@Subsingleton.elim X.ι _ p.x q.x,
    @Subsingleton.elim Y.ι _ p.y q.y⟩)

private theorem spectator (x : ((regrade A.label).obj X).ι) (y : X.ι) :
    entry (𝟙 ((regrade A.label).obj X)) x y = 1 :=
  (entry_id _ x y).trans (ite_eq_left (@Subsingleton.elim X.ι _ x y))

private theorem left_entry
    (p : Pair (tensor ((regrade A.label).obj X) ((regrade A.label).obj Y))
      ((regrade A.label).obj Z)) (q : Pair (tensor X Y) Z) :
    entry (tensorMap (A.J X Y) (𝟙 ((regrade A.label).obj Z)) ≫
      A.J (tensor X Y) Z) p q = V.U p.x.i q.x.i * V.U p.i q.i := by
  let g := fun (u : Pair X Y) (z : Z.ι) (j : B.Index) =>
    if p.i = j then entry (A.J X Y) p.x u * entry (𝟙 ((regrade A.label).obj Z)) p.y z else 0
  refine (V.tensorator_col q g).trans ?_
  simp only [g, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact congrArg (· * V.U p.i q.i) ((congrArg₂ (· * ·) (V.vertex p.x q.x)
    (spectator (A := A) (X := Z) p.y q.y)).trans (mul_one _))

private theorem right_entry
    (p : Pair ((regrade A.label).obj X)
      (tensor ((regrade A.label).obj Y) ((regrade A.label).obj Z)))
    (q : Pair X (tensor Y Z)) :
    entry (tensorMap (𝟙 ((regrade A.label).obj X)) (A.J Y Z) ≫
      A.J X (tensor Y Z)) p q = V.U p.y.i q.y.i * V.U p.i q.i := by
  let g := fun (x : X.ι) (u : Pair Y Z) (j : B.Index) =>
    if p.i = j then entry (𝟙 ((regrade A.label).obj X)) p.x x * entry (A.J Y Z) p.y u else 0
  refine (V.tensorator_col q g).trans ?_
  simp only [g, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact congrArg (· * V.U p.i q.i) ((congrArg₂ (· * ·)
    (spectator (A := A) (X := X) p.x q.x) (V.vertex p.y q.y)).trans (one_mul _))

private theorem on_paths
    (p : Pair (tensor ((regrade A.label).obj X) ((regrade A.label).obj Y))
      ((regrade A.label).obj Z))
    (q : Pair X (tensor Y Z)) :
    (∑ a, ∑ b, V.U p.x.i a * V.U p.i b * C.f a b q.y.i q.i) =
      ∑ a, ∑ b, B.f p.x.i p.i a b * (V.U a q.y.i * V.U b q.i) := by
  have h := A.assoc X Y Z
  rw [← CategoryTheory.Category.assoc] at h
  have he := congrArg (fun f => entry f p q) h
  erw [entry_comp, entry_comp] at he
  let L := fun (_ : X.ι) (_ : Y.ι) (_ : Z.ι) (a b : C.Index) => V.U p.x.i a * V.U p.i b
  let R := fun (_ : X.ι) (_ : Y.ι) (_ : Z.ι) (a b : B.Index) => V.U a q.y.i * V.U b q.i
  refine Eq.trans ?_ ((assocMap_col_sum q L).symm.trans ?_)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine Eq.trans ?_ (he.trans (Eq.trans ?_ (assocMap_row_sum p R)))
  · refine Finset.sum_congr rfl fun u _ => ?_
    exact (mul_comm _ _).trans (congrArg₂ (· * ·) (V.left_entry p u).symm
      (entry_regrade A.label (assocMap X Y Z) u q).symm)
  · exact Finset.sum_congr rfl fun u _ =>
      congrArg (entry (assocMap _ _ _) p u * ·) (V.right_entry u q)

end

private def Compatible (A : Comparison C B) (i j : B.Index) (k l : C.Index) : Prop :=
  (B.channel i).1 = A.label (C.channel l).1 ∧
  (B.channel i).2.1 = A.label (C.channel k).1 ∧
  (B.channel j).2.1 = A.label (C.channel k).2.1 ∧
  (B.channel j).1 = (B.channel i).2.2 ∧
  (C.channel l).2.1 = (C.channel k).2.2

/-- The two-vertex change of basis intertwines the associators on all channels. -/
theorem assoc_entries (i j : B.Index) (k l : C.Index) :
    (∑ a, ∑ b, V.U i a * V.U j b * C.f a b k l) =
      ∑ a, ∑ b, B.f i j a b * (V.U a k * V.U b l) := by
  by_cases h : Compatible A i j k l
  · obtain ⟨hx, hy, hz, hleft, hright⟩ := h
    let simpleSubsingleton (a : C.Label) : Subsingleton (simple C a).ι :=
      inferInstanceAs (Subsingleton Unit)
    exact V.on_paths (X := simple C (C.channel l).1)
      (Y := simple C (C.channel k).1) (Z := simple C (C.channel k).2.1)
      ⟨⟨(), (), i, hx, hy⟩, (), j, hleft, hz⟩
      ⟨(), ⟨(), (), k, rfl, rfl⟩, l, rfl, hright⟩
  refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_).trans
    (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_).symm
  · by_contra ht
    obtain ⟨hx, hy, hz, hleft, hright, _⟩ := f_labels (C := C) (right_ne_zero_of_mul ht)
    have hu := left_ne_zero_of_mul ht
    apply h
    unfold Compatible
    rw [V.respects i a (left_ne_zero_of_mul hu), V.respects j b (right_ne_zero_of_mul hu)]
    exact ⟨congrArg A.label hx, congrArg A.label hy, congrArg A.label hz,
      congrArg A.label hleft, hright⟩
  · by_contra ht
    obtain ⟨hx, hy, hz, hleft, hright, _⟩ := f_labels (C := B) (left_ne_zero_of_mul ht)
    have hu := right_ne_zero_of_mul ht
    rw [V.respects a k (left_ne_zero_of_mul hu)] at hy hz hright
    rw [V.respects b l (right_ne_zero_of_mul hu)] at hx hright
    exact h ⟨hx, hy, hz, hleft, A.label.injective hright⟩

end UMTC.Model.VertexChange
