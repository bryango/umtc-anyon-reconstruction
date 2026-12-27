module

public import UMTC.Model.Tensorator
public import UMTC.Model.Associator
import UMTC.Model.Tree
import UMTC.Model.AssocUnitary
import UMTC.Presentation.Intertwiner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Associativity of the tensorator

Each route through the tensorator diagram fixes the three external
summands. On their multiplicity spaces the two paths give the products
of two vertex matrices on the two sides of the associator.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C B : UMTC.Category} (E : C.Equivalence B) {X Y Z : Obj C}

private theorem assoc_entries (i j : B.Index) (k l : C.Index) :
    (∑ a, ∑ b, E.toRibbonEquiv.entry i a * E.toRibbonEquiv.entry j b * C.f a b k l) =
      ∑ a, ∑ b, B.f i j a b * (E.toRibbonEquiv.entry a k * E.toRibbonEquiv.entry b l) := by
  have h := congrArg (fun m => m ![i, j] ![k, l]) E.toRibbonEquiv.assoc_intertwines
  simp only [Matrix.mul_apply, Matrix.of_apply, RibbonEquiv.pathMatrix, Fin.prod_univ_two] at h
  rw [← (finTwoArrowEquiv C.Index).symm.sum_comp, ← (finTwoArrowEquiv B.Index).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

private theorem left_indicator (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (u v : ℂ) :
    (if a ∧ b then u else 0) * (if c then 1 else 0) * v =
      if a ∧ b ∧ c then u * v else 0 := by
  by_cases h : c <;> simp [h]

private theorem right_indicator (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (u v : ℂ) :
    (if a then 1 else 0) * (if b ∧ c then u else 0) * v =
      if a ∧ b ∧ c then u * v else 0 := by
  simp only [ite_and, ite_mul, zero_mul, one_mul]

/-- The tensorator on the left tree applies the two vertex changes independently. -/
theorem entry_tensorator_left
    (p : Pair (tensor ((relabel E).obj X) ((relabel E).obj Y)) ((relabel E).obj Z))
    (q : Pair (tensor X Y) Z) :
    entry (tensorMap (tensorator E X Y) (𝟙 ((relabel E).obj Z)) ≫
      tensorator E (tensor X Y) Z) p q =
      if p.x.x = q.x.x ∧ p.x.y = q.x.y ∧ p.y = q.y
      then E.toRibbonEquiv.entry p.x.i q.x.i * E.toRibbonEquiv.entry p.i q.i else 0 := by
  let g := fun (u : Pair X Y) (z : Z.ι) (j : B.Index) =>
    if p.i = j then entry (tensorator E X Y) p.x u * entry (𝟙 ((relabel E).obj Z)) p.y z else 0
  refine (tensorator_col E q g).trans ?_
  simp only [g, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact left_indicator (p.x.x = q.x.x) (p.x.y = q.x.y) (p.y = q.y) _ _

/-- The tensorator on the right tree acts on the other two intermediate vertices. -/
theorem entry_tensorator_right
    (p : Pair ((relabel E).obj X) (tensor ((relabel E).obj Y) ((relabel E).obj Z)))
    (q : Pair X (tensor Y Z)) :
    entry (tensorMap (𝟙 ((relabel E).obj X)) (tensorator E Y Z) ≫
      tensorator E X (tensor Y Z)) p q =
      if p.x = q.x ∧ p.y.x = q.y.x ∧ p.y.y = q.y.y
      then E.toRibbonEquiv.entry p.y.i q.y.i * E.toRibbonEquiv.entry p.i q.i else 0 := by
  let g := fun (x : X.ι) (u : Pair Y Z) (j : B.Index) =>
    if p.i = j then entry (𝟙 ((relabel E).obj X)) p.x x * entry (tensorator E Y Z) p.y u else 0
  refine (tensorator_col E q g).trans ?_
  simp only [g, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact right_indicator (p.x = q.x) (p.y.x = q.y.x) (p.y.y = q.y.y) _ _

/-- The structural maps commute with reassociation on arbitrary finite orthogonal sums. -/
theorem tensorator_assoc (X Y Z : Obj C) :
    tensorMap (tensorator E X Y) (𝟙 ((relabel E).obj Z)) ≫
      tensorator E (tensor X Y) Z ≫ (relabel E).map (assocMap X Y Z) =
    assocMap ((relabel E).obj X) ((relabel E).obj Y) ((relabel E).obj Z) ≫
      tensorMap (𝟙 ((relabel E).obj X)) (tensorator E Y Z) ≫
      tensorator E X (tensor Y Z) := by
  rw [← CategoryTheory.Category.assoc]
  apply hom_ext
  intro p q
  rw [entry_comp, entry_comp]
  let L := fun (x : X.ι) (y : Y.ι) (z : Z.ι) (i j : C.Index) =>
    if p.x.x = x ∧ p.x.y = y ∧ p.y = z
    then E.toRibbonEquiv.entry p.x.i i * E.toRibbonEquiv.entry p.i j else 0
  let R := fun (x : X.ι) (y : Y.ι) (z : Z.ι) (i j : B.Index) =>
    if x = q.x ∧ y = q.y.x ∧ z = q.y.y
    then E.toRibbonEquiv.entry i q.y.i * E.toRibbonEquiv.entry j q.i else 0
  refine Eq.trans ?_ ((assocMap_col_sum q L).trans (Eq.trans ?_
    ((assocMap_row_sum p R).symm.trans ?_)))
  · refine Finset.sum_congr rfl fun u _ => ?_
    exact (congrArg₂ (· * ·) (entry_tensorator_left E p u)
      (entry_relabel E (assocMap X Y Z) u q)).trans (mul_comm _ _)
  · simp only [L, R, mul_ite, mul_zero, ← Finset.ite_sum_zero]
    refine if_congr Iff.rfl ?_ rfl
    refine Eq.trans ?_ (assoc_entries E p.x.i p.i q.y.i q.i)
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun u _ =>
      congrArg (entry (assocMap _ _ _) p u * ·) (entry_tensorator_right E u q).symm

end UMTC.Model
