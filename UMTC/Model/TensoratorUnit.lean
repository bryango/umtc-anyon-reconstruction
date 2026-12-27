module

public import UMTC.Model.Unit
public import UMTC.Model.Tensorator
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The tensorator on the unit

The unit map contributes the inverse of the common phase of the two unit channels.
Its composite with either tensorator is the corresponding unitor.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C B : UMTC.Category} (E : C.Equivalence B)

/-- The structural isomorphism from the target unit to the image of the source unit. -/
def unitMap : unitObj B ⟶ (relabel E).obj (unitObj C) :=
  mkHom (fun _ _ => E.unitMap) (fun _ _ _ => E.unit.symm)

@[simp] theorem entry_unitMap (x : (unitObj B).ι) (y : (unitObj C).ι) :
    entry (unitMap E) x y = E.unitMap := rfl

theorem unitMap_unitary : IsUnitary (unitMap E) := by
  rw [isUnitary_iff]
  constructor
  · apply hom_ext
    intro x y
    rw [entry_comp, entry_unit_id]
    change (∑ _ : Unit, E.unitMap * star E.unitMap) = 1
    simpa using E.unitMap_unitary
  · apply hom_ext
    intro x y
    have hxy : x = y := Subsingleton.elim (α := Unit) _ _
    rw [entry_comp, entry_id, ite_eq_left hxy]
    change (∑ _ : Unit, star E.unitMap * E.unitMap) = 1
    simpa [mul_comm] using E.unitMap_unitary

private theorem tensorator_left_entry (X : Obj C)
    (p : Pair (unitObj B) ((relabel E).obj X)) (q : Pair (unitObj C) X) :
    entry (tensorMap (unitMap E) (𝟙 ((relabel E).obj X)) ≫ tensorator E (unitObj C) X) p q =
      if p.y = q.y then 1 else 0 := by
  let g := fun (_ : (unitObj C).ι) (y : X.ι) (i : B.Index) =>
    if p.i = i then E.unitMap * entry (𝟙 ((relabel E).obj X)) p.y y else 0
  refine (tensorator_col E q g).trans ?_
  simp only [g, ite_mul, zero_mul, Fintype.sum_ite_eq]
  erw [entry_id]
  split
  · rename_i h
    rw [mul_one, p.i_left, q.i_left, h]
    exact E.unitMap_left (X.grade q.y)
  · simp

private theorem tensorator_right_entry (X : Obj C)
    (p : Pair ((relabel E).obj X) (unitObj B)) (q : Pair X (unitObj C)) :
    entry (tensorMap (𝟙 ((relabel E).obj X)) (unitMap E) ≫ tensorator E X (unitObj C)) p q =
      if p.x = q.x then 1 else 0 := by
  let g := fun (x : X.ι) (_ : (unitObj C).ι) (i : B.Index) =>
    if p.i = i then entry (𝟙 ((relabel E).obj X)) p.x x * E.unitMap else 0
  refine (tensorator_col E q g).trans ?_
  simp only [g, ite_mul, zero_mul, Fintype.sum_ite_eq]
  erw [entry_id]
  split
  · rename_i h
    rw [one_mul, p.i_right, q.i_right, h]
    exact E.unitMap_right (X.grade q.x)
  · simp

theorem tensorator_left (X : Obj C) :
    tensorMap (unitMap E) (𝟙 ((relabel E).obj X)) ≫ tensorator E (unitObj C) X ≫
      (relabel E).map (leftMap X) = leftMap ((relabel E).obj X) := by
  rw [← CategoryTheory.Category.assoc]
  apply hom_ext
  intro p y
  rw [entry_comp]
  have eval (q : Pair (unitObj C) X) : entry ((relabel E).map (leftMap X)) q y =
      if q.y = y then 1 else 0 := rfl
  let g := fun q : Pair (unitObj C) X =>
    entry (tensorMap (unitMap E) (𝟙 ((relabel E).obj X)) ≫ tensorator E (unitObj C) X) p q *
    entry ((relabel E).map (leftMap X)) q y
  change ∑ q : Pair (unitObj C) X, g q = _
  rw [← (leftEquiv X).symm.sum_comp]
  simp only [g, eval, leftEquiv, Equiv.coe_fn_symm_mk, mul_ite, mul_one, mul_zero]
  erw [Fintype.sum_ite_eq']
  exact tensorator_left_entry E X p ((leftEquiv X).symm y)

theorem tensorator_right (X : Obj C) :
    tensorMap (𝟙 ((relabel E).obj X)) (unitMap E) ≫ tensorator E X (unitObj C) ≫
      (relabel E).map (rightMap X) = rightMap ((relabel E).obj X) := by
  rw [← CategoryTheory.Category.assoc]
  apply hom_ext
  intro p x
  rw [entry_comp]
  have eval (q : Pair X (unitObj C)) : entry ((relabel E).map (rightMap X)) q x =
      if q.x = x then 1 else 0 := rfl
  let g := fun q : Pair X (unitObj C) =>
    entry (tensorMap (𝟙 ((relabel E).obj X)) (unitMap E) ≫ tensorator E X (unitObj C)) p q *
    entry ((relabel E).map (rightMap X)) q x
  change ∑ q : Pair X (unitObj C), g q = _
  rw [← (rightEquiv X).symm.sum_comp]
  simp only [g, eval, rightEquiv, Equiv.coe_fn_symm_mk, mul_ite, mul_one, mul_zero]
  erw [Fintype.sum_ite_eq']
  exact tensorator_right_entry E X p ((rightEquiv X).symm x)

end UMTC.Model
