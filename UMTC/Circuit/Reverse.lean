module

public import UMTC.Circuit.Basic

/-!
# Reflection of a braid

Reverse the order of the gates, invert each crossing and retain each local
Kirby meridian. Reflection acts by the dagger on morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Circuit.Gate

variable {A : Type} {C : UMTC.Category} {X Y : Tree A}

/-- The reflected braid. -/
def reverse : {X Y : Tree A} → Gate X Y → Gate Y X
  | _, _, .id X => .id X
  | _, _, .seq f g => .seq (reverse g) (reverse f)
  | _, _, .par f g => .par (reverse f) (reverse g)
  | _, _, .assoc X Y Z => .unassoc X Y Z
  | _, _, .unassoc X Y Z => .assoc X Y Z
  | _, _, .left X => .unleft X
  | _, _, .unleft X => .left X
  | _, _, .right X => .unright X
  | _, _, .unright X => .right X
  | _, _, .over X Y => .under Y X
  | _, _, .under X Y => .over Y X
  | _, _, .meridian X => .meridian X

theorem reverse_reverse (f : Gate X Y) : f.reverse.reverse = f := by
  induction f <;> simp only [reverse, *]

theorem perm_reverse (f : Gate X Y) : f.reverse.perm = f.perm.symm := by
  induction f <;> simp only [reverse, perm, *] <;> rfl

private theorem kirby_adjoint (X : Model.Obj C) :
    dagger (Model.kirbyMap X) = Model.kirbyMap X := by
  rw [Model.kirbyMap_eq]
  apply Model.hom_ext
  intro x y
  rw [Model.entry_dagger, Model.entry_smul, Model.entry_smul,
    Model.vacuum, Model.entry_central, Model.entry_central]
  by_cases h : x = y
  · subst y
    split_ifs <;> simp [Data.D, Complex.star_def]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp

theorem eval_reverse (S : A → Model.Obj C) (f : Gate X Y) :
    f.reverse.eval S = dagger (f.eval S) := by
  induction f <;> simp only [reverse, eval, dagger_comp, dagger_id, kirby_adjoint, *]
  · exact (dagger_tensorHom _ _).symm
  · rfl
  · exact (dagger_associator_inv _ _ _).symm
  · rfl
  · exact (dagger_leftUnitor_inv _).symm
  · rfl
  · exact (dagger_rightUnitor_inv _).symm
  · rfl
  · exact (dagger_dagger (β_ _ _).hom).symm

end UMTC.Circuit.Gate
