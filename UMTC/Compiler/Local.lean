module

public import UMTC.Compiler.Shape
public import UMTC.Compiler.Word
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Local moves in the comb

The structural maps change only the parentheses. A crossing of two leaves
appended to the comb is the last Artin generator or its inverse.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Circuit.Tree

namespace UMTC.Compiler

variable {A : Type} {X Y Z : Circuit.Tree A}

/-- The enumeration of positions and the evaluation describe the same braid. -/
structure Matches (g : Gate X Y) (n : ℕ) (w : Word (X.width n) (Y.width n)) : Prop where
  prefix_pos (i : Fin n) : w.perm (X.flat n (.inl i)) = Y.flat n (.inl i)
  strand (p : X.Port) : w.perm (X.flat n (.inr p)) = Y.flat n (.inr (g.perm p))
  compare (C : UMTC.Category) : w.eval C ≫ (Y.attach C n).hom =
    (X.attach C n).hom ≫ Model.comb C n ◁ g.eval (fun _ => Model.generator C)

namespace Matches

variable (X Y Z : Circuit.Tree A) (n : ℕ)

theorem identity : Matches (Gate.id X) n (.refl _) where
  prefix_pos _ := rfl
  strand _ := rfl
  compare C := by rw [Word.eval_refl, Gate.eval, whiskerLeft_id,
    CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]

theorem assoc : Matches (Gate.assoc X Y Z) n (.refl _) where
  prefix_pos _ := rfl
  strand p := by
    rcases p with (p|p)|p <;> rfl
  compare C := by
    erw [Word.eval_refl, CategoryTheory.Category.id_comp]
    simp only [attach_pair, Gate.eval]
    monoidal

theorem unassoc : Matches (Gate.unassoc X Y Z) n (.refl _) where
  prefix_pos _ := rfl
  strand p := by
    rcases p with p|p|p <;> rfl
  compare C := by
    erw [Word.eval_refl, CategoryTheory.Category.id_comp]
    simp only [attach_pair, Gate.eval]
    monoidal

theorem left : Matches (Gate.left X) n (.refl _) where
  prefix_pos _ := rfl
  strand p := by
    rcases p with p|p
    · exact Empty.elim p
    · rfl
  compare C := by
    erw [Word.eval_refl, CategoryTheory.Category.id_comp]
    simp only [attach_pair, attach_empty, Gate.eval]
    monoidal

theorem unleft : Matches (Gate.unleft X) n (.refl _) where
  prefix_pos _ := rfl
  strand _ := rfl
  compare C := by
    erw [Word.eval_refl, CategoryTheory.Category.id_comp]
    simp only [attach_pair, attach_empty, Gate.eval]
    monoidal

theorem right : Matches (Gate.right X) n (.refl _) where
  prefix_pos _ := rfl
  strand p := by
    rcases p with p|p
    · rfl
    · exact Empty.elim p
  compare C := by
    erw [Word.eval_refl, CategoryTheory.Category.id_comp]
    simp only [attach_pair, attach_empty, Gate.eval]
    monoidal

theorem unright : Matches (Gate.unright X) n (.refl _) where
  prefix_pos _ := rfl
  strand _ := rfl
  compare C := by
    erw [Word.eval_refl, CategoryTheory.Category.id_comp]
    simp only [attach_pair, attach_empty, Gate.eval]
    monoidal

variable (a b : A)

theorem over : Matches (Gate.over (.leaf a) (.leaf b)) n (.last n false) where
  prefix_pos i := by
    erw [flat_pair_inl, flat_leaf_inl, flat_leaf_inl, Word.perm_last_castSucc_castSucc]
    rfl
  strand p := by
    rcases p with p|p
    · erw [flat_pair_left, flat_leaf_inr, flat_leaf_inl, Word.perm_last_castSucc,
        Gate.perm, flat_pair_right, flat_leaf_inr]
      rfl
    · erw [flat_pair_right, flat_leaf_inr, Word.perm_last_last, Gate.perm,
        flat_pair_left, flat_leaf_inr, flat_leaf_inl]
      rfl
  compare C := by
    let X := Model.comb C n
    let Y := Model.generator C
    erw [Word.eval_last]
    change ((α_ X Y Y).hom ≫ X ◁ (β_ Y Y).hom ≫ (α_ X Y Y).inv) ≫
      (𝟙 _ ≫ 𝟙 _ ▷ Y ≫ (α_ X Y Y).hom) =
      (𝟙 _ ≫ 𝟙 _ ▷ Y ≫ (α_ X Y Y).hom) ≫ X ◁ (β_ Y Y).hom
    simp

theorem under : Matches (Gate.under (.leaf a) (.leaf b)) n (.last n true) where
  prefix_pos i := by
    erw [flat_pair_inl, flat_leaf_inl, flat_leaf_inl, Word.perm_last_castSucc_castSucc]
    rfl
  strand p := by
    rcases p with p|p
    · erw [flat_pair_left, flat_leaf_inr, flat_leaf_inl, Word.perm_last_castSucc,
        Gate.perm, flat_pair_right, flat_leaf_inr]
      rfl
    · erw [flat_pair_right, flat_leaf_inr, Word.perm_last_last, Gate.perm,
        flat_pair_left, flat_leaf_inr, flat_leaf_inl]
      rfl
  compare C := by
    let X := Model.comb C n
    let Y := Model.generator C
    erw [Word.eval_last]
    change dagger ((α_ X Y Y).hom ≫ X ◁ (β_ Y Y).hom ≫ (α_ X Y Y).inv) ≫
      (𝟙 _ ≫ 𝟙 _ ▷ Y ≫ (α_ X Y Y).hom) =
      (𝟙 _ ≫ 𝟙 _ ▷ Y ≫ (α_ X Y Y).hom) ≫ X ◁ (β_ Y Y).inv
    simp only [dagger_comp, dagger_associator_inv, dagger_associator_hom,
      dagger_whiskerLeft, CategoryTheory.Category.assoc, id_whiskerRight,
      CategoryTheory.Category.id_comp, Iso.inv_hom_id, CategoryTheory.Category.comp_id]
    rfl

end Matches

end UMTC.Compiler
