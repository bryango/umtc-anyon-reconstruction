module

public import UMTC.Compiler.Word
public import UMTC.Compiler.Shape

/-!
# Appending a tensor word of spectator strands

Every leaf in the appended tensor word is fixed. Under the canonical
reassociation, the extended braid acts by right whiskering.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Circuit

namespace UMTC.Compiler.Word

variable {A : Type} {n m : ℕ}

def suffix : {n m : ℕ} → Word n m → (X : Circuit.Tree A) → Word (X.width n) (X.width m)
  | _, _, w, .empty => w
  | _, _, w, .leaf _ => w.snoc
  | _, _, w, .pair X Y => suffix (suffix w X) Y

variable (w : Word n m) (X : Circuit.Tree A)

@[simp] theorem perm_suffix_inl (i : Fin n) :
    (w.suffix X).perm (X.flat n (.inl i)) = X.flat m (.inl (w.perm i)) := by
  induction X generalizing n m with
  | empty => rfl
  | leaf a => erw [suffix.eq_2, Tree.flat_leaf_inl, perm_snoc_castSucc, Tree.flat_leaf_inl]
  | pair X Y ihX ihY => erw [suffix.eq_3, Tree.flat_pair_inl, ihY, ihX, Tree.flat_pair_inl]

@[simp] theorem perm_suffix_inr (p : X.Port) :
    (w.suffix X).perm (X.flat n (.inr p)) = X.flat m (.inr p) := by
  induction X generalizing n m with
  | empty => exact nomatch p
  | leaf a => erw [suffix.eq_2, Tree.flat_leaf_inr, perm_snoc_last, Tree.flat_leaf_inr]
  | pair X Y ihX ihY =>
    rcases p with p | p
    · erw [suffix.eq_3, Tree.flat_pair_left, perm_suffix_inl, ihX, Tree.flat_pair_left]
    · erw [suffix.eq_3, Tree.flat_pair_right, ihY, Tree.flat_pair_right]

@[reassoc] theorem eval_suffix (C : UMTC.Category) :
    (w.suffix X).eval C ≫ (X.attach C m).hom = (X.attach C n).hom ≫ w.eval C ▷ X.full C := by
  induction X generalizing n m with
  | empty => exact rightUnitor_inv_naturality (w.eval C)
  | leaf a =>
    erw [suffix.eq_2, eval_snoc, Tree.attach_leaf, Tree.attach_leaf, CategoryTheory.Category.comp_id,
      CategoryTheory.Category.id_comp]
    rfl
  | pair X Y ihX ihY =>
    erw [suffix.eq_3, Tree.attach_pair, Tree.attach_pair, ← CategoryTheory.Category.assoc,
      ihY, CategoryTheory.Category.assoc, ← comp_whiskerRight_assoc, ihX, comp_whiskerRight_assoc,
      associator_naturality_left, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc]
    rfl

end UMTC.Compiler.Word
