module

public import UMTC.ArtinWord.Resolution

/-!
# Evaluation of resolved crossings

The tensor unit contributes a unitor at either end. The two hexagon identities
split a crossing at a branch in the left or right tree. Naturality of the
structural isomorphisms is built into these identities.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open UMTC.Circuit

namespace UMTC.ArtinWord

variable {A : Type} {X Y : Circuit.Tree A}

private theorem blockLeaf_eval (neg : Bool) (a : A) (Y : Circuit.Tree A)
    (C : UMTC.Category) (S : A → Model.Obj C) :
    (blockLeaf neg a Y).gate.eval S =
      if neg then (β_ (Y.obj S) (S a)).inv else (β_ (S a) (Y.obj S)).hom := by
  induction Y with
  | empty =>
    cases neg
    · exact (braiding_tensorUnit_right _).symm
    · exact (braiding_inv_tensorUnit_left _).symm
  | leaf b => cases neg <;> rfl
  | pair Y Y' hy hy' =>
    simp only [blockLeaf, splitRight, Flat.gate, Gate.eval, hy, hy']
    cases neg
    · exact (braiding_tensor_right_hom _ _ _).symm
    · exact (braiding_tensor_left_inv _ _ _).symm

/-- A resolved crossing acts by the braiding of the two original tensor words. -/
theorem block_eval (neg : Bool) (X Y : Circuit.Tree A) (C : UMTC.Category) (S : A → Model.Obj C) :
    (block neg X Y).gate.eval S =
      if neg then (β_ (Y.obj S) (X.obj S)).inv else (β_ (X.obj S) (Y.obj S)).hom := by
  induction X with
  | empty =>
    cases neg
    · exact (braiding_tensorUnit_left _).symm
    · exact (braiding_inv_tensorUnit_right _).symm
  | pair X X' hx hx' =>
    simp only [block, splitLeft, Flat.gate, Gate.eval, hx, hx']
    cases neg
    · exact (braiding_tensor_left_hom _ _ _).symm
    · exact (braiding_tensor_right_inv _ _ _).symm
  | leaf a => exact blockLeaf_eval neg a Y C S

/-- Expanding every crossing preserves the ribbon evaluation for arbitrary strand colors. -/
theorem resolve_eval (g : Gate X Y) (h : g.Pure) (C : UMTC.Category) (S : A → Model.Obj C) :
    (resolve g h).gate.eval S = g.eval S := by
  induction g with
  | id | left | right | unleft | unright | assoc | unassoc => rfl
  | over X Y => exact block_eval false X Y C S
  | under X Y => exact block_eval true X Y C S
  | meridian X => exact (show False from h).elim
  | seq f g hf hg =>
    rw [resolve, Flat.gate, Gate.eval, hf h.1, hg h.2, Gate.eval]
  | par f g hf hg =>
    rw [resolve, Flat.gate, Gate.eval, hf h.1, hg h.2, Gate.eval]

end UMTC.ArtinWord
