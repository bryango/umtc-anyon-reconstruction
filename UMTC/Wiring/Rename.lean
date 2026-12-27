module

public import UMTC.Circuit.Basic

/-!
# Renaming strand labels

Substitution in the leaves of a parenthesized braid commutes with evaluation.
In particular the same braid can be evaluated with several names for one color.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Circuit

namespace UMTC.Wiring

variable {A B : Type} {C : UMTC.Category} {X Y : Circuit.Tree B}

/-- Replace each leaf name, keeping the parenthesization. -/
def rename (r : B → A) : Circuit.Tree B → Circuit.Tree A
  | .empty => .empty
  | .leaf b => .leaf (r b)
  | .pair X Y => .pair (rename r X) (rename r Y)

/-- Apply the same substitution at every stage of a braid. -/
def relabel (r : B → A) : {X Y : Circuit.Tree B} → Gate X Y → Gate (rename r X) (rename r Y)
  | _, _, .id X => .id (rename r X)
  | _, _, .seq f g => .seq (relabel r f) (relabel r g)
  | _, _, .par f g => .par (relabel r f) (relabel r g)
  | _, _, .assoc X Y Z => .assoc (rename r X) (rename r Y) (rename r Z)
  | _, _, .unassoc X Y Z => .unassoc (rename r X) (rename r Y) (rename r Z)
  | _, _, .left X => .left (rename r X)
  | _, _, .unleft X => .unleft (rename r X)
  | _, _, .right X => .right (rename r X)
  | _, _, .unright X => .unright (rename r X)
  | _, _, .over X Y => .over (rename r X) (rename r Y)
  | _, _, .under X Y => .under (rename r X) (rename r Y)
  | _, _, .meridian X => .meridian (rename r X)

theorem rename_obj (r : B → A) (X : Circuit.Tree B) (S : A → Model.Obj C) :
    (rename r X).obj S = X.obj (S ∘ r) := by
  induction X with
  | empty | leaf => rfl
  | pair X Y ih jh => simp only [rename, Circuit.Tree.obj, ih, jh]

private theorem comp_heq {X Y Z X' Y' Z' : Model.Obj C}
    (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (h : HEq f f') (k : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst X' Y' Z'
  rw [eq_of_heq h, eq_of_heq k]

private theorem par_heq {W X Y Z W' X' Y' Z' : Model.Obj C}
    (hw : W = W') (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    {f : W ⟶ X} {f' : W' ⟶ X'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (h : HEq f f') (k : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst W' X' Y' Z'
  rw [eq_of_heq h, eq_of_heq k]

theorem relabel_eval (r : B → A) (g : Gate X Y) (S : A → Model.Obj C) :
    HEq ((relabel r g).eval S) (g.eval (S ∘ r)) := by
  induction g with
  | @seq X Y Z f g ih jh =>
    exact comp_heq (rename_obj r X S) (rename_obj r Y S) (rename_obj r Z S) ih jh
  | @par X Y U V f g ih jh =>
    exact par_heq (rename_obj r X S) (rename_obj r Y S) (rename_obj r U S)
      (rename_obj r V S) ih jh
  | _ =>
    simp only [relabel, Gate.eval, rename, Circuit.Tree.obj]
    repeat rw [rename_obj]

private theorem trace_heq {X Y : Model.Obj C} (h : X = Y) {f : X ⟶ X} {g : Y ⟶ Y}
    (k : HEq f g) : Model.qtrace f = Model.qtrace g := by
  subst Y
  rw [eq_of_heq k]

/-- Substituting names before closing a braid pulls the coloring back along the substitution. -/
theorem relabel_trace (r : B → A) (g : Gate X X) (S : A → Model.Obj C) :
    Model.qtrace ((relabel r g).eval S) = Model.qtrace (g.eval (S ∘ r)) :=
  trace_heq (rename_obj r X S) (relabel_eval r g S)

end UMTC.Wiring
