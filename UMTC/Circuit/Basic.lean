module

public import UMTC.Calculus.Definitions

/-!
# Parenthesized braids with local meridians

Each leaf denotes one upward strand. Strand names are used when specifying
a coloring, and have no effect on the underlying braid. A meridian is an
independently Kirby-colored circle around a contiguous group of strands.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Circuit

inductive Tree (A : Type) where
  | empty
  | leaf (a : A)
  | pair (X Y : Tree A)

namespace Tree

variable {A : Type}

def Port : Tree A → Type
  | .empty => Empty
  | .leaf _ => Unit
  | .pair X Y => X.Port ⊕ Y.Port

instance ports : (X : Tree A) → Fintype X.Port
  | .empty => inferInstanceAs (Fintype Empty)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .pair X Y =>
    let _ := ports X
    let _ := ports Y
    inferInstanceAs (Fintype (X.Port ⊕ Y.Port))

def name : (X : Tree A) → X.Port → A
  | .empty, p => nomatch p
  | .leaf a, _ => a
  | .pair X Y, p => Sum.elim X.name Y.name p

def obj {C : UMTC.Category} (S : A → Model.Obj C) : Tree A → Model.Obj C
  | .empty => 𝟙_ (Model.Obj C)
  | .leaf a => S a
  | .pair X Y => obj S X ⊗ obj S Y

end Tree

/-- A braid expression, with the identity strands grouped into tensor words. -/
inductive Gate {A : Type} : Tree A → Tree A → Type where
  | id (X) : Gate X X
  | seq {X Y Z} (f : Gate X Y) (g : Gate Y Z) : Gate X Z
  | par {X Y X' Y'} (f : Gate X Y) (g : Gate X' Y') : Gate (.pair X X') (.pair Y Y')
  | assoc (X Y Z) : Gate (.pair (.pair X Y) Z) (.pair X (.pair Y Z))
  | unassoc (X Y Z) : Gate (.pair X (.pair Y Z)) (.pair (.pair X Y) Z)
  | left (X) : Gate (.pair .empty X) X
  | unleft (X) : Gate X (.pair .empty X)
  | right (X) : Gate (.pair X .empty) X
  | unright (X) : Gate X (.pair X .empty)
  | over (X Y) : Gate (.pair X Y) (.pair Y X)
  | under (X Y) : Gate (.pair X Y) (.pair Y X)
  | meridian (X) : Gate X X

namespace Gate

variable {A : Type} {C : UMTC.Category} {X Y : Tree A}

def eval (S : A → Model.Obj C) : {X Y : Tree A} → Gate X Y → (X.obj S ⟶ Y.obj S)
  | _, _, .id _ => 𝟙 _
  | _, _, .seq f g => eval S f ≫ eval S g
  | _, _, .par f g => eval S f ⊗ₘ eval S g
  | _, _, .assoc X Y Z => (α_ (X.obj S) (Y.obj S) (Z.obj S)).hom
  | _, _, .unassoc X Y Z => (α_ (X.obj S) (Y.obj S) (Z.obj S)).inv
  | _, _, .left X => (λ_ (X.obj S)).hom
  | _, _, .unleft X => (λ_ (X.obj S)).inv
  | _, _, .right X => (ρ_ (X.obj S)).hom
  | _, _, .unright X => (ρ_ (X.obj S)).inv
  | _, _, .over X Y => (β_ (X.obj S) (Y.obj S)).hom
  | _, _, .under X Y => (β_ (Y.obj S) (X.obj S)).inv
  | _, _, .meridian X => Model.kirbyMap (X.obj S)

def perm : {X Y : Tree A} → Gate X Y → X.Port ≃ Y.Port
  | _, _, .id _ => Equiv.refl _
  | _, _, .seq f g => (perm f).trans (perm g)
  | _, _, .par f g => Equiv.sumCongr (perm f) (perm g)
  | _, _, .assoc _ _ _ => Equiv.sumAssoc _ _ _
  | _, _, .unassoc _ _ _ => (Equiv.sumAssoc _ _ _).symm
  | _, _, .left _ => Equiv.emptySum Empty _
  | _, _, .unleft _ => (Equiv.emptySum Empty _).symm
  | _, _, .right _ => Equiv.sumEmpty _ Empty
  | _, _, .unright _ => (Equiv.sumEmpty _ Empty).symm
  | _, _, .over _ _ | _, _, .under _ _ => Equiv.sumComm _ _
  | _, _, .meridian _ => Equiv.refl _

end Gate

end UMTC.Circuit
