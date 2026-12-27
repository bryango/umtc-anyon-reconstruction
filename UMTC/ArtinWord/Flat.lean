module

public import UMTC.Compiler.Pure

/-!
# Parenthesized braids with single-strand crossings

The syntax records structural changes of parentheses, composition
and juxtaposition. Each crossing exchanges two leaves.
-/

@[expose] public section

open UMTC.Circuit

namespace UMTC.ArtinWord

inductive Flat {A : Type} : Circuit.Tree A → Circuit.Tree A → Type where
  | id (X) : Flat X X
  | seq {X Y Z} (f : Flat X Y) (g : Flat Y Z) : Flat X Z
  | par {X Y X' Y'} (f : Flat X Y) (g : Flat X' Y') : Flat (.pair X X') (.pair Y Y')
  | assoc (X Y Z) : Flat (.pair (.pair X Y) Z) (.pair X (.pair Y Z))
  | unassoc (X Y Z) : Flat (.pair X (.pair Y Z)) (.pair (.pair X Y) Z)
  | left (X) : Flat (.pair .empty X) X
  | unleft (X) : Flat X (.pair .empty X)
  | right (X) : Flat (.pair X .empty) X
  | unright (X) : Flat X (.pair X .empty)
  | cross (neg : Bool) (a b : A) : Flat (.pair (.leaf a) (.leaf b)) (.pair (.leaf b) (.leaf a))

variable {A : Type}

/-- The underlying gate with its original strand names. -/
def Flat.gate : {X Y : Circuit.Tree A} → Flat X Y → Gate X Y
  | _, _, .id X => .id X
  | _, _, .seq f g => .seq f.gate g.gate
  | _, _, .par f g => .par f.gate g.gate
  | _, _, .assoc X Y Z => .assoc X Y Z
  | _, _, .unassoc X Y Z => .unassoc X Y Z
  | _, _, .left X => .left X
  | _, _, .unleft X => .unleft X
  | _, _, .right X => .right X
  | _, _, .unright X => .unright X
  | _, _, .cross neg a b =>
    if neg then .under (.leaf a) (.leaf b) else .over (.leaf a) (.leaf b)

end UMTC.ArtinWord
