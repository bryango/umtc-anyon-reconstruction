module

public import UMTC.ArtinWord.Flat

/-!
# Resolving block crossings

To pass a pair of blocks over a third block, first pass the nearer
block and then the farther one. Split a block on the left until
individual strands remain, then split the block on the right.
The same order resolves negative crossings.
-/

@[expose] public section

open UMTC.Circuit

namespace UMTC.ArtinWord

variable {A : Type}

def splitLeft (X Y Z : Circuit.Tree A)
    (f : Flat (.pair X Z) (.pair Z X)) (g : Flat (.pair Y Z) (.pair Z Y)) :
    Flat (.pair (.pair X Y) Z) (.pair Z (.pair X Y)) :=
  .seq (.assoc X Y Z) (.seq (.par (.id X) g)
    (.seq (.unassoc X Z Y) (.seq (.par f (.id Y)) (.assoc Z X Y))))

def splitRight (X Y Z : Circuit.Tree A)
    (f : Flat (.pair X Y) (.pair Y X)) (g : Flat (.pair X Z) (.pair Z X)) :
    Flat (.pair X (.pair Y Z)) (.pair (.pair Y Z) X) :=
  .seq (.unassoc X Y Z) (.seq (.par f (.id Z))
    (.seq (.assoc Y X Z) (.seq (.par (.id Y) g) (.unassoc Y Z X))))

def blockLeaf (neg : Bool) (a : A) :
    (Y : Circuit.Tree A) → Flat (.pair (.leaf a) Y) (.pair Y (.leaf a))
  | .empty => .seq (.right _) (.unleft _)
  | .leaf b => .cross neg a b
  | .pair Y Z => splitRight (.leaf a) Y Z (blockLeaf neg a Y) (blockLeaf neg a Z)

def block (neg : Bool) :
    (X Y : Circuit.Tree A) → Flat (.pair X Y) (.pair Y X)
  | .empty, Y => .seq (.left Y) (.unright Y)
  | .leaf a, Y => blockLeaf neg a Y
  | .pair X Y, Z => splitLeft X Y Z (block neg X Z) (block neg Y Z)

/-- Expand ordinary braid gates into single-strand crossings. -/
def resolve : {X Y : Circuit.Tree A} → (g : Gate X Y) → g.Pure → Flat X Y
  | _, _, .id X, _ => .id X
  | _, _, .seq f g, h => .seq (resolve f h.1) (resolve g h.2)
  | _, _, .par f g, h => .par (resolve f h.1) (resolve g h.2)
  | _, _, .assoc X Y Z, _ => .assoc X Y Z
  | _, _, .unassoc X Y Z, _ => .unassoc X Y Z
  | _, _, .left X, _ => .left X
  | _, _, .unleft X, _ => .unleft X
  | _, _, .right X, _ => .right X
  | _, _, .unright X, _ => .unright X
  | _, _, .over X Y, _ => block false X Y
  | _, _, .under X Y, _ => block true X Y
  | _, _, .meridian _, h => (show False from h).elim

theorem blockLeaf_perm (neg : Bool) (a : A) (Y : Circuit.Tree A) :
    (blockLeaf neg a Y).gate.perm = Equiv.sumComm (Circuit.Tree.leaf a).Port Y.Port := by
  induction Y with
  | empty =>
    apply Equiv.ext
    rintro (i | i)
    · rfl
    · exact nomatch i
  | leaf b => cases neg <;> rfl
  | pair Y Z hy hz =>
    simp only [blockLeaf, splitRight, Flat.gate, Gate.perm, hy, hz]
    apply Equiv.ext
    rintro (i | j | k) <;> rfl

theorem block_perm (neg : Bool) (X Y : Circuit.Tree A) :
    (block neg X Y).gate.perm = Equiv.sumComm X.Port Y.Port := by
  induction X with
  | empty =>
    apply Equiv.ext
    rintro (i | i)
    · exact nomatch i
    · rfl
  | leaf a => exact blockLeaf_perm neg a Y
  | pair X Z hx hz =>
    simp only [block, splitLeft, Flat.gate, Gate.perm, hx, hz]
    apply Equiv.ext
    rintro ((i | j) | k) <;> rfl

theorem resolve_perm {X Y : Circuit.Tree A} (g : Gate X Y) (h : g.Pure) :
    (resolve g h).gate.perm = g.perm := by
  induction g with
  | seq f g hf hg => simp only [resolve, Flat.gate, Gate.perm, hf h.1, hg h.2]
  | par f g hf hg =>
    simp only [resolve, Flat.gate, Gate.perm, hf h.1, hg h.2]
    rfl
  | over X Y => exact block_perm false X Y
  | under X Y => exact block_perm true X Y
  | meridian X => exact (show False from h).elim
  | _ => rfl

end UMTC.ArtinWord
