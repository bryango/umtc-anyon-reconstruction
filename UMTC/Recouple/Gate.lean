module

public import UMTC.Recouple.Basic
public import UMTC.Circuit.Reverse

/-!
# A braid comparing the two fusion trees

On each side extract the internal dual pair. In the middle the external
legs are reassociated and the two pairs exchange places. The result
contains only braid crossings and changes of parentheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit

namespace UMTC.Recouple

variable {A : Type}

/-- The internal edge of the left tree has adjacent ends. -/
def pullLeft (h e' e c d' : Circuit.Tree A) :
    Gate ((h.pair e').pair (T e c d')) ((T h c d').pair (U e' e)) :=
  .seq (.par (.id (h.pair e')) (.assoc e c d')) <|
  .seq (pull h e' e (c.pair d')) (.par (.unassoc h c d') (.id (U e' e)))

/-- Move the first strand past the first vertex, then expose the internal edge. -/
def pullRight (h f' a f d' : Circuit.Tree A) :
    Gate ((h.pair f').pair (T a f d')) ((T a h d').pair (U f' f)) :=
  let t := h.pair f'
  let z := f.pair d'
  .seq (.par (.id t) (.assoc a f d')) <|
  .seq (.unassoc t a z) <|
  .seq (.par (.over t a) (.id z)) <|
  .seq (.assoc a t z) <|
  .seq (.par (.id a) (pull h f' f d')) <|
  .seq (.unassoc a (h.pair d') (U f' f)) (.par (.unassoc a h d') (.id (U f' f)))

/-- Eight upward strands for an associator matrix element.
Primed variables stand for the corresponding dual strands. -/
def gate (a b c d' e e' f f' : Circuit.Tree A) :
    Gate (((T a b e').pair (T e c d')).pair (U f' f))
      (((T b c f').pair (T a f d')).pair (U e' e)) :=
  let l := pullLeft (a.pair b) e' e c d'
  let r := pullRight (b.pair c) f' a f d'
  .seq (.par l (.id (U f' f))) <|
  .seq (.assoc _ _ _) <|
  .seq (.par (.par (.assoc a b c) (.id d')) (.over (U e' e) (U f' f))) <|
  .seq (.unassoc _ _ _) (.par r.reverse (.id (U e' e)))

end UMTC.Recouple
