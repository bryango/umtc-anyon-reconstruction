module

public import UMTC.Markov.Inverse
public import UMTC.Markov.Writhe
public import UMTC.Blowup.Form

/-!
# Artin relations at the level of braid words

Write the relations with their rightmost crossing at the end of the comb.
Extending by spectator strands places them at arbitrary positions.
-/

@[expose] public section

noncomputable section

open UMTC.Crossing UMTC.Compiler

namespace UMTC.Markov

/-- The last adjacent generator, of either sign. -/
abbrev endCross (n : ℕ) (neg : Bool) := Detection.last n neg

/-- The next to last positive generator on n + 3 strands. -/
abbrev penult (n : ℕ) : Crossing (n+3) := Word.extend (endCross n false)

/-- The last positive generator on n + 3 strands. -/
abbrev finalCross (n : ℕ) : Crossing (n+3) := endCross (n+1) false

/-- The left-hand side of the braid relation. -/
def yangLeft (n : ℕ) : List (Crossing (n+3)) :=
  [penult n, finalCross n, penult n]

/-- The right-hand side of the braid relation. -/
def yangRight (n : ℕ) : List (Crossing (n+3)) :=
  [finalCross n, penult n, finalCross n]

/-- A single braid relation in an arbitrary word context. -/
inductive Artin : {n : ℕ} → List (Crossing n) → List (Crossing n) → Prop where
  | cancel {n : ℕ} (g : Crossing n) : Artin [g,inverseCrossing g] []
  | far {n : ℕ} (g : Crossing n) (neg : Bool) :
      Artin [Word.extend (Word.extend g), endCross n neg]
        [endCross n neg, Word.extend (Word.extend g)]
  | yang (n : ℕ) : Artin (yangLeft n) (yangRight n)
  | extend {n : ℕ} {w v : List (Crossing n)} (h : Artin w v) :
      Artin (w.map Word.extend) (v.map Word.extend)
  | inside {n : ℕ} (u t : List (Crossing n)) {w v : List (Crossing n)} (h : Artin w v) :
      Artin (u ++ w ++ t) (u ++ v ++ t)

end UMTC.Markov
