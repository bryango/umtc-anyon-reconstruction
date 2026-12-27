module

public import UMTC.Compiler.Word
public import UMTC.Detection.Swap

/-!
# Braid stabilization

Extend a braid by a straight strand on its right, then cross this strand
with its immediate neighbor. The integer sign is the contribution of
the added crossing to the blackboard framing.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace UMTC.Markov

variable {n : ℕ}

def sign (neg : Bool) : ℤ := if neg then -1 else 1

def stabilizeWord (w : List (Crossing (n+1))) (neg : Bool) : List (Crossing (n+2)) :=
  w.map Compiler.Word.extend ++ [Detection.last n neg]

theorem perm_append (u v : List (Crossing n)) :
    Crossing.permutation (u ++ v) = (Crossing.permutation u).trans (Crossing.permutation v) :=
  Compiler.Word.perm_trans (.mk u) (.mk v)

theorem eval_append (u v : List (Crossing n)) (C : UMTC.Category) :
    Model.braidMapWord C (u ++ v) = Model.braidMapWord C u ≫ Model.braidMapWord C v :=
  Compiler.Word.eval_trans (.mk u) (.mk v) C

end UMTC.Markov
