module

public import UMTC.Markov.ArtinPermutation
public import UMTC.Markov.Presentation

/-!
# Generators of framed Markov equivalence

The moves are the elementary Artin relations, cyclic changes of cut,
conjugation and stabilization with the extra framing of the affected
component decreased by the sign of the crossing.
-/

@[expose] public section

noncomputable section

namespace UMTC.Markov

section

variable {n : ℕ} {w v : List (Crossing n)}

/-- An Artin relation preserves the permutation and hence its cycles. -/
def Artin.cycles (h : Artin w v) : Crossing.Cycle v ≃ Crossing.Cycle w :=
  matchCycles v w (Equiv.refl _) (fun i => by rw [h.perm]; rfl)

/-- Replace a word by the other side of an Artin relation. -/
def Artin.replace (h : Artin w v) (f : Crossing.Cycle w → ℤ) : FramedBraid :=
  transport v w h.cycles f 0

end

/-- One move of a framed braid presentation. -/
inductive Move : FramedBraid → FramedBraid → Prop where
  | artin {n : ℕ} {w v : List (Crossing n)} (h : Artin w v) (f : Crossing.Cycle w → ℤ) :
      Move (h.replace f) ⟨n,w,f⟩
  | rotation {n : ℕ} (u v : List (Crossing n)) (f : Crossing.Cycle (u ++ v) → ℤ) :
      Move (rotate u v f) ⟨n,u ++ v,f⟩
  | conjugation {n : ℕ} (w u : List (Crossing n)) (f : Crossing.Cycle w → ℤ) :
      Move (conjugate w u f) ⟨n,w,f⟩
  | stabilization {n : ℕ} (w : List (Crossing (n+1))) (f : Crossing.Cycle w → ℤ) (neg : Bool) :
      Move (stabilize w f neg) ⟨n+1,w,f⟩

/-- Equivalence of framed braid diagrams by a finite sequence of moves. -/
abbrev Equivalent := Relation.EqvGen Move

end UMTC.Markov
