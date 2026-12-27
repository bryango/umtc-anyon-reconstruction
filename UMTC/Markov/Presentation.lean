module

public import UMTC.Markov.Sum
public import UMTC.Markov.Inverse
public import UMTC.Markov.StabilizedCycles

/-!
# Framed Markov moves

A conjugation or cyclic rotation transports the extra framing to the same
components. The additional strand in a stabilization belongs to the component
passing through the last position. Subtract the crossing sign there.
-/

@[expose] public section

noncomputable section

open scoped Classical
open UMTC.Crossing

namespace UMTC.Markov

variable {n : ℕ}

def matchCycles (u w : List (Crossing n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p (permutation u i) = permutation w (p i)) :
    Crossing.Cycle u ≃ Crossing.Cycle w := by
  refine Quotient.congr p (fun i j => ?_)
  change (permutation u).SameCycle i j ↔ (permutation w).SameCycle (p i) (p j)
  have he : permutation w = p * permutation u * p⁻¹ := by
    apply Equiv.ext
    intro a
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
  rw [he, Equiv.Perm.sameCycle_conj, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- Rotating the cut of the closed word from the front of u to its end. -/
def rotatedCycles (u v : List (Crossing n)) : Crossing.Cycle (v ++ u) ≃ Crossing.Cycle (u ++ v) :=
  matchCycles _ _ (permutation v) (fun i => by rw [perm_append, perm_append]; rfl)

theorem rotatedCycles_apply (u v : List (Crossing n)) (i : Fin n) :
    rotatedCycles u v (cycle (v ++ u) i) = cycle (u ++ v) (permutation v i) := rfl

def rotate (u v : List (Crossing n)) (f : Crossing.Cycle (u ++ v) → ℤ) : FramedBraid :=
  transport (v ++ u) (u ++ v) (rotatedCycles u v) f 0

def conjugateWord (w u : List (Crossing n)) := u ++ w ++ inverseWord u

def conjugatedCycles (w u : List (Crossing n)) :
    Crossing.Cycle (conjugateWord w u) ≃ Crossing.Cycle w :=
  matchCycles _ _ (permutation u) (fun i => by
    rw [conjugateWord, perm_append, perm_append, perm_inverseWord, Equiv.trans_apply,
      Equiv.trans_apply, Equiv.apply_symm_apply])

theorem conjugatedCycles_apply (w u : List (Crossing n)) (i : Fin n) :
    conjugatedCycles w u (cycle (conjugateWord w u) i) = cycle w (permutation u i) := rfl

def conjugate (w u : List (Crossing n)) (f : Crossing.Cycle w → ℤ) : FramedBraid :=
  transport (conjugateWord w u) w (conjugatedCycles w u) f 0

/-- The new crossing contributes to the self-writhe of one component. -/
def shift (w : List (Crossing (n+1))) (neg : Bool) (k : Crossing.Cycle w) : ℤ :=
  if k = cycle w (Fin.last n) then sign neg else 0

def stabilize (w : List (Crossing (n+1))) (f : Crossing.Cycle w → ℤ)
    (neg : Bool) : FramedBraid :=
  transport (stabilizeWord w neg) w (stabilizedCycles w neg) f (shift w neg)

end UMTC.Markov
