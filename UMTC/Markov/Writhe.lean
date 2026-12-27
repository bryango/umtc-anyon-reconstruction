module

public import UMTC.Markov.Presentation
public import UMTC.Surgery.Signature

/-!
# Weighted writhe and changes of the braid cut

Strand weights at the output of a word are its input weights pulled back
along the inverse permutation. This accounts for the weights at the join
of two braids and for the cancellation of an inverse braid.
-/

public section

noncomputable section

open UMTC.Crossing

namespace UMTC.Markov

variable {n : ℕ}

/-- Each crossing in the second word sees the weights carried through the first. -/
theorem writhe_append (u v : List (Crossing n)) (x : Fin n → ℝ) :
    writhe (u ++ v) x = writhe u x + writhe v (x ∘ (permutation u).symm) := by
  induction u generalizing x with
  | nil => rw [List.nil_append, writhe, zero_add]; rfl
  | cons g u ih =>
    rw [List.cons_append, writhe, writhe, ih, add_assoc]
    rfl

private theorem inverse_singleton (g : Crossing n) (x : Fin n → ℝ) :
    writhe [inverseCrossing g] x = -writhe [g] (x ∘ g.swap) := by
  rcases g with ⟨l,r,h,_ | _⟩ <;> simp [writhe, inverseCrossing, Crossing.swap, mul_comm]

/-- Reversing the braid negates the signed crossings with their transported weights. -/
theorem writhe_inverseWord (u : List (Crossing n)) (x : Fin n → ℝ) :
    writhe (inverseWord u) x = -writhe u (x ∘ permutation u) := by
  induction u with
  | nil => simp [inverseWord, writhe]
  | cons g u ih =>
    have h : (x ∘ g.swap.trans (permutation u)) ∘ (permutation [g]).symm = x ∘ permutation u :=
      funext fun i => congrArg (x ∘ permutation u) (g.swap.apply_symm_apply i)
    rw [inverseWord_cons, writhe_append, perm_inverseWord, Equiv.symm_symm, ih,
      inverse_singleton, permutation, show g :: u = [g] ++ u from rfl,
      writhe_append [g] u, h, neg_add_rev]
    rfl

/-- A cyclic change of cut preserves the real linking form of the closed braid. -/
theorem writhe_rotate (u v : List (Crossing n)) (x : Crossing.Cycle (u ++ v) → ℝ) :
    writhe (v ++ u) ((x ∘ rotatedCycles u v) ∘ cycle (v ++ u)) =
      writhe (u ++ v) (x ∘ cycle (u ++ v)) := by
  let y := x ∘ cycle (u ++ v)
  let z := y ∘ permutation v
  have hv : z ∘ (permutation v).symm = y := by
    funext i
    exact congrArg y ((permutation v).apply_symm_apply i)
  have hu : y ∘ (permutation u).symm = z := by
    have h (i : Fin n) : y (permutation (u ++ v) i) = y i :=
      congrArg x (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left)
    funext i
    specialize h ((permutation u).symm i)
    rw [perm_append, Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  change writhe (v ++ u) z = writhe (u ++ v) y
  rw [writhe_append, writhe_append, hv, hu, add_comm]

/-- The contributions of a conjugating braid and its inverse cancel. -/
theorem writhe_conjugate (w u : List (Crossing n)) (x : Crossing.Cycle w → ℝ) :
    writhe (conjugateWord w u) ((x ∘ conjugatedCycles w u) ∘ cycle (conjugateWord w u)) =
      writhe w (x ∘ cycle w) := by
  let y := x ∘ cycle w
  let z := y ∘ permutation u
  have hu : z ∘ (permutation u).symm = y := by
    funext i
    exact congrArg y ((permutation u).apply_symm_apply i)
  have hw : y ∘ (permutation w).symm = y := by
    funext i
    have h (j : Fin n) : y (permutation w j) = y j :=
      congrArg x (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left)
    exact (h ((permutation w).symm i)).symm.trans
      (congrArg y ((permutation w).apply_symm_apply i))
  have huw : z ∘ (permutation (u ++ w)).symm = y := by
    rw [perm_append]
    change (z ∘ (permutation u).symm) ∘ (permutation w).symm = _
    rw [hu, hw]
  change writhe (u ++ w ++ inverseWord u) z = writhe w y
  rw [writhe_append, writhe_append, hu, huw, writhe_inverseWord]
  change writhe u z + writhe w y + -writhe u z = writhe w y
  rw [add_comm (writhe u z), add_assoc, add_neg_cancel, add_zero]

end UMTC.Markov
