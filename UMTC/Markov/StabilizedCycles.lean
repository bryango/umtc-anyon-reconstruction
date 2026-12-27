module

public import UMTC.Markov.Basic
public import UMTC.Circuit.Cycles

/-!
# Components of a Markov stabilization

The new strand enters the old cycle through its rightmost strand.
Collapsing this extra step and including the old strands give inverse maps
on the sets of components.
-/

@[expose] public section

noncomputable section

open UMTC.Compiler UMTC.Crossing

namespace UMTC.Markov

variable {n : ℕ} (w : List (Crossing (n+1))) (neg : Bool)

/-- Forget the additional strand, assigning it to the old rightmost position. -/
def collapse : Fin (n+2) → Fin (n+1) := Fin.lastCases (Fin.last n) id

@[simp] theorem collapse_castSucc (i : Fin (n+1)) : collapse i.castSucc = i := by
  rw [collapse, Fin.lastCases_castSucc]; rfl

@[simp] theorem collapse_last : collapse (Fin.last (n+1)) = Fin.last n := by
  rw [collapse, Fin.lastCases_last]

theorem stabilize_perm_last :
    permutation (stabilizeWord w neg) (Fin.last (n+1)) = (Fin.last n).castSucc := by
  rw [stabilizeWord, perm_append, Equiv.trans_apply]
  change (Word.last n neg).perm ((Word.mk w).snoc.perm (Fin.last (n+1))) = _
  rw [Word.perm_snoc_last, Word.perm_last_last]

theorem collapse_stabilize_perm (i : Fin (n+1)) :
    collapse (permutation (stabilizeWord w neg) i.castSucc) = permutation w i := by
  rw [stabilizeWord, perm_append, Equiv.trans_apply]
  change collapse ((Word.last n neg).perm ((Word.mk w).snoc.perm i.castSucc)) = (Word.mk w).perm i
  rw [Word.perm_snoc_castSucc]
  generalize (Word.mk w).perm i = j
  induction j using Fin.lastCases with
  | last => rw [Word.perm_last_castSucc, collapse_last]
  | cast j => rw [Word.perm_last_castSucc_castSucc, collapse_castSucc]

theorem cycle_collapse (i : Fin (n+2)) :
    cycle (stabilizeWord w neg) (collapse i).castSucc = cycle (stabilizeWord w neg) i := by
  induction i using Fin.lastCases with
  | last =>
    rw [collapse_last, ← stabilize_perm_last w neg]
    exact Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left
  | cast i => rw [collapse_castSucc]

/-- A single step of the stabilized permutation stays on the same original component. -/
theorem collapse_invariant (i : Fin (n+2)) :
    cycle w (collapse (permutation (stabilizeWord w neg) i)) = cycle w (collapse i) := by
  induction i using Fin.lastCases with
  | last => rw [stabilize_perm_last, collapse_castSucc, collapse_last]
  | cast i =>
    rw [collapse_stabilize_perm, collapse_castSucc]
    exact Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left

/-- Inclusion of the original strands induces a map of components. -/
def includeCycle : Crossing.Cycle w → Crossing.Cycle (stabilizeWord w neg) :=
  Quotient.lift (fun i => cycle (stabilizeWord w neg) i.castSucc)
    (Circuit.cycleInvariant (permutation w) _ (by
      intro i
      rw [← collapse_stabilize_perm w neg i, cycle_collapse]
      exact Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left))

/-- Stabilization preserves the components of the closed braid. -/
def stabilizedCycles : Crossing.Cycle (stabilizeWord w neg) ≃ Crossing.Cycle w where
  toFun := Quotient.lift (fun i => cycle w (collapse i))
    (Circuit.cycleInvariant (permutation (stabilizeWord w neg)) _ (collapse_invariant w neg))
  invFun := includeCycle w neg
  left_inv x := Quotient.inductionOn x (cycle_collapse w neg)
  right_inv y := Quotient.inductionOn y (fun i => congrArg (cycle w) (collapse_castSucc i))

@[simp] theorem stabilizedCycles_castSucc (i : Fin (n+1)) :
    stabilizedCycles w neg (cycle (stabilizeWord w neg) i.castSucc) = cycle w i :=
  congrArg (cycle w) (collapse_castSucc i)

@[simp] theorem stabilizedCycles_last :
    stabilizedCycles w neg (cycle (stabilizeWord w neg) (Fin.last (n+1))) =
      cycle w (Fin.last n) :=
  congrArg (cycle w) collapse_last

end UMTC.Markov
