module

public import UMTC.Compiler.Word
public import UMTC.Circuit.Cycles

/-!
# Components after adding a split unknot

A straight strand at the right of a braid closes to a new component.
Its color is independent of those on the original cycles.
-/

@[expose] public section

noncomputable section

open UMTC.Compiler UMTC.Crossing

namespace UMTC.Blowup

variable {n : ℕ} (w : List (Crossing n))

/-- Identify the component of each input strand in the extended word. -/
def strandComponent : Fin (n + 1) → Crossing.Cycle w ⊕ Unit :=
  Fin.lastCases (.inr ()) (fun i => .inl (Crossing.cycle w i))

theorem strandComponent_perm (i : Fin (n + 1)) :
    strandComponent w (permutation (w.map Word.extend) i) = strandComponent w i := by
  change strandComponent w ((Word.mk w).snoc.perm i) = _
  induction i using Fin.lastCases with
  | last => rw [Word.perm_snoc_last]
  | cast i =>
    simp only [Word.perm_snoc_castSucc, strandComponent, Fin.lastCases_castSucc]
    exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.SameCycle.refl (permutation w) i).apply_left)

/-- The inclusion of the original strands respects the cycle relation. -/
def oldComponent : Crossing.Cycle w → Crossing.Cycle (w.map Word.extend) :=
  Quotient.lift (fun i => Crossing.cycle (w.map Word.extend) i.castSucc)
    (Circuit.cycleInvariant (permutation w) _ (by
      intro i
      change Crossing.cycle (w.map Word.extend) ((Word.mk w).perm i).castSucc = _
      rw [← Word.perm_snoc_castSucc]
      exact Quotient.sound (Equiv.Perm.SameCycle.refl (permutation (w.map Word.extend))
        i.castSucc).apply_left))

/-- The new component is the only one outside the image of the old cycles. -/
def components : Crossing.Cycle (w.map Word.extend) ≃ Crossing.Cycle w ⊕ Unit where
  toFun := Quotient.lift (strandComponent w)
    (Circuit.cycleInvariant _ _ (strandComponent_perm w))
  invFun := Sum.elim (oldComponent w) (fun _ => Crossing.cycle _ (Fin.last n))
  left_inv x := by
    refine Quotient.inductionOn x fun i => ?_
    change Sum.elim _ _ (strandComponent w i) = _
    induction i using Fin.lastCases with
    | last => rw [strandComponent, Fin.lastCases_last]; rfl
    | cast i => rw [strandComponent, Fin.lastCases_castSucc]; rfl
  right_inv y := by
    rcases y with c | ⟨⟩
    · refine Quotient.inductionOn c fun i => ?_
      change strandComponent w i.castSucc = _
      rw [strandComponent, Fin.lastCases_castSucc]
      rfl
    · change strandComponent w (Fin.last n) = _
      rw [strandComponent, Fin.lastCases_last]

@[simp] theorem components_castSucc (i : Fin n) :
    components w (Crossing.cycle _ i.castSucc) = Sum.inl (Crossing.cycle w i) := by
  change strandComponent w i.castSucc = _
  rw [strandComponent, Fin.lastCases_castSucc]

@[simp] theorem components_last :
    components w (Crossing.cycle _ (Fin.last n)) = Sum.inr () := by
  change strandComponent w (Fin.last n) = _
  rw [strandComponent, Fin.lastCases_last]

end UMTC.Blowup
