module

public import UMTC.Blowup.Cycles

/-!
# Adjoining a split framed unknot

The new strand lies to the right of every crossing.  Each old closure
component retains its twists, and the new one receives the integer `p`.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open Blowup

variable (b : FramedBraid) (p : ℤ)

/-- Append a straight strand with `p` twists. -/
def addUnknot : FramedBraid where
  strands := b.strands + 1
  word := b.word.map Compiler.Word.extend
  framing := Sum.elim b.framing (fun _ => p) ∘ components b.word

@[simp] theorem addUnknot_strands : (b.addUnknot p).strands = b.strands + 1 := rfl

@[simp] theorem addUnknot_word :
    (b.addUnknot p).word = b.word.map Compiler.Word.extend := rfl

@[simp] theorem addUnknot_framing (c : Crossing.Cycle b.word ⊕ Unit) :
    (b.addUnknot p).framing ((components b.word).symm c) =
      Sum.elim b.framing (fun _ => p) c := by
  unfold addUnknot
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

end UMTC.FramedBraid
