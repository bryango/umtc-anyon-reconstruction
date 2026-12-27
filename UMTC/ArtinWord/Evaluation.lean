module

public import UMTC.ArtinWord.Preservation
public import UMTC.ArtinWord.Action
public import UMTC.Slide.Compile

/-!
# The compiled handle slide

The marked closure and its integer framing agree with those obtained
directly from the emitted word and its cycle permutation.
-/

@[expose] public section

noncomputable section

namespace UMTC.Circuit.Gate.Pure

variable {A : Type} {X : Circuit.Tree (Option A)} {g : Gate X X} (h : g.Pure)

/-- Package the combinatorial compilation with the two compatibility theorems. -/
def compiled : Slide.Compiled g where
  word := h.artinWord
  perm := h.artinWord_perm
  eval := h.artinWord_eval

theorem compiled_word : h.compiled.word = h.artinWord := rfl

theorem compiled_framed (p : X.Port) (t : ℤ) :
    h.compiled.framed p t = h.artinFramed p t := by
  have hf : (h.compiled.framed p t).framing = (h.artinFramed p t).framing := by
    funext k
    exact h.compiled.framing_apply p t k
  exact congrArg (FramedBraid.mk _ h.artinWord) hf

theorem compiled_mark : h.compiled.mark = h.artinMark := by
  funext k
  have hm := h.compiled.mark_apply (X.order.symm k.out)
  rw [Equiv.apply_symm_apply] at hm
  exact (congrArg h.compiled.mark (Quotient.out_eq k).symm).trans hm

end UMTC.Circuit.Gate.Pure
