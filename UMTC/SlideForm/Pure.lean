module

public import UMTC.SlideForm.Signature
public import UMTC.ArtinWord.Evaluation

/-!
# Signature of the explicit Artin words for a handle slide

The same compiled words compute the categorical evaluation and the
weighted writhe. The resulting signature identity applies directly
to the two closed braid diagrams.
-/

public section

open UMTC.Circuit

namespace UMTC

variable {A : Type}

theorem Circuit.Gate.Pure.compiled_writhe {X : Circuit.Tree (Option A)} {g : Gate X X}
    (hg : g.Pure) : hg.compiled.Writhe :=
  hg.artinWord_writhe

/-- Signature invariance for the Artin words before and after the parallel slide. -/
theorem Slide.signature_slide_pure (a : A) {X : Circuit.Tree (Option A)}
    (g : Gate (boundary a X) (boundary a X)) (hg : g.Pure) (h : Names g) (t : ℤ) :
    (hg.artinFramed (first a X) t).signature =
      ((slid_pure a hg).artinFramed (sliding a X) (t - 1)).signature := by
  rw [← hg.compiled_framed, ← (slid_pure a hg).compiled_framed]
  exact signature_slide a g h hg.compiled (slid_pure a hg).compiled t
    hg.compiled_writhe (slid_pure a hg).compiled_writhe

end UMTC
