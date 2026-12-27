module

public import UMTC.SlideForm.Pure
public import UMTC.SlideForm.Matrix

/-!
# Unimodular congruence for the two explicit Artin closures

In the cycle bases of the emitted words, the two matrices below
implement addition and subtraction of the charge carried by the
parallel strand. They are inverse over the integers.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit UMTC.SlideForm
open scoped Classical

namespace UMTC

variable {A : Type}

namespace Circuit.Gate.Pure

variable {X : Circuit.Tree (Option A)} {g : Gate X X} (hg : g.Pure)

/-- Identify the cycles of the emitted word with the named components. -/
def artinNames (h : Slide.Names g) : Crossing.Cycle hg.artinWord ≃ Option A :=
  hg.compiled.names h

theorem artinNames_apply (h : Slide.Names g) (k : Crossing.Cycle hg.artinWord) :
    hg.artinNames h k = hg.artinMark k :=
  congrFun hg.compiled_mark k

/-- The forms agree in the same cycle coordinates on both descriptions of the word. -/
theorem compiled_form (p : X.Port) (t : ℤ) (x : Crossing.Cycle hg.artinWord → ℝ) :
    (hg.compiled.framed p t).form x = (hg.artinFramed p t).form x := by
  have hf : (hg.compiled.framed p t).framing = (hg.artinFramed p t).framing := by
    funext k
    exact hg.compiled.framing_apply p t k
  exact congrArg (fun f => (FramedBraid.mk _ hg.artinWord f).form x) hf

end Circuit.Gate.Pure

namespace Slide

variable (a : A) {X : Circuit.Tree (Option A)} (g : Gate (boundary a X) (boundary a X))
    (hg : g.Pure) (h : Names g) (t : ℤ)

/-- The surgery form of the emitted word after the slide is the pullback
of the original surgery form by the charge shear. -/
theorem form_slide_pure (x : Crossing.Cycle (slid_pure a hg).artinWord → ℝ) :
    ((slid_pure a hg).artinFramed (sliding a X) (t - 1)).form x =
      (hg.artinFramed (first a X) t).form
        (change a (hg.artinNames h) ((slid_pure a hg).artinNames (slid_names a g h)) x) := by
  refine ((slid_pure a hg).compiled_form _ _ x).symm.trans ?_
  exact (form_slide a g h hg.compiled (slid_pure a hg).compiled t
    hg.compiled_writhe (slid_pure a hg).compiled_writhe x).trans (hg.compiled_form _ _ _)

/-- The integer linking matrices of the two Artin closures are related by
the explicit unimodular shear in their respective cycle bases. -/
theorem linkingMatrix_slide_pure :
    let b := hg.artinFramed (first a X) t
    let d := (slid_pure a hg).artinFramed (sliding a X) (t - 1)
    let src := hg.artinNames h
    let tgt := (slid_pure a hg).artinNames (slid_names a g h)
    let P : Matrix (Crossing.Cycle b.word) (Crossing.Cycle d.word) ℤ := slideMatrix a src tgt
    let Q : Matrix (Crossing.Cycle d.word) (Crossing.Cycle b.word) ℤ := slideMatrixInv a src tgt
    P * Q = 1 ∧ Q * P = 1 ∧ d.linkingMatrix = P.transpose * b.linkingMatrix * P := by
  intro b d src tgt P Q
  refine ⟨slideMatrix_mul_inv a src tgt, slideMatrix_inv_mul a src tgt, ?_⟩
  apply FramedBraid.linkingMatrix_congr
  intro x
  unfold P
  erw [slideMatrix_mulVec]
  exact form_slide_pure a g hg h t x

end Slide

end UMTC
