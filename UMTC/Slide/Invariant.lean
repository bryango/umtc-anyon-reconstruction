module

public import UMTC.Slide.Intrinsic
public import UMTC.SlideForm.Pure

/-!
# The RT surgery formula under a parallel handle slide

The two closed braids are explicit Artin words. The joining crossing
contributes a positive twist, so the extra framing of the sliding component
decreases by one. The integral linking forms have the same signature.
Thus the signature correction agrees for every framing anomaly.
-/

public section

noncomputable section

open UMTC.Circuit

namespace UMTC.Slide

variable {A : Type}

private theorem marked_eq_artin {Y : Circuit.Tree (Option A)} {f : Gate Y Y}
    (hf : f.Pure) (p : Y.Port) (t : ℤ) :
    (⟨hf.compiled.framed p t, hf.compiled.mark⟩ : MarkedLink A) =
      ⟨hf.artinFramed p t, hf.artinMark⟩ := by
  have he : (hf.compiled.framed p t).framing = (hf.artinFramed p t).framing :=
    funext (hf.compiled.framing_apply p t)
  exact congrArg₂ (fun (u : Crossing.Cycle hf.artinWord → ℤ)
      (m : Crossing.Cycle hf.artinWord → Option A) =>
        MarkedLink.mk ⟨_, hf.artinWord, u⟩ m) he hf.compiled_mark

variable (a : A) {X : Circuit.Tree (Option A)} (g : Gate (boundary a X) (boundary a X))

/-- A marked component can slide over the distinguished Kirby component.
The other components may carry arbitrary fixed simple colors. -/
theorem linkValue_slide (h : OneCable a g) (hg : g.Pure) (t : ℤ)
    (C : UnitaryModularCategory) (ρ : A → C.Label) :
    C.linkValue ⟨hg.artinFramed (first a X) t, hg.artinMark⟩ ρ =
      C.linkValue ⟨(slid_pure a hg).artinFramed (sliding a X) (t - 1),
        (slid_pure a hg).artinMark⟩ ρ := by
  rw [← marked_eq_artin hg, ← marked_eq_artin (slid_pure a hg)]
  exact linkValue_slide_compiled a g h hg.compiled (slid_pure a hg).compiled t C ρ

/-- The Kirby sum of the two explicit diagrams agrees before the signature correction. -/
theorem coloredSurgery_slide [Fintype A] (h : Names g) (hg : g.Pure) (t : ℤ)
    (C : UnitaryModularCategory) :
    C.coloredSurgery (hg.artinFramed (first a X) t) =
      C.coloredSurgery ((slid_pure a hg).artinFramed (sliding a X) (t - 1)) := by
  rw [← hg.compiled_framed, ← (slid_pure a hg).compiled_framed]
  exact coloredSurgery_slide_compiled a g h hg.compiled (slid_pure a hg).compiled t C

/-- The RT surgery formula is invariant under a parallel Kirby handle slide. -/
theorem braidRT_slide [Fintype A] (h : Names g) (hg : g.Pure) (t : ℤ)
    (C : UnitaryModularCategory) :
    C.braidRT (hg.artinFramed (first a X) t) =
      C.braidRT ((slid_pure a hg).artinFramed (sliding a X) (t - 1)) := by
  have hs (b : FramedBraid) : b.linkingSignature = b.signature :=
    b.signature_linkingMatrix.symm
  rw [UnitaryModularCategory.braidRT, UnitaryModularCategory.braidRT, hs, hs,
    signature_slide_pure a g hg h t, coloredSurgery_slide a g h hg t C]

end UMTC.Slide
