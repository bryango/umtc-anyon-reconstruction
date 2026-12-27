module

public import UMTC.SlideForm.Form
public import UMTC.SlideForm.Index

/-!
# Signature invariance under a handle slide

Both indices of the surgery form are preserved by the change of charges.
This applies to degenerate linking matrices as well.
-/

public section

open UMTC.Circuit UMTC.SlideForm

namespace UMTC.Slide

/-- Sliding one named component over another preserves the signature of
the framed braid closure. -/
theorem signature_slide {A : Type} (a : A) {X : Circuit.Tree (Option A)}
    (g : Gate (boundary a X) (boundary a X)) (h : Names g)
    (W : Compiled g) (W' : Compiled (slid a g)) (t : ℤ) (hw : W.Writhe) (hw' : W'.Writhe) :
    (W.framed (first a X) t).signature =
      (W'.framed (sliding a X) (t - 1)).signature :=
  (Linking.signature_linearEquiv (change a (W.names h) (W'.names (slid_names a g h)))
    (W'.framed (sliding a X) (t - 1)).form (W.framed (first a X) t).form
    (form_slide a g h W W' t hw hw')).symm

end UMTC.Slide
