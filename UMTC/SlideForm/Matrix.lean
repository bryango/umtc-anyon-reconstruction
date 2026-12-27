module

public import UMTC.SlideForm.Form
public import UMTC.SlideForm.Integral
public import UMTC.SlideForm.Polar
public import UMTC.Embedding.ArtinMatrix

/-!
# Integral congruence of the linking matrices

The elementary shear is an integral change of basis. Its row and column
indices refer to the component cycles of the original and slid braids,
respectively. In these bases it acts by congruence on the linking matrix.
-/

public section

open UMTC.Circuit UMTC.SlideForm

namespace UMTC

/-- The integer linking matrix is determined by the surgery form on real charges. -/
theorem FramedBraid.linkingMatrix_congr (b d : FramedBraid)
    (P : Matrix (Crossing.Cycle b.word) (Crossing.Cycle d.word) ℤ)
    (h : ∀ x, d.form x = b.form ((P.map Int.cast).mulVec x)) :
    d.linkingMatrix = P.transpose * b.linkingMatrix * P := by
  apply SlideForm.congruence _ _ _ b.linkingMatrix_symmetric d.linkingMatrix_symmetric
  intro x
  exact (d.form_linkingEntry x).symm.trans ((h x).trans (b.form_linkingEntry _))

/-- The integer matrix of a handle slide is obtained by adding the same
component to a row and a column, in the respective cycle bases. -/
theorem Slide.linkingMatrix_slide {A : Type} (a : A) {X : Circuit.Tree (Option A)}
    (g : Gate (boundary a X) (boundary a X)) (h : Names g)
    (W : Compiled g) (W' : Compiled (slid a g)) (t : ℤ) (hw : W.Writhe) (hw' : W'.Writhe) :
    let P : Matrix (Crossing.Cycle (W.framed (first a X) t).word)
        (Crossing.Cycle (W'.framed (sliding a X) (t - 1)).word) ℤ :=
      slideMatrix a (W.names h) (W'.names (slid_names a g h))
    (W'.framed (sliding a X) (t - 1)).linkingMatrix =
      P.transpose * (W.framed (first a X) t).linkingMatrix * P := by
  dsimp only
  apply FramedBraid.linkingMatrix_congr
  intro x
  erw [slideMatrix_mulVec]
  exact form_slide a g h W W' t hw hw' x

end UMTC
