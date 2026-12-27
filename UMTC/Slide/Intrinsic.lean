module

public import UMTC.Slide.Artin
public import UMTC.RT.Statement
public import UMTC.RT.ObservationMap
public import UMTC.Intrinsic.BraidMap
import UMTC.Foundation.BraidMap
import UMTC.BraidColor.Evaluation
import UMTC.Braid.Evaluation

/-!
# Handle slides on intrinsically colored links

The same slide works with fixed simple colors on all marked components,
or with a Kirby color on every component. The marked identity allows
several components to carry the same prescribed color.
-/

public section

noncomputable section

open UMTC.Circuit

namespace UMTC.Slide

variable {A : Type} (a : A) {X : Circuit.Tree (Option A)}
    (g : Gate (boundary a X) (boundary a X))

/-- The marked link value is unchanged when sliding over a Kirby component. -/
theorem linkValue_slide_compiled (h : OneCable a g)
    (W : Compiled g) (W' : Compiled (slid a g)) (t : ℤ)
    (C : UnitaryModularCategory) (ρ : A → C.Label) :
    C.linkValue ⟨W.framed (first a X) t, W.mark⟩ ρ =
      C.linkValue ⟨W'.framed (sliding a X) (t - 1), W'.mark⟩ ρ := by
  erw [C.linkValue_eq, C.linkValue_eq, MarkedLink.value_eq, MarkedLink.value_eq]
  exact marked_slide a g h W W' t C.presentation.system ρ

/-- The surgery sum before signature correction is invariant under the slide. -/
theorem coloredSurgery_slide_compiled [Fintype A] (h : Names g)
    (W : Compiled g) (W' : Compiled (slid a g)) (t : ℤ) (C : UnitaryModularCategory) :
    C.coloredSurgery (W.framed (first a X) t) =
      C.coloredSurgery (W'.framed (sliding a X) (t - 1)) := by
  rw [← C.surgeryBraid_eq_coloredSurgery, ← C.surgeryBraid_eq_coloredSurgery,
    C.surgeryBraid_eq, C.surgeryBraid_eq,
    C.presentation.surgeryBraid_eq, C.presentation.surgeryBraid_eq,
    Model.surgeryBraid_eq, Model.surgeryBraid_eq]
  exact braidSum_slide a g h W W' t C.presentation.system

end UMTC.Slide
