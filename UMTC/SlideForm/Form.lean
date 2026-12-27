module

public import UMTC.SlideForm.Cable
public import UMTC.Slide.Artin
public import UMTC.Surgery.Signature
import Mathlib.Tactic.Ring

/-!
# The linking form of a handle slide

Each charge on the closed link is read from the name of its cycle.
The additional crossing of the parallel with the sliding component
is compensated by decreasing its extra framing by one.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit UMTC.SlideForm

namespace UMTC.Slide

variable {A : Type}

namespace Compiled

variable {Y : Circuit.Tree (Option A)} {g : Gate Y Y} (W : Compiled g)

/-- The Artin word computes the weighted writhe of the original diagram. -/
def Writhe : Prop :=
  ∀ x, Crossing.writhe W.word x = g.writhe (x ∘ Y.order)

/-- Identify cycles of the compiled word with their component names. -/
def names (h : Names g) : Crossing.Cycle W.word ≃ Option A :=
  Equiv.ofBijective W.mark (W.mark_bijective h)

/-- A twist of the marked cycle adds its squared charge to the form. -/
theorem form_named (hw : W.Writhe) (p : Y.Port) (t : ℤ) (x : Option A → ℝ) :
    (W.framed p t).form (x ∘ W.mark) =
      g.writhe (x ∘ Y.name) + (t : ℝ) * x (Y.name p) ^ 2 := by
  have hp : ((x ∘ W.mark) ∘ Crossing.cycle W.word) ∘ Y.order = x ∘ Y.name := by
    funext i
    simp only [Function.comp_apply, W.mark_apply]
  change Crossing.writhe W.word ((x ∘ W.mark) ∘ Crossing.cycle W.word) +
    (∑ i : Crossing.Cycle W.word, ((W.framed p t).framing i : ℝ) * x (W.mark i) ^ 2) = _
  rw [hw _, hp, Finset.sum_eq_single_of_mem (Crossing.cycle W.word (Y.order p))
    (Finset.mem_univ _)]
  · rw [W.framing_apply, ite_eq_left rfl, W.mark_apply]
  · intro i _ hi
    rw [W.framing_apply, ite_eq_right hi, Int.cast_zero, zero_mul]

end Compiled

variable (a : A) {X : Circuit.Tree (Option A)} (g : Gate (boundary a X) (boundary a X))

/-- With charges assigned by component name, cabling acts by the elementary shear. -/
theorem form_slide_named (W : Compiled g) (W' : Compiled (slid a g))
    (t : ℤ) (hw : W.Writhe) (hw' : W'.Writhe) (x : Option A → ℝ) :
    (W'.framed (sliding a X) (t - 1)).form (x ∘ W'.mark) =
      (W.framed (first a X) t).form (shear a x ∘ W.mark) := by
  rw [W'.form_named hw', W.form_named hw, writhe_slid, Int.cast_sub, Int.cast_one]
  change _ + x (some a) ^ 2 + ((t : ℝ) - 1) * x (some a) ^ 2 =
    _ + (t : ℝ) * x (some a) ^ 2
  ring

/-- The change of charge variables on the actual cycles of the two closures. -/
theorem form_slide (h : Names g) (W : Compiled g) (W' : Compiled (slid a g))
    (t : ℤ) (hw : W.Writhe) (hw' : W'.Writhe) (x : Crossing.Cycle W'.word → ℝ) :
    (W'.framed (sliding a X) (t - 1)).form x =
      (W.framed (first a X) t).form
        (change a (W.names h) (W'.names (slid_names a g h)) x) := by
  let e := W'.names (slid_names a g h)
  have hx : (x ∘ e.symm) ∘ W'.mark = x := by
    funext i
    exact congrArg x (e.symm_apply_apply i)
  have he := form_slide_named a g W W' t hw hw' (x ∘ e.symm)
  erw [hx] at he
  exact he

end UMTC.Slide
