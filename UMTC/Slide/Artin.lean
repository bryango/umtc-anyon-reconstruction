module

public import UMTC.Slide.Diagram
public import UMTC.Slide.Components
public import UMTC.Slide.Unmarked

/-!
# A parallel Kirby slide on framed Artin closures

The two braid words are obtained by compiling the given diagram and its
parallel cable with the joining crossing. The second word has one fewer
framing twist on the sliding component. The remaining framings are the
ones induced by the diagrams.
-/

@[expose] public section

noncomputable section

open UMTC.Model UMTC.Circuit
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A : Type} (a : A) {X : Circuit.Tree (Option A)}
    (g : Gate (boundary a X) (boundary a X))

/-- The original strand of the Kirby component after cabling. -/
def originalCable (a : A) (X : Circuit.Tree (Option A)) :
    (flat (replacement a) (boundary a X)).Port :=
  .inl (.inr (.inr ()))

/-- Sliding preserves the value at every fixed coloring of the marked components.
The Kirby component can traverse the diagram any number of times. -/
theorem marked_slide (h : OneCable a g)
    (W : Compiled g) (W' : Compiled (slid a g)) (t : ℤ) (C : UMTC.Category)
    (ρ : A → C.Label) :
    (W.framed (first a X) t).marked C W.mark ρ =
    (W'.framed (sliding a X) (t - 1)).marked C W'.mark ρ := by
  have h' := cable_orbit a g (second a X) rfl h (exchange a X) (exchange_none a X)
    (originalCable a X) rfl
  rw [W.marked_eq (second a X) rfl h (first a X) a rfl t C ρ,
    W'.marked_eq (originalCable a X) rfl h' (sliding a X) a rfl (t - 1) C ρ,
    diagram_slide a g h ρ, ← mul_assoc, ← zpow_add₀ (C.coherent.modular.twist_ne (ρ a))]
  rfl

/-- Summing the remaining colors gives invariance of the normalized Kirby sum. -/
theorem braidSum_slide [Fintype A] (h : Names g)
    (W : Compiled g) (W' : Compiled (slid a g)) (t : ℤ) (C : UMTC.Category) :
    C.toData.braidSum (W.framed (first a X) t) =
    C.toData.braidSum (W'.framed (sliding a X) (t - 1)) := by
  have hc : OneCable a g := fun p hp => h.2 (second a X) p hp.symm
  rw [W.unmarked h, W'.unmarked (slid_names a g h)]
  exact congrArg (C.D⁻¹ * ·) (Finset.sum_congr rfl fun ρ _ =>
    congrArg (_ * ·) (marked_slide a g hc W W' t C ρ))

/-- A single pair of compiled words witnesses the identity for every choice
of category, before and after summing the remaining marked colors. -/
theorem parallel_slide [Fintype A] (hg : g.Pure) (h : Names g) :
    ∃ (W : Compiled g) (W' : Compiled (slid a g)), ∀ (t : ℤ) (C : UMTC.Category),
      (∀ ρ : A → C.Label, (W.framed (first a X) t).marked C W.mark ρ =
        (W'.framed (sliding a X) (t - 1)).marked C W'.mark ρ) ∧
      C.toData.braidSum (W.framed (first a X) t) =
        C.toData.braidSum (W'.framed (sliding a X) (t - 1)) := by
  obtain ⟨W⟩ := compile g hg
  obtain ⟨W'⟩ := compile _ (slid_pure a hg)
  have hc : OneCable a g := fun p hp => h.2 (second a X) p hp.symm
  exact ⟨W, W', fun t C => ⟨marked_slide a g hc W W' t C, braidSum_slide a g h W W' t C⟩⟩

end UMTC.Slide
