module

public import UMTC.ArtinWord.Compilation
public import UMTC.Blowup.Basic
public import UMTC.Markov.Generators
public import UMTC.Slide.Move
public import UMTC.Filling.Realization

/-!
# The surgery calculus in closed braid form

The generators are the framed Markov moves, adjoining a split unit-framed
unknot, and band sum with a diagram parallel of a different component.
In the last move the first two strands meet the band. The parallel runs
along the whole second component, including all its visits to the cut.
The words on both sides are obtained by resolving block crossings.
-/

@[expose] public section

noncomputable section

namespace UMTC.Kirby

open Circuit Slide

/-- Elementary diagram changes for a framed surgery. The extra twist on
the first component compensates for the positive joining crossing. -/
inductive Move : FramedBraid → FramedBraid → Prop where
  | markov {b d : FramedBraid} (h : Markov.Move b d) : Move b d
  | blowup (b : FramedBraid) (p : ℤ) (hp : p = 1 ∨ p = -1) : Move (b.addUnknot p) b
  | slide {A : Type} [Fintype A] (a : A) {X : Circuit.Tree (Option A)}
      (g : Gate (boundary a X) (boundary a X)) (labels : Names g) (hg : g.Pure) (t : ℤ) :
      Move (hg.artinFramed (first a X) t)
        ((slid_pure a hg).artinFramed (sliding a X) (t - 1))

/-- Finite chains, allowing either direction of every move. -/
abbrev Equivalent := Relation.EqvGen Move

/-- The completeness direction of the surgery calculus in closed braid form.
Only the topology of the fillings and the diagram moves enter this statement. -/
def Complete : Prop :=
  ∀ (b : FramedBraid) (s : b.Smoothing) (d : FramedBraid) (t : d.Smoothing),
    s.manifold.OrientedDiffeomorphic t.manifold → Equivalent b d

/-- The combinatorial surgery class of a diagram. -/
abbrev SurgeryClass := Quotient (Relation.EqvGen.setoid Move)

def ofBraid (b : FramedBraid) : SurgeryClass := Quotient.mk _ b

theorem ofBraid_eq_iff (b d : FramedBraid) : ofBraid b = ofBraid d ↔ Equivalent b d :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem of_markov {b d : FramedBraid} (h : Markov.Equivalent b d) : Equivalent b d := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.markov h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

end UMTC.Kirby
