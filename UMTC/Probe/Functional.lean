module

public import UMTC.Probe.Walk
public import UMTC.Probe.Trace
public import UMTC.Circuit.Cycles

/-!
# Weighted closures of parenthesized braid expressions

Allow an arbitrary function of the visible strand colors inside the Kirby sum.
This also describes the effect of any subsequent tests on those colors.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit

variable {A : Type} {X : Tree A}

/-- The coloring of the test pair that survives the initial meridian. -/
def Tree.dualPair (C : UMTC.Category) (a : A) (u : C.Label) :
    (Tree.base a).Port → C.Label :=
  Sum.elim (fun _ => u) (fun _ => C.duality.dual u)

namespace Gate

variable (g : Gate X X)

/-- The closed Kirby evaluation with an extra function of the input colors. -/
def functional (C : UMTC.Category) (h : (X.Port → C.Label) → ℂ) : ℂ :=
  ∑ y : g.Cycle → C.Label, (∏ k, C.d (y k) / C.D) *
    (h (y ∘ g.cycle) * qtrace (X.color C (y ∘ g.cycle) ≫ g.eval (fun _ => generator C)))

theorem functional_one (C : UMTC.Category) : g.functional C (fun _ => 1) = g.raw C := by
  simp only [functional, raw, one_mul]

/-- Attach a vacuum pair that tests all occurrences of one name in the input. -/
def withProbe (a : A) :
    Gate ((Tree.base a).pair X) ((Tree.base a).pair X) :=
  (X.probe a).seq ((Gate.id (Tree.base a)).par g)

theorem withProbe_perm (a : A) :
    (g.withProbe a).perm = Equiv.sumCongr (Equiv.refl (Tree.base a).Port) g.perm := by
  rw [withProbe, perm, Tree.probe_perm, perm, perm]
  rfl

end Gate

end UMTC.Circuit
