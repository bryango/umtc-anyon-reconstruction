module

public import UMTC.Circuit.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Names of link components

A name labels each component of a closure exactly once when every name
occurs and all of its occurrences form a single permutation cycle.
-/

@[expose] public section

open UMTC.Circuit

namespace UMTC.Slide

def Names {A : Type} {Y : Circuit.Tree (Option A)} (g : Gate Y Y) : Prop :=
  Function.Surjective Y.name ∧
    ∀ p q, Y.name p = Y.name q → Equiv.Perm.SameCycle g.perm p q

end UMTC.Slide
