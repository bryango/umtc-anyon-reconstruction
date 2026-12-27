module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Geometric braids

At each time the points of the configuration in the plane are distinct.
The endpoint permutation specifies which strand follows which on closing.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

abbrev Time := ↥unitInterval
abbrev Plane := ℝ × ℝ

structure Braid {ι : Type} (σ : Equiv.Perm ι) where
  strand : ι → Time → Plane
  continuous : ∀ i, Continuous (strand i)
  ends : ∀ i, strand i 1 = strand (σ i) 0
  injective : ∀ t, Function.Injective (fun i => strand i t)

end UMTC.Embedding
