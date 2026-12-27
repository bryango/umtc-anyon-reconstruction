module

public import UMTC.Embedding.ArtinPasses
public import UMTC.Embedding.ArtinMatrix

/-!
# Blackboard framing measured on a radial push-off

Count signed crossings at which one core passes above the radial
parallel of a second core. The off-diagonal counts are the directed
crossing entries of the two components. On the diagonal one obtains
the writhe of the original component, with each self-crossing counted once.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open UMTC.Embedding.Artin
open scoped Classical

variable (b : FramedBraid)

private theorem above_cycle (k : Fin b.word.length) :
    Crossing.cycle b.word (above b.word k) = b.over k := by
  rw [above, high, over, crossingSign_eq]
  split <;> simp [leftCycle, rightCycle, fromLeft, fromRight]

private theorem below_cycle (k : Fin b.word.length) :
    Crossing.cycle b.word (below b.word k) = b.under k := by
  rw [below, low, under, crossingSign_eq]
  split <;> simp [leftCycle, rightCycle, fromLeft, fromRight]

/-- The signed overcrossing count with a parallel copy at displacement δ. -/
def parallelCount (δ : Offset) (c d : Crossing.Cycle b.word) : ℤ :=
  ∑ p : Pass δ b.word,
    if Crossing.cycle b.word p.val.1 = c ∧ Crossing.cycle b.word p.val.2.1 = d
    then passSign δ b.word p else 0

theorem parallelCount_eq (δ : Offset) (c d : Crossing.Cycle b.word) :
    b.parallelCount δ c d = b.crossingEntry c d := by
  symm
  refine Fintype.sum_equiv (passEquiv δ b.word) _ _ fun k => ?_
  rw [passSign_eq]
  change b.overpass k c d =
    if Crossing.cycle b.word (above b.word k) = c ∧ Crossing.cycle b.word (below b.word k) = d
    then crossingSign b.word k else 0
  rw [above_cycle, below_cycle, overpass]

theorem radial_blackboard (δ : Offset) (c : Crossing.Cycle b.word) :
    b.parallelCount δ c c = b.blackboard c :=
  (b.parallelCount_eq δ c c).trans (b.crossingEntry_self c)

end UMTC.FramedBraid
