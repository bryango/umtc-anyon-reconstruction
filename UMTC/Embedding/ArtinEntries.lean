module

public import UMTC.Embedding.Artin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Integer entries of the projected linking form

An oriented crossing contributes its sign to the entry with the overpassing
component as row and the underpassing component as column. The surgery
framing adds the prescribed extra twists on the diagonal.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open UMTC.Embedding.Artin
open scoped Classical

variable (b : FramedBraid)

/-- The component passing above the other, viewed along the braid axis. -/
def over (k : Fin b.word.length) : Crossing.Cycle b.word :=
  if crossingSign b.word k = 1 then b.leftCycle k else b.rightCycle k

def under (k : Fin b.word.length) : Crossing.Cycle b.word :=
  if crossingSign b.word k = 1 then b.rightCycle k else b.leftCycle k

/-- Counts an overpass from the row component to the column component. -/
def overpass (k : Fin b.word.length) (c d : Crossing.Cycle b.word) : ℤ :=
  if b.over k = c ∧ b.under k = d then crossingSign b.word k else 0

def crossingEntry (c d : Crossing.Cycle b.word) : ℤ :=
  ∑ k : Fin b.word.length, b.overpass k c d

/-- The integer matrix of the framed link, in the order of the cycles. -/
def linkingEntry (c d : Crossing.Cycle b.word) : ℤ :=
  b.crossingEntry c d + if c = d then b.framing c else 0

theorem crossingEntry_self (c : Crossing.Cycle b.word) :
    b.crossingEntry c c = b.blackboard c := by
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold overpass over under
  split <;> simp [and_comm]

theorem linkingEntry_self (c : Crossing.Cycle b.word) :
    b.linkingEntry c c = b.link.framing c := by
  rw [linkingEntry, crossingEntry_self, ite_eq_left rfl, link_framing]

private theorem overpass_weight (k : Fin b.word.length) (x : Crossing.Cycle b.word → ℝ) :
    (∑ c, ∑ d, (b.overpass k c d : ℝ) * x c * x d) =
      (crossingSign b.word k : ℝ) * x (b.leftCycle k) * x (b.rightCycle k) := by
  rw [Finset.sum_eq_single (b.over k)]
  · rw [Finset.sum_eq_single (b.under k)]
    · rw [overpass, ite_eq_left (And.intro rfl rfl)]
      unfold over under
      split
      · rfl
      · ring
    · intro d _ h
      simp [overpass, Ne.symm h]
    · simp
  · intro c _ h
    simp [overpass, Ne.symm h]
  · simp

theorem form_linkingEntry (x : Crossing.Cycle b.word → ℝ) :
    b.form x = ∑ c, ∑ d, (b.linkingEntry c d : ℝ) * x c * x d := by
  rw [form_eq_projection]
  simp only [linkingEntry, Int.cast_add, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [crossingEntry, Int.cast_sum, Finset.sum_mul]
    rw [← Fintype.sum_prod_type' (fun c d =>
      ∑ k, (b.overpass k c d : ℝ) * x c * x d), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    exact (b.overpass_weight k x).symm
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [pow_two, mul_assoc]
    · intro d _ hd
      simp [Ne.symm hd]
    · simp

end UMTC.FramedBraid
