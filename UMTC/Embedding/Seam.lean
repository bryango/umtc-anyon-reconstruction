module

public import UMTC.Embedding.Interval
public import UMTC.Embedding.Circle
import Mathlib.Tactic.Tauto

/-!
# Shared endpoints on a parametrized circle

Closing the time interval joins its last edge to its first.
This also describes a cycle with just one edge.
-/

@[expose] public section

namespace UMTC.Embedding

variable {n : ℕ}

private theorem next_val_iff (i j : Fin n) :
    (i.val + 1) % n = j.val ↔ i.val + 1 = j.val ∨ i.val + 1 = n ∧ j.val = 0 := by
  rcases (show i.val + 1 ≤ n from i.isLt).eq_or_lt with hi | hi
  · rw [hi, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt hi]
    omega

/-- Two times on the circle agree exactly at identical parameters
or at the common endpoint of consecutive edges in cyclic order. -/
theorem wrap_slot_eq_iff (i j : Fin n) (t u : Time) :
    wrap (slot i t) = wrap (slot j u) ↔ (i = j ∧ t = u) ∨
      ((i.val + 1) % n = j.val ∧ t = 1 ∧ u = 0) ∨
      ((j.val + 1) % n = i.val ∧ u = 1 ∧ t = 0) := by
  rw [wrap_eq_iff, slot_eq_iff, slot_eq_zero, slot_eq_one, slot_eq_one, slot_eq_zero,
    next_val_iff, next_val_iff]
  tauto

end UMTC.Embedding
