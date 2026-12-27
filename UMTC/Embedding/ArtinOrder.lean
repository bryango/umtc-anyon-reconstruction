module

public import UMTC.Embedding.ArtinEvents
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The order of strands and the parity of crossings

Record the ordered pairs of strands from two families by a weighted count.
At a crossing only the two adjacent strands exchange their order,
so the successive changes telescope along the braid.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ}

/-- The weighted number of ordered pairs, with the first strand on the left. -/
def orderPair (x y : Fin n → ℤ) : ℤ := ∑ i, ∑ j, if i < j then x i * y j else 0

private theorem unchanged_order (g : Crossing n) (i j : Fin n)
    (h : ¬ (i = left g ∧ j = right g)) (k : ¬ (i = right g ∧ j = left g)) :
    g.swap i < g.swap j ↔ i < j := by
  have ha : (right g).val = (left g).val + 1 := rfl
  change Equiv.swap (left g) (right g) i < Equiv.swap (left g) (right g) j ↔ i < j
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem orderPair_reindex (g : Crossing n) (x y : Fin n → ℤ) :
    orderPair (x ∘ g.swap) (y ∘ g.swap) =
      ∑ i, ∑ j, if g.swap i < g.swap j then x i * y j else 0 := by
  symm
  refine Fintype.sum_equiv g.swap _ _ fun i => ?_
  refine Fintype.sum_equiv g.swap _ _ fun j => ?_
  simp only [Function.comp_apply, swap_swap]

/-- Only the exchanged pair contributes to the change in the ordered count. -/
theorem orderPair_swap (g : Crossing n) (x y : Fin n → ℤ) :
    orderPair x y - orderPair (x ∘ g.swap) (y ∘ g.swap) =
      x (left g) * y (right g) - x (right g) * y (left g) := by
  rw [orderPair_reindex, orderPair]
  have hlt : left g < right g := Nat.lt_succ_self _
  have he (i j : Fin n) :
      (if i < j then x i * y j else 0) - (if g.swap i < g.swap j then x i * y j else 0) =
      (if i = left g ∧ j = right g then x i * y j else 0) -
        (if i = right g ∧ j = left g then x i * y j else 0) := by
    by_cases h : i = left g ∧ j = right g
    · obtain ⟨rfl, rfl⟩ := h
      simp [swap_left, swap_right, hlt, hlt.ne, hlt.not_gt]
    by_cases k : i = right g ∧ j = left g
    · obtain ⟨rfl, rfl⟩ := k
      simp [swap_left, swap_right, hlt, hlt.ne, hlt.not_gt]
    simp [unchanged_order g i j h k, h, k]
  simp only [← Finset.sum_sub_distrib, he]
  simp [Finset.sum_sub_distrib, ite_and]

/-- Summing changes over all stages depends only on the initial and final orders. -/
theorem orderPair_word (w : List (Crossing n)) (x y : Fin n → ℤ) :
    (∑ k : Fin w.length, (x (fromLeft w k) * y (fromRight w k) -
      x (fromRight w k) * y (fromLeft w k))) =
    orderPair x y -
      orderPair (x ∘ (Crossing.permutation w).symm) (y ∘ (Crossing.permutation w).symm) := by
  induction w generalizing x y with
  | nil => simp [Crossing.permutation]
  | cons g w ih =>
    erw [Fin.sum_univ_succ (n := w.length)]
    change x (left g) * y (right g) - x (right g) * y (left g) +
      (∑ k : Fin w.length, ((x ∘ g.swap) (fromLeft w k) * (y ∘ g.swap) (fromRight w k) -
        (x ∘ g.swap) (fromRight w k) * (y ∘ g.swap) (fromLeft w k))) = _
    rw [← orderPair_swap g, ih (x ∘ g.swap) (y ∘ g.swap), sub_add_sub_cancel]
    rfl

end UMTC.Embedding.Artin
