module

public import UMTC.Braid.Definitions

/-!
# Transport of colors through a braid

At a crossing the two incident colors exchange places.
Deleting a spectator on the right preserves transport.
At the end of the word the cycle labels identify the colors on closing the braid.
-/

@[expose] public section

noncomputable section

namespace UMTC.Crossing

variable {α : Type*}

/-- The outgoing colors agree with the incoming colors along each strand. -/
def Tracks (l r : ℕ) (b : Bool) (x y : Fin (l + 2 + r) → α) : Prop :=
  ∀ i, y ((Crossing.mk l r rfl b).swap i) = x i

namespace Tracks

variable {l r : ℕ} {b : Bool}

section Spectator

variable {x y : Fin (l + 2 + (r + 1)) → α}

theorem init (h : Tracks l (r + 1) b x y) : Tracks l r b (Fin.init x) (Fin.init y) := by
  intro i
  unfold Fin.init swap
  rw [(Fin.castSucc_injective _).map_swap]
  exact h i.castSucc

theorem last (h : Tracks l (r + 1) b x y) :
    y (Fin.last (l + 2 + r)) = x (Fin.last (l + 2 + r)) := by
  have e := h (Fin.last (l + 2 + r))
  rw [swap, Equiv.swap_apply_of_ne_of_ne] at e
  · exact e
  all_goals simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega

end Spectator

variable {x y : Fin (l + 2) → α}

theorem «prefix» (h : Tracks l 0 b x y) : Fin.init (Fin.init y) = Fin.init (Fin.init x) := by
  funext i
  have e := h i.castSucc.castSucc
  rw [swap, Equiv.swap_apply_of_ne_of_ne] at e
  · exact e
  all_goals simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc]; omega

theorem penultimate (h : Tracks l 0 b x y) :
    Fin.init y (Fin.last l) = x (Fin.last (l + 1)) := by
  have e := h (Fin.last (l + 1))
  erw [swap, Equiv.swap_apply_right] at e
  exact e

theorem final (h : Tracks l 0 b x y) :
    y (Fin.last (l + 1)) = Fin.init x (Fin.last l) := by
  have e := h (Fin.last l).castSucc
  erw [swap, Equiv.swap_apply_left] at e
  exact e

end Tracks

/-- Closure identifies the endpoint of each strand with its starting cycle. -/
theorem cycle_permutation {n : ℕ} (w : List (Crossing n)) (i : Fin n) :
    cycle w (permutation w i) = cycle w i :=
  Quotient.sound (Equiv.Perm.SameCycle.refl (permutation w) i).apply_left

end UMTC.Crossing
