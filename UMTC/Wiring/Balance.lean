module

public import UMTC.Wiring.Shapes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Matching the auxiliary pairs

Replace each triple by the auxiliary pair carrying its third charge.
The two sides of any block then have the same multiset of pairs.
The change of weight from this replacement also agrees globally,
since the matching identifies each triple and its charge.
-/

public section

open scoped Classical

namespace UMTC.Wiring

variable {A I : Type}

private theorem sum_bundle {K : Type} (w : K → ℤ) :
    ∀ {n : ℕ} (W : Fin n → Circuit.Tree K),
      ((leaves (bundle W)).map w).sum = ∑ k, ((leaves (W k)).map w).sum
  | 0, _ => by simp [bundle, leaves]
  | n + 1, W => by
    rw [bundle, leaves, List.map_append, List.sum_append, Fin.sum_univ_succ, sum_bundle w]

private def correction (w : Tag A I → ℤ) (t : Channel A) (i : I) : ℤ :=
  w (.triple t i) - w (.aux t.2.2)

private theorem block_balance (w : Tag A I → ℤ) (t : Block.Signed A)
    (p : Fin ((Block.sig A).signed.pos t) → I) (q : Fin ((Block.sig A).signed.neg t) → I) :
    ((leaves (front t p)).map w).sum - (∑ i, correction w (Block.source t i) (p i)) =
      ((leaves (back t q)).map w).sum - (∑ j, correction w (Block.target t j) (q j)) := by
  rcases t with ⟨t, sign⟩
  cases t <;> cases sign <;>
    first | erw [Fin.sum_univ_one, Fin.sum_univ_one] | erw [Fin.sum_univ_two, Fin.sum_univ_two]
  all_goals
    simp [front, back, sourceShape, targetShape, leaves, Block.source, Block.target,
      Block.positive, Block.negative, correction]
  all_goals ring

theorem balanced_sum (N : Network A) (w : Tag A (Out N.word) → ℤ) :
    ((leaves (inputs N)).map w).sum = ((leaves (outputs N)).map w).sum := by
  have h : (∑ p : Out N.word, correction w (src N.word p) p) =
      ∑ q : In N.word, correction w (tgt N.word q) (N.pair.symm q) := by
    refine Fintype.sum_equiv N.pair _ _ fun p => ?_
    rw [N.pair.symm_apply_apply, N.valid p]
  unfold inputs outputs
  rw [sum_bundle, sum_bundle]
  apply (sub_left_inj (a := ∑ p : Out N.word, correction w (src N.word p) p)).mp
  conv_rhs => rhs; rw [h]
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    block_balance w (N.word k) (fun i => ⟨k, i⟩) (fun j => N.pair.symm ⟨k, j⟩)

private theorem sum_count {K : Type} (k : K) (l : List K) :
    (l.map (fun i => if i = k then (1 : ℤ) else 0)).sum = l.count k := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.count_cons, ih, add_comm]

/-- Every input cable can be paired with an output of the same ordered type. -/
theorem balanced (N : Network A) : (leaves (inputs N)).Perm (leaves (outputs N)) := by
  apply List.perm_iff_count.mpr
  intro k
  apply Int.natCast_inj.mp
  rw [← sum_count, ← sum_count]
  exact balanced_sum N _

end UMTC.Wiring
