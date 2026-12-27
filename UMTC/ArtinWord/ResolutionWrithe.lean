module

public import UMTC.ArtinWord.Resolution
public import UMTC.ArtinWord.Writhe

/-!
# Weighted writhe under resolution of block crossings

Each split distributes a product of sums over the strands of one block.
The intermediate permutations carry the original weights to the next
crossing, independently of the sign.
-/

public section

open UMTC.Circuit

namespace UMTC.ArtinWord

variable {A : Type} {X Y : Circuit.Tree A}

private theorem sum_ports (X Y : Circuit.Tree A) (x : (Circuit.Tree.pair X Y).Port → ℝ) :
    (∑ i, x i) = (∑ i : X.Port, x (.inl i)) + ∑ j : Y.Port, x (.inr j) :=
  Fintype.sum_sum_type x

/-- The resolved crossing contributes the signed product of the total block weights. -/
theorem block_writhe (neg : Bool) (X Y : Circuit.Tree A) (x : (Circuit.Tree.pair X Y).Port → ℝ) :
    (block neg X Y).gate.writhe x =
      if neg then -((∑ i : X.Port, x (.inl i)) * (∑ j : Y.Port, x (.inr j)))
      else (∑ i : X.Port, x (.inl i)) * (∑ j : Y.Port, x (.inr j)) := by
  induction X with
  | empty =>
    let : IsEmpty (Circuit.Tree.empty (A := A)).Port := inferInstanceAs (IsEmpty Empty)
    simp [block, Flat.gate, Gate.writhe]
  | pair X X' hx hx' =>
    rw [block]
    simp only [splitLeft, Flat.gate, Gate.writhe, Gate.perm, block_perm, hx, hx', zero_add,
      add_zero, sum_ports]
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring!
  | leaf a =>
    rw [block]
    induction Y with
    | empty =>
      let : IsEmpty (Circuit.Tree.empty (A := A)).Port := inferInstanceAs (IsEmpty Empty)
      simp [blockLeaf, Flat.gate, Gate.writhe]
    | leaf b => cases neg <;> rfl
    | pair Y Y' hy hy' =>
      rw [blockLeaf]
      simp only [splitRight, Flat.gate, Gate.writhe, Gate.perm, blockLeaf_perm, hy, hy', zero_add,
        add_zero, sum_ports]
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring!

/-- Resolving all block crossings preserves the weighted writhe of the braid. -/
theorem resolve_writhe (g : Gate X Y) (h : g.Pure) (x : X.Port → ℝ) :
    (resolve g h).gate.writhe x = g.writhe x := by
  induction g with
  | id | left | right | unleft | unright | assoc | unassoc => rfl
  | over X Y => exact block_writhe false X Y x
  | under X Y => exact block_writhe true X Y x
  | meridian X => exact (show False from h).elim
  | seq f g hf hg =>
    rw [resolve, Flat.gate, Gate.writhe, hf h.1, hg h.2, resolve_perm, Gate.writhe]
  | par f g hf hg =>
    rw [resolve, Flat.gate, Gate.writhe, hf h.1, hg h.2, Gate.writhe]

end UMTC.ArtinWord
