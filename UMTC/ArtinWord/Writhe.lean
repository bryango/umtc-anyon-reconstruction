module

public import UMTC.Compiler.Pure

/-!
# Weighted writhe of a parenthesized braid

Weights follow the strands. In a block crossing each strand in one
block crosses every strand in the other block, so the contribution
is the signed product of the two sums of weights.
-/

@[expose] public section

noncomputable section

namespace UMTC.Circuit.Gate

variable {A : Type}

/-- The weighted sum of the signed crossings between the through strands. -/
def writhe : {X Y : Tree A} → Gate X Y → (X.Port → ℝ) → ℝ
  | _, _, .seq f g, x => f.writhe x + g.writhe (x ∘ f.perm.symm)
  | _, _, .par f g, x => f.writhe (x ∘ Sum.inl) + g.writhe (x ∘ Sum.inr)
  | _, _, .over X Y, x =>
    (∑ i : X.Port, x (.inl i)) * (∑ j : Y.Port, x (.inr j))
  | _, _, .under X Y, x =>
    -((∑ i : X.Port, x (.inl i)) * (∑ j : Y.Port, x (.inr j)))
  | _, _, _, _ => 0

end UMTC.Circuit.Gate
