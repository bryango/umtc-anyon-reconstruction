module

public import UMTC.Embedding.ArtinFraming
public import UMTC.Embedding.ArtinEntries
public import UMTC.Embedding.ArtinOrder
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The symmetric integral linking matrix of a closed braid

The two directed sums of overcrossings differ by the net change
of the order of the two colors. Closing the braid makes that change
zero. Consequently the usual half-sum over all mutual crossings is an
integer, and the diagonal of the surgery matrix is the absolute framing.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open UMTC.Embedding.Artin
open scoped Classical

variable (b : FramedBraid)

private def mark (c : Crossing.Cycle b.word) (i : Fin b.strands) : ℤ :=
  if Crossing.cycle b.word i = c then 1 else 0

private theorem mark_closes (c : Crossing.Cycle b.word) :
    b.mark c ∘ (Crossing.permutation b.word).symm = b.mark c := by
  funext i
  have h : Crossing.cycle b.word ((Crossing.permutation b.word).symm i) =
      Crossing.cycle b.word i :=
    Quotient.sound (Equiv.Perm.SameCycle.rfl.symm_apply_left)
  simp only [Function.comp_apply, mark, h]

private theorem overpass_sub (k : Fin b.word.length) (c d : Crossing.Cycle b.word) :
    b.overpass k c d - b.overpass k d c =
      b.mark c (fromLeft b.word k) * b.mark d (fromRight b.word k) -
      b.mark c (fromRight b.word k) * b.mark d (fromLeft b.word k) := by
  simp only [overpass, over, under, mark, leftCycle, rightCycle, crossingSign_eq]
  split_ifs <;> grind

/-- For any two components the signed overcrossings equal the signed undercrossings. -/
theorem crossingEntry_symm (c d : Crossing.Cycle b.word) :
    b.crossingEntry c d = b.crossingEntry d c := by
  apply sub_eq_zero.mp
  rw [crossingEntry, crossingEntry, ← Finset.sum_sub_distrib]
  simp only [overpass_sub, orderPair_word, mark_closes, sub_self]

/-- For distinct components the usual two-sided signed count is twice
the integer linking number. -/
theorem twice_linkingEntry (c d : Crossing.Cycle b.word) (h : c ≠ d) :
    2 * b.linkingEntry c d =
      ∑ k : Fin b.word.length, if (b.leftCycle k = c ∧ b.rightCycle k = d) ∨
        (b.leftCycle k = d ∧ b.rightCycle k = c) then crossingSign b.word k else 0 := by
  rw [linkingEntry, ite_eq_right h, add_zero, two_mul]
  conv => lhs; rhs; rw [crossingEntry_symm]
  rw [crossingEntry, crossingEntry, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold overpass over under
  split_ifs <;> grind

/-- Integer matrix of the closed framed link in the cycle basis. -/
def linkingMatrix : Matrix (Crossing.Cycle b.word) (Crossing.Cycle b.word) ℤ :=
  Matrix.of b.linkingEntry

theorem linkingMatrix_symmetric : b.linkingMatrix.IsSymm := by
  ext c d
  change b.linkingEntry d c = b.linkingEntry c d
  by_cases h : c = d
  · rw [h]
  · rw [linkingEntry, linkingEntry, ite_eq_right h, ite_eq_right (Ne.symm h), crossingEntry_symm]

theorem linkingMatrix_diag (c : Crossing.Cycle b.word) :
    b.linkingMatrix c c = b.link.framing c := b.linkingEntry_self c

/-- The signature used in the surgery sum is the signature of this matrix,
including when the form is degenerate. -/
theorem signature_linkingMatrix : b.signature =
    Linking.signature (fun _ => True) (fun x : Crossing.Cycle b.word → ℝ =>
      ∑ c, ∑ d, (b.linkingMatrix c d : ℝ) * x c * x d) :=
  congrArg (Linking.signature (fun _ => True)) (funext b.form_linkingEntry)

end UMTC.FramedBraid
