module

public import UMTC.Markov.Presentation
public import UMTC.Surgery.Signature
import UMTC.Markov.Writhe
import UMTC.Blowup.Form

/-!
# Writhe of the stabilization crossing

The two rightmost strands carry the same weight at the added crossing,
which therefore contributes its sign times the square of that weight.
-/

public section

noncomputable section

open scoped Classical
open UMTC.Compiler UMTC.Crossing

namespace UMTC.Markov

variable {n : ℕ} (w : List (Crossing (n+1))) (neg : Bool)
  (x : Crossing.Cycle w → ℝ)

private theorem extended_invariant :
    let y := (x ∘ stabilizedCycles w neg) ∘ cycle (stabilizeWord w neg)
    y ∘ (permutation (w.map Word.extend)).symm = y := by
  intro y
  funext i
  obtain ⟨i, rfl⟩ := (permutation (w.map Word.extend)).surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  change y i = y ((Word.mk w).snoc.perm i)
  induction i using Fin.lastCases with
  | last => rw [Word.perm_snoc_last]
  | cast i =>
    rw [Word.perm_snoc_castSucc]
    simp only [y, Function.comp_apply, stabilizedCycles_castSucc]
    exact congrArg x (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_right)

private theorem writhe_last :
    writhe [Detection.last n neg] ((x ∘ stabilizedCycles w neg) ∘ cycle (stabilizeWord w neg)) =
      ∑ k, (shift w neg k : ℝ) * x k ^ 2 := by
  let y := (x ∘ stabilizedCycles w neg) ∘ cycle (stabilizeWord w neg)
  change (if neg then (-1 : ℝ) else 1) * y (Fin.last n).castSucc * y (Fin.last (n+1)) + 0 = _
  rw [Finset.sum_eq_single (cycle w (Fin.last n))]
  · simp only [y, Function.comp_apply, stabilizedCycles_castSucc, stabilizedCycles_last,
      add_zero, shift, ite_true, sign, apply_ite Int.cast, Int.cast_neg, Int.cast_one, sq, mul_assoc]
  · intro k _ hk
    simp [shift, hk]
  · simp

/-- Stabilization adds the self-writhe of the rightmost component. -/
theorem writhe_stabilize :
    writhe (stabilizeWord w neg) ((x ∘ stabilizedCycles w neg) ∘ cycle (stabilizeWord w neg)) =
      writhe w (x ∘ cycle w) + ∑ k, (shift w neg k : ℝ) * x k ^ 2 := by
  let y := (x ∘ stabilizedCycles w neg) ∘ cycle (stabilizeWord w neg)
  have hy : y ∘ Fin.castSucc = x ∘ cycle w := by
    funext i
    exact congrArg x (stabilizedCycles_castSucc w neg i)
  change writhe (w.map Word.extend ++ [Detection.last n neg]) y = _
  rw [writhe_append, writhe_extend, hy, extended_invariant w neg x, writhe_last]

end UMTC.Markov
