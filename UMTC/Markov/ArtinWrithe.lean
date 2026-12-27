module

public import UMTC.Markov.Artin
import UMTC.Markov.ArtinPermutation

/-!
# The crossing form respects the Artin relations

For the three-strand relation each pair of strand weights occurs once
on either side. Independent crossings add in either order, and opposite
crossings of the same two strands cancel.
-/

public section

noncomputable section

open UMTC.Crossing UMTC.Compiler

namespace UMTC.Markov

variable {n : ℕ}

private theorem writhe_cancel (g : Crossing n) (x : Fin n → ℝ) :
    writhe [g, inverseCrossing g] x = writhe [] x := by
  rcases g with ⟨l,r,h,_ | _⟩ <;> simp [writhe, inverseCrossing, Crossing.swap, mul_comm]

private theorem writhe_far (g : Crossing n) (neg : Bool) (x : Fin (n+2) → ℝ) :
    writhe [Word.extend (Word.extend g), endCross n neg] x =
      writhe [endCross n neg, Word.extend (Word.extend g)] x := by
  let a : Fin n := ⟨g.left, by have := g.width; omega⟩
  let b : Fin n := ⟨g.left+1, by have := g.width; omega⟩
  let f := Word.extend (Word.extend g)
  let h := endCross n neg
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  let s : ℝ := if g.inverse then -1 else 1
  let t : ℝ := if neg then -1 else 1
  change s * x a.castSucc.castSucc * x b.castSucc.castSucc +
      (t * x (f.swap i) * x (f.swap j) + 0) =
    t * x i * x j +
      (s * x (h.swap a.castSucc.castSucc) * x (h.swap b.castSucc.castSucc) + 0)
  simp only [f, h, i, j, swap_extend_castSucc, swap_extend_last, swap_endCross_castSucc_castSucc,
    add_zero]
  rw [add_comm]

private theorem writhe_penult (w : List (Crossing (n+3))) (x : Fin (n+3) → ℝ) :
    writhe (penult n :: w) x = x (Fin.last n).castSucc.castSucc *
      x (Fin.last (n+1)).castSucc + writhe w (x ∘ (penult n).swap) := by
  change (1 : ℝ) * _ * _ + _ = _
  rw [one_mul]
  rfl

private theorem writhe_finalCross (w : List (Crossing (n+3))) (x : Fin (n+3) → ℝ) :
    writhe (finalCross n :: w) x = x (Fin.last (n+1)).castSucc *
      x (Fin.last (n+2)) + writhe w (x ∘ (finalCross n).swap) := by
  change (1 : ℝ) * _ * _ + _ = _
  rw [one_mul]
  rfl

private theorem writhe_yang (n : ℕ) (x : Fin (n+3) → ℝ) :
    writhe (yangLeft n) x = writhe (yangRight n) x := by
  rw [yangLeft, yangRight, writhe_penult, writhe_finalCross, writhe_penult,
    writhe_finalCross, writhe_penult, writhe_finalCross]
  simp only [writhe, Function.comp_apply, penult, finalCross,
    swap_extend_castSucc, swap_extend_last, swap_endCross_castSucc_castSucc,
    swap_endCross_castSucc, swap_endCross_last, add_zero]
  ac_rfl

/-- The weighted sum of signed crossings is unchanged by each Artin relation. -/
theorem Artin.writhe {u v : List (Crossing n)} (h : Artin u v) (x : Fin n → ℝ) :
    Crossing.writhe u x = Crossing.writhe v x := by
  induction h with
  | cancel g => exact writhe_cancel g x
  | far g neg => exact writhe_far g neg x
  | yang n => exact writhe_yang n x
  | extend h ih => rw [writhe_extend, writhe_extend, ih]
  | inside u t h ih =>
    simp only [writhe_append, perm_append, ih, h.perm]

end UMTC.Markov
