module

public import UMTC.Blowup.Form
public import UMTC.Embedding.ArtinMatrix
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# The linking matrix of a split union

Polarization of the surgery form recovers the symmetric linking matrix.
An extra split component adds just its own framing to the diagonal.
-/

public section

noncomputable section

open UMTC.Blowup
open scoped Classical

namespace UMTC.FramedBraid

variable (b : FramedBraid)

/-- Coordinate vector of the component `c`. -/
@[expose] def basis {I : Type} (c i : I) : ℝ := if i = c then 1 else 0

private theorem polarize (x y : Crossing.Cycle b.word → ℝ) :
    b.form (x + y) - b.form x - b.form y =
      (∑ i, ∑ j, (b.linkingMatrix i j : ℝ) * x i * y j) +
       ∑ i, ∑ j, (b.linkingMatrix i j : ℝ) * y i * x j := by
  simp only [form_linkingEntry, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Pi.add_apply, linkingMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem cross_basis (c d : Crossing.Cycle b.word) :
    (∑ i, ∑ j, (b.linkingMatrix i j : ℝ) * basis c i * basis d j) =
      (b.linkingMatrix c d : ℝ) := by
  simp [basis, mul_ite]

/-- Polarization at two basis vectors recovers the corresponding entry. -/
theorem form_basis (c d : Crossing.Cycle b.word) :
    b.form (basis c + basis d) - b.form (basis c) - b.form (basis d) =
      2 * (b.linkingMatrix c d : ℝ) := by
  rw [polarize, cross_basis, cross_basis, b.linkingMatrix_symmetric.apply c d, two_mul]

/-- In the original component basis followed by the new unknot,
the surgery matrix is the direct sum with the one-by-one framing matrix. -/
theorem linkingMatrix_addUnknot (p : ℤ) (c d : Crossing.Cycle b.word ⊕ Unit) :
    (b.addUnknot p).linkingMatrix ((components b.word).symm c) ((components b.word).symm d) =
      (Matrix.fromBlocks b.linkingMatrix 0 0 (fun _ _ : Unit => p)) c d := by
  let e := (components b.word).symm
  apply Int.cast_injective (α := ℝ)
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  erw [← form_basis, form_addUnknot, form_addUnknot, form_addUnknot]
  let proj (a : Crossing.Cycle b.word ⊕ Unit) := fun i => basis (e a) (e (.inl i))
  let last (a : Crossing.Cycle b.word ⊕ Unit) := basis (e a) (e (.inr ()))
  change b.form (proj c + proj d) + (p : ℝ) * (last c + last d) ^ 2 -
    (b.form (proj c) + (p : ℝ) * last c ^ 2) -
    (b.form (proj d) + (p : ℝ) * last d ^ 2) = _
  have old (a : Crossing.Cycle b.word) : proj (.inl a) = basis a := by
    funext i
    simp [proj, basis]
  have fresh : proj (.inr ()) = 0 := by
    funext i
    simp [proj, basis]
  have old_last (a : Crossing.Cycle b.word) : last (.inl a) = 0 := by
    simp [last, basis]
  have fresh_last : last (.inr ()) = 1 := by simp [last, basis]
  rcases c with c|c <;> rcases d with d|d <;>
    simp only [old, old_last, fresh, fresh_last, b.form_zero, add_zero, zero_add]
  · change _ = 2 * (b.linkingMatrix c d : ℝ)
    simpa using b.form_basis c d
  · change _ = 2 * ((0 : ℤ) : ℝ)
    ring
  · change _ = 2 * ((0 : ℤ) : ℝ)
    ring
  · change _ = 2 * (p : ℝ)
    ring

end UMTC.FramedBraid
