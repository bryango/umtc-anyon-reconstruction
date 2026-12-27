module

public import UMTC.Blowup.Basic
public import UMTC.Blowup.Index

/-!
# Surgery form of a split union with a framed unknot

A straight strand contributes no crossings. The only new term in the
linking form is its framing times the square of its coordinate.
-/

public section

noncomputable section

namespace UMTC

open Blowup Compiler
open scoped Classical

namespace Crossing

variable {n : ℕ}

/-- Propagation of the original strand weights is independent of the last strand. -/
theorem writhe_extend (w : List (Crossing n)) (x : Fin (n+1) → ℝ) :
    writhe (w.map Word.extend) x = writhe w (x ∘ Fin.castSucc) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    have h : (x ∘ (Word.extend g).swap) ∘ Fin.castSucc = (x ∘ Fin.castSucc) ∘ g.swap := by
      funext i
      exact congrArg x (Word.perm_snoc_castSucc (.mk [g]) i)
    simp only [List.map_cons, writhe, ih, h]
    rfl

theorem writhe_zero (w : List (Crossing n)) : writhe w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have h : (0 : Fin n → ℝ) ∘ g.swap = 0 := rfl
    simp [writhe, h, ih]

end Crossing

namespace FramedBraid

variable (b : FramedBraid) (p : ℤ)

theorem form_zero : b.form 0 = 0 := by
  have h : (0 : Crossing.Cycle b.word → ℝ) ∘ Crossing.cycle b.word = 0 := rfl
  simp [form, h, Crossing.writhe_zero]

/-- Orthogonal splitting of the surgery form for an arbitrary integer framing. -/
theorem form_addUnknot (x : Crossing.Cycle (b.addUnknot p).word → ℝ) :
    (b.addUnknot p).form x =
      b.form (fun i => x ((components b.word).symm (.inl i))) +
        (p : ℝ) * x ((components b.word).symm (.inr ())) ^ 2 := by
  have h : (x ∘ Crossing.cycle (b.addUnknot p).word) ∘ Fin.castSucc =
      (fun i => x ((components b.word).symm (.inl i))) ∘ Crossing.cycle b.word := by
    funext i
    exact congrArg x ((components b.word).eq_symm_apply.mpr (components_castSucc b.word i))
  unfold form
  erw [Crossing.writhe_extend b.word, h, ← (components b.word).symm.sum_comp,
    Fintype.sum_sum_type, ← add_assoc]
  simp only [addUnknot_framing, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]

/-- A split unknot contributes the sign of its integer framing. -/
theorem signature_addUnknot_general :
    (b.addUnknot p).signature = b.signature + p.sign :=
  signature_block_general (components b.word) _ _ p b.form_zero (b.form_addUnknot p)

/-- A split unit-framed unknot changes the signature by its sign. -/
theorem signature_addUnknot (hp : p = 1 ∨ p = -1) :
    (b.addUnknot p).signature = b.signature + p :=
  signature_block (components b.word) _ _ p b.form_zero hp (b.form_addUnknot p)

end FramedBraid

end UMTC
