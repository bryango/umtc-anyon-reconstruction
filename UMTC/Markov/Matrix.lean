module

public import UMTC.Markov.Invariance
public import UMTC.Blowup.Matrix

/-!
# The integral linking matrix under Markov moves

Polarization of the real linking form recovers each entry in the
component basis. The diagonal gives the absolute framing of each
component of the geometric closure.
-/

public section

noncomputable section

open UMTC.FramedBraid

namespace UMTC.Markov

variable {b d : FramedBraid} {e : Crossing.Cycle b.word ≃ Crossing.Cycle d.word}

/-- The component identification preserves every integer linking number
and every absolute framing. -/
theorem PreservesForm.linkingMatrix_eq (h : PreservesForm b d e)
    (i j : Crossing.Cycle b.word) :
    b.linkingMatrix i j = d.linkingMatrix (e i) (e j) := by
  have hv (c : Crossing.Cycle b.word) : basis (e c) ∘ e = basis c := by
    funext k
    by_cases hk : k = c
    · simp [basis, hk]
    · simp [basis, hk, e.injective.ne hk]
  have ha : (basis (e i) + basis (e j)) ∘ e = basis i + basis j :=
    congrArg₂ (· + ·) (hv i) (hv j)
  apply Int.cast_injective (α := ℝ)
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [← b.form_basis, ← d.form_basis, ← h, ← h, ← h, ha, hv, hv]

/-- For each component the blackboard and additional twists total
the same framing on both sides of a move. -/
theorem PreservesForm.framing_eq (h : PreservesForm b d e) (i : Crossing.Cycle b.word) :
    b.link.framing i = d.link.framing (e i) := by
  erw [← b.linkingMatrix_diag, ← d.linkingMatrix_diag, h.linkingMatrix_eq]

/-- The two linking matrices agree after reindexing the components. -/
theorem linkingMatrix_eq (h : Equivalent b d) :
    ∃ e : Crossing.Cycle b.word ≃ Crossing.Cycle d.word,
      ∀ i j, b.linkingMatrix i j = d.linkingMatrix (e i) (e j) := by
  obtain ⟨e, he⟩ := form_eq h
  exact ⟨e, he.linkingMatrix_eq⟩

/-- A sequence of framed Markov moves preserves the absolute framings. -/
theorem framing_eq (h : Equivalent b d) :
    ∃ e : Crossing.Cycle b.word ≃ Crossing.Cycle d.word,
      ∀ i, b.link.framing i = d.link.framing (e i) := by
  obtain ⟨e, he⟩ := form_eq h
  exact ⟨e, he.framing_eq⟩

end UMTC.Markov
