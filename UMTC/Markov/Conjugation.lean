module

public import UMTC.Markov.Presentation
public import UMTC.Markov.Color
import UMTC.Calculus.Trace

/-!
# The first Markov move

Slide the color projections through the initial braid and use cyclicity
of the ribbon trace. For conjugation the resulting adjacent inverse words
cancel by unitarity.
-/

public section

noncomputable section

open CategoryTheory TauCeti UMTC.Model UMTC.Crossing

namespace UMTC.Markov

variable (C : UMTC.Category) {n : ℕ}

theorem closedBraid_rotate (u v : List (Crossing n)) (x : Fin n → C.Label) :
    closedBraid C (v ++ u) (x ∘ permutation v) = closedBraid C (u ++ v) x := by
  rw [closedBraid, closedBraid, eval_append, eval_append, ← CategoryTheory.Category.assoc,
    color_slide, CategoryTheory.Category.assoc, qtrace_cyclic,
    CategoryTheory.Category.assoc]

theorem closedBraid_conjugate (w u : List (Crossing n)) (x : Fin n → C.Label) :
    closedBraid C (conjugateWord w u) (x ∘ permutation u) = closedBraid C w x := by
  rw [closedBraid, closedBraid, conjugateWord, eval_append, eval_append,
    CategoryTheory.Category.assoc (braidMapWord C u), ← CategoryTheory.Category.assoc,
    color_slide, CategoryTheory.Category.assoc, qtrace_cyclic, eval_inverseWord,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    (eval_unitary u C).dagger_hom_id, CategoryTheory.Category.comp_id]

/-- Changing the cut preserves the sum with the component framings transported. -/
theorem braidSum_rotate (u v : List (Crossing n)) (f : Crossing.Cycle (u ++ v) → ℤ) :
    C.toData.braidSum (rotate u v f) = C.toData.braidSum ⟨n,u ++ v,f⟩ := by
  apply braidSum_transport
  intro x
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
  exact closedBraid_rotate C u v (x ∘ cycle (u ++ v))

/-- Conjugation by any braid preserves the uncorrected Kirby sum. -/
theorem braidSum_conjugate (w u : List (Crossing n)) (f : Crossing.Cycle w → ℤ) :
    C.toData.braidSum (conjugate w u f) = C.toData.braidSum ⟨n,w,f⟩ := by
  apply braidSum_transport
  intro x
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
  exact closedBraid_conjugate C w u (x ∘ cycle w)

end UMTC.Markov
