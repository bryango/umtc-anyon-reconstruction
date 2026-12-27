module

public import UMTC.Slide.Blackboard
public import UMTC.Markov.Classification

/-!
# Reconstruction from diagrams with blackboard framing

A single choice of blackboard representative works for every category.
Consequently the RT surgery weights of ordinary braid words, with all
framings supplied by the diagrams, determine the unitary ribbon category.
-/

public section

namespace UMTC.Markov

/-- Every framed braid has an ordinary word with the same RT surgery weight
in all unitary modular categories. -/
theorem exists_blackboard_word (b : FramedBraid) :
    ∃ (n : ℕ) (w : List (Crossing n)), Equivalent b ⟨n,w,0⟩ ∧
      ∀ C : UnitaryModularCategory, C.braidRT b = C.braidRT ⟨n,w,0⟩ := by
  obtain ⟨⟨n,w,f⟩, h, hf, _⟩ := exists_blackboard b
  change f = 0 at hf
  subst f
  exact ⟨n, w, h, fun C => braidRT_eq C h⟩

/-- Recognition by the surgery weights of braid words with blackboard framing. -/
theorem blackboard_classification (C D : UnitaryModularCategory) :
    (∀ (n : ℕ) (w : List (Crossing n)), C.braidRT ⟨n,w,0⟩ = D.braidRT ⟨n,w,0⟩) ↔
      Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  rw [← C.classification D]
  refine ⟨fun h b => ?_, fun h n w => h ⟨n,w,0⟩⟩
  obtain ⟨⟨n,w,f⟩, he, hf, _⟩ := exists_blackboard b
  change f = 0 at hf
  subst f
  exact (braidRT_eq C he).trans ((h n w).trans (braidRT_eq D he).symm)

end UMTC.Markov
