module

public import UMTC.Circuit.Marked
public import UMTC.Compiler.Compile

/-!
# Marked components on a compiled braid

Transport the marks by the component bijection. Both the braid and the
marking are independent of the category and the assignment of simple colors.
-/

public section

namespace UMTC.Circuit.Gate

variable {A : Type} {X : Tree A} {g : Gate X X}

/-- Fixed colors and independent Kirby sums survive the passage to Artin words. -/
theorem Pure.compile_marked (h : g.Pure) (mark : g.Cycle → Option A) :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option A),
      (∀ k, b.framing k = 0) ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label), b.marked C m ρ = g.marked C mark ρ := by
  obtain ⟨w,hp,he⟩ := h.as_word
  refine ⟨⟨_, w, fun _ => 0⟩, mark ∘ (g.cycleEquiv w hp).symm, fun _ => rfl, fun C ρ => ?_⟩
  simp only [FramedBraid.marked, zpow_zero, mul_one]
  exact g.weighted_closure w hp he C (fun k => markWeight C ρ (mark k))

end UMTC.Circuit.Gate
