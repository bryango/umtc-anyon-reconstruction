module

public import UMTC.Wiring.Arbitrary
public import UMTC.Clear.Marked
public import UMTC.Compiler.Marked
import UMTC.Wiring.Empty

/-!
# Marked framed braid closures for arbitrary contractions

The braid and its marking depend only on the combinatorics of the contraction.
Every strand introduced by opening a meridian gives an unmarked component,
hence an independent normalized Kirby sum. All framings are blackboard framings.
-/

public section

noncomputable section

namespace UMTC

variable {A : Type}

/-- Compile a colored circuit, retaining the chosen colors of all its original cycles. -/
theorem Circuit.Gate.framed {X : Circuit.Tree A} (g : Circuit.Gate X X) :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option A),
      (∀ k, b.framing k = 0) ∧
        ∀ (C : UMTC.Category) (ρ : A → C.Label),
        b.marked C m ρ = Model.qtrace (g.eval (fun a => Model.simple C (ρ a))) := by
  rcases isEmpty_or_nonempty A with he | hn
  · exact g.framed_empty
  obtain ⟨_, _, mark, hu, h⟩ := g.clear_marked
  obtain ⟨b, m, hf, hb⟩ := hu.compile_marked mark
  exact ⟨b, m, hf, fun C ρ => (hb C ρ).trans (h C ρ)⟩

namespace Network

/-- Simple and dual strands have separate names, allowing arbitrary assignments. -/
theorem realize_framed_formal (N : Network A) :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option (A ⊕ A)),
      (∀ k, b.framing k = 0) ∧
        ∀ (C : UMTC.Category) (ρ : A → C.Label),
        b.marked C m (Sum.elim ρ (C.duality.dual ∘ ρ)) =
          N.weight C ρ * N.contraction C.toData ρ := by
  obtain ⟨_, g, hg⟩ := N.realize_formal
  obtain ⟨b, m, hf, hb⟩ := g.framed
  refine ⟨b, m, hf, fun C ρ => ?_⟩
  have hs : (fun a => Model.simple C (Sum.elim ρ (C.duality.dual ∘ ρ) a)) = Wiring.read C ρ := by
    funext a
    cases a <;> rfl
  rw [hb, hs, hg]

/-- An ordinary braid closure realizes the contraction, with the prescribed dual labels. -/
theorem realize_framed (N : Network A) (δ : A → A) :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option A),
      (∀ k, b.framing k = 0) ∧
        ∀ (C : UMTC.Category) (ρ : A → C.Label) (_h : ∀ a, ρ (δ a) = C.duality.dual (ρ a)),
        b.marked C m ρ = N.weight C ρ * N.contraction C.toData ρ := by
  obtain ⟨_, g, hg⟩ := N.realize δ
  obtain ⟨b, m, hf, hb⟩ := g.framed
  exact ⟨b, m, hf, fun C ρ h => (hb C ρ).trans (hg C ρ h)⟩

end Network

end UMTC
