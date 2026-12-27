module

public import UMTC.Detection.Lift
public import UMTC.Circuit.Naturality
import UMTC.Circuit.Reverse

/-!
# Sliding color projectors through a braid

A named strand has the same color at either end. Naturality of the
inclusions and the adjoint identity for the reflected braid carry the
projector on the input to the corresponding projector on the output.
-/

public section

open CategoryTheory TauCeti
open UMTC.Model

namespace UMTC

namespace Circuit.Gate

theorem eval_color (C : UMTC.Category) {A : Type} (ρ : A → C.Label)
    {X Y : Tree A} (g : Gate X Y) :
    X.color C (ρ ∘ X.name) ≫ g.eval (fun _ => generator C) =
      g.eval (fun _ => generator C) ≫ Y.color C (ρ ∘ Y.name) := by
  have h := congrArg dagger (g.reverse.emb_eval C ρ)
  rw [eval_reverse, eval_reverse, dagger_comp, dagger_comp, dagger_dagger, dagger_dagger] at h
  rw [← X.emb_color C ρ, ← Y.emb_color C ρ, CategoryTheory.Category.assoc, g.emb_eval,
    ← CategoryTheory.Category.assoc, ← h, CategoryTheory.Category.assoc]

end Circuit.Gate

namespace Markov

open Detection

/-- The input colors of a braid are the pullback of the output colors
along its strand permutation. -/
theorem color_slide (C : UMTC.Category) {n : ℕ} (w : List (Crossing n)) (x : Fin n → C.Label) :
    Model.colorMap C n (x ∘ Crossing.permutation w) ≫ Model.braidMapWord C w =
      Model.braidMapWord C w ≫ Model.colorMap C n x := by
  obtain ⟨g,h⟩ := Lift.word w x
  apply (cancel_epi (iso C (x ∘ Crossing.permutation w)).hom).mp
  have hm := color_iso C id (x ∘ Crossing.permutation w)
  have hn := color_iso C id x
  have he := g.eval_color C id
  simp only [Function.id_comp] at hm hn he
  rw [← CategoryTheory.Category.assoc, ← hm, CategoryTheory.Category.assoc,
    ← h C, ← CategoryTheory.Category.assoc, he, CategoryTheory.Category.assoc,
    hn, ← CategoryTheory.Category.assoc, h C, CategoryTheory.Category.assoc]

end Markov

end UMTC
