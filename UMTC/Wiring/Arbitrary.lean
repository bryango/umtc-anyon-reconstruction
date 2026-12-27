module

public import UMTC.Wiring.Trace
public import UMTC.Wiring.Rename
import UMTC.Wiring.Balance
import UMTC.Wiring.Permute
import UMTC.Wiring.Product

/-!
# A closed braid for every complete contraction

An elementary braid at each block gives the product of all matrix
elements. Permuting the complete cables implements the prescribed pairing.
One Kirby meridian on each incoming cable supplies the sum over splittings.
Replacing the formal dual names by actual strand labels finishes the construction.
-/

public section

noncomputable section

open CategoryTheory
open UMTC.Circuit UMTC.Wiring

namespace UMTC.Network

variable {A : Type}

/-- A single circuit works for every category and every assignment of the colors. -/
theorem realize_formal (N : Network A) :
    ∃ (X : Circuit.Tree (A ⊕ A)) (g : Gate X X),
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
      Model.qtrace (g.eval (read C ρ)) = N.weight C ρ * N.contraction C.toData ρ := by
  obtain ⟨g, hg⟩ := product N
  obtain ⟨p, hp⟩ := permute cable (balanced N)
  refine ⟨_, (project (inputs N)).seq (g.seq p.reverse), fun C ρ => ?_⟩
  exact closure N g p C ρ (hg C ρ) (fun v => hp C (read C ρ) (state C ρ v))

/-- Realize an arbitrary compatible wiring by a closed braid with local meridians.
The same expression works for every valuation preserving the chosen duals. -/
theorem realize (N : Network A) (δ : A → A) :
    ∃ (X : Circuit.Tree A) (g : Gate X X),
      ∀ (C : UMTC.Category) (ρ : A → C.Label) (_h : ∀ a, ρ (δ a) = C.duality.dual (ρ a)),
      Model.qtrace (g.eval (fun a => Model.simple C (ρ a))) =
        N.weight C ρ * N.contraction C.toData ρ := by
  obtain ⟨X, g, hg⟩ := N.realize_formal
  refine ⟨_, relabel (Sum.elim id δ) g, fun C ρ h => ?_⟩
  have hs : (fun a => Model.simple C (ρ a)) ∘ Sum.elim id δ = read C ρ := by
    funext i
    rcases i with a | a
    · rfl
    · change Model.simple C (ρ (δ a)) = Model.dual (Model.simple C (ρ a))
      rw [h]
      rfl
  rw [relabel_trace, hs, hg]

end UMTC.Network
