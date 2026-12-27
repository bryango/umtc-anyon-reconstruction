module

public import UMTC.Wiring.Bundle
public import UMTC.Wiring.Projector

/-!
# The sum over matched vertices

The inputs of different blocks have disjoint index sets. A tuple of their
local assignments is thus a single assignment to the splitting vertices.
-/

public section

noncomputable section

open CategoryTheory
open UMTC.Circuit UMTC.Model
open scoped Classical

namespace UMTC.Wiring

variable {A I : Type} {C : UMTC.Category}

private theorem front_congr (t : Block.Signed A) (i : Fin ((Block.sig A).signed.pos t) → I)
    (ρ : A → C.Label) (u v : I → C.Index) (h : ∀ j, u (i j) = v (i j)) :
    wave C ρ u (front t i) = wave C ρ v (front t i) := by
  rcases t with ⟨t, _ | _⟩ <;> cases t <;>
    simp only [wave, front, sourceShape, targetShape, joined, state]
  all_goals first | erw [h (0 : Fin 1)] | erw [h (0 : Fin 2), h (1 : Fin 2)]

/-- Each projector is expanded on its own independent set of splittings. -/
theorem project_inputs (N : Network A) (C : UMTC.Category) (ρ : A → C.Label) :
    (project (inputs N)).eval (read C ρ) = scale C ρ (inputs N) •
      ∑ v : Out N.word → C.Index, rankOne (wave C ρ v (inputs N)) := by
  let slots := fun k => Fin ((Block.sig A).signed.pos (N.word k))
  let J := fun k => slots k → C.Index
  let extend := fun k (w : J k) =>
    Function.extend (fun j : slots k => (⟨k, j⟩ : Out N.word)) w
      (fun _ => Classical.choice C.nonempty)
  have he (k) (w : J k) (j : slots k) : extend k w ⟨k, j⟩ = w j :=
    Function.Injective.extend_apply (f := fun l : slots k => (⟨k, l⟩ : Out N.word))
      (fun _ _ h => by simpa using h) _ _ _
  let x := fun k (w : J k) => wave C ρ (extend k w) (input N k)
  have hp (k) : (project (input N k)).eval (read C ρ) =
      scale C ρ (input N k) • ∑ w, rankOne (x k w) :=
    front_project _ _ C ρ (extend k) (he k)
  refine (bundle_project ρ (input N) J x hp).trans (congrArg (_ • ·) ?_)
  let e : (Out N.word → C.Index) ≃ (∀ k, J k) :=
    Equiv.piCurry (β := slots) (fun _ _ => C.Index)
  symm
  refine Fintype.sum_equiv e _ _ fun v => congrArg rankOne ?_
  refine (combine_wave ρ v (input N)).symm.trans (congrArg (combine C ρ (input N)) ?_)
  funext k
  exact front_congr _ _ ρ _ _ fun j => (he k (e v k) j).symm

end UMTC.Wiring
