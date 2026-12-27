module

public import UMTC.Wiring.ProjectProduct

/-!
# Vacuum expansion at the input of a block

Each triple contributes one independent splitting index.
The auxiliary pair in an associator contributes a fixed state.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Wiring

variable {A I : Type}

private theorem single_project (a b c : A) (i : Fin 1 → I) (C : UMTC.Category)
    (ρ : A → C.Label) (f : (Fin 1 → C.Index) → I → C.Index) (hf : ∀ w l, f w (i l) = w l) :
    let F : Circuit.Tree (Tag A I) := .leaf (.triple (a,b,c) (i 0))
    (project F).eval (read C ρ) =
      scale C ρ F • ∑ w, rankOne (wave C ρ (f w) F) := by
  change kirbyMap (three C (ρ a) (ρ b) (ρ c)) =
    (C.D / C.d (ρ c)) • ∑ w, rankOne (bent C (ρ a) (ρ b) (ρ c) (f w (i 0)))
  rw [kirby_triple, ← (Equiv.funUnique (Fin 1) C.Index).symm.sum_comp]
  simp only [hf]
  rfl

private theorem double_project (a b c d e j k : A) (i : Fin 2 → I) (C : UMTC.Category)
    (ρ : A → C.Label) (f : (Fin 2 → C.Index) → I → C.Index) (hf : ∀ w l, f w (i l) = w l) :
    let F : Circuit.Tree (Tag A I) := .pair
      (.pair (.leaf (.triple (a,b,c) (i 0))) (.leaf (.triple (d,e,j) (i 1)))) (.leaf (.aux k))
    (project F).eval (read C ρ) =
      scale C ρ F • ∑ w, rankOne (wave C ρ (f w) F) := by
  let u := bent C (ρ a) (ρ b) (ρ c)
  let v := bent C (ρ d) (ρ e) (ρ j)
  let z := dagger (cap (simple C (ρ k)))
  change (kirbyMap (three C (ρ a) (ρ b) (ρ c)) ⊗ₘ
      kirbyMap (three C (ρ d) (ρ e) (ρ j))) ⊗ₘ
        kirbyMap (dual (simple C (ρ k)) ⊗ simple C (ρ k)) =
    ((C.D / C.d (ρ c)) * (C.D / C.d (ρ j)) * (C.D / C.d (ρ k))) • ∑ w,
      rankOne (Circuit.join (Circuit.join (u (f w (i 0))) (v (f w (i 1)))) z)
  have hz : kirbyMap (dual (simple C (ρ k)) ⊗ simple C (ρ k)) =
      (C.D / C.d (ρ k)) • rankOne z := by
    rw [kirby_pair_cap, rankOne, show dagger z = cap (simple C (ρ k)) from dagger_dagger _]
  rw [kirby_triple, kirby_triple, hz, tensor_rank_sums _ _ u v,
    scaled_tensor, sum_tensor, ← (finTwoArrowEquiv C.Index).symm.sum_comp]
  simp only [hf, ← rankOne_join]
  rfl

/-- Expansion of a signed block at its input, with the splitting indices
extended to the chosen names of the network. -/
theorem front_project (t : Block.Signed A)
    (i : Fin ((Block.sig A).signed.pos t) → I) (C : UMTC.Category) (ρ : A → C.Label)
    (f : (Fin ((Block.sig A).signed.pos t) → C.Index) → I → C.Index)
    (hf : ∀ w l, f w (i l) = w l) :
    (project (front t i)).eval (read C ρ) =
      scale C ρ (front t i) • ∑ w, rankOne (wave C ρ (f w) (front t i)) := by
  rcases t with ⟨t,_ | _⟩
  · cases t with
    | metric a b c | braid a b c => exact single_project a b c i C ρ f hf
    | assoc a b c d e k => exact double_project a b e e c d k i C ρ f hf
  · cases t with
    | metric a b c => exact single_project a b c i C ρ f hf
    | braid a b c => exact single_project b a c i C ρ f hf
    | assoc a b c d e k => exact double_project b c k a k d e i C ρ f hf

end UMTC.Wiring
