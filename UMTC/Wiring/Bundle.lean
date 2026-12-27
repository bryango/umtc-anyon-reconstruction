module

public import UMTC.Wiring.ProjectProduct
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Independent choices of the input states

Each block of an expression has its own set of projection indices.
Taking their Cartesian product gives the expansion of the full projector.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model
open scoped Classical

namespace UMTC.Wiring

variable {A I : Type} {C : UMTC.Category} {n : ℕ}

/-- Tensor together the chosen states in the order of the blocks. -/
def combine (C : UMTC.Category) (ρ : A → C.Label) :
    {n : ℕ} → (X : Fin n → Circuit.Tree (Tag A I)) →
      (∀ i, 𝟙_ (Obj C) ⟶ (flat cable (X i)).obj (read C ρ)) →
        (𝟙_ (Obj C) ⟶ (flat cable (bundle X)).obj (read C ρ))
  | 0, _, _ => 𝟙 _
  | _+1, X, u => Circuit.join (u 0) (combine C ρ (fun i => X i.succ) (fun i => u i.succ))

theorem combine_wave (ρ : A → C.Label) (v : I → C.Index) (X : Fin n → Circuit.Tree (Tag A I)) :
    combine C ρ X (fun i => wave C ρ v (X i)) = wave C ρ v (bundle X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (Circuit.join (wave C ρ v (X 0))) (ih (fun i => X i.succ))

/-- The sum of rank-one operators on the tensor product factors by blocks. -/
theorem bundle_project (ρ : A → C.Label) (X : Fin n → Circuit.Tree (Tag A I))
    (J : Fin n → Type) [∀ i, Fintype (J i)]
    (x : ∀ i, J i → (𝟙_ (Obj C) ⟶ (flat cable (X i)).obj (read C ρ)))
    (h : ∀ i, (project (X i)).eval (read C ρ) =
        scale C ρ (X i) • ∑ j, rankOne (x i j)) :
    (project (bundle X)).eval (read C ρ) =
      scale C ρ (bundle X) •
        ∑ v : ∀ i, J i, rankOne (combine C ρ X (fun i => x i (v i))) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    change 𝟙 (unitObj C) = (1 : ℂ) • rankOne (𝟙 (unitObj C))
    rw [one_smul, rankOne, dagger_id, CategoryTheory.Category.id_comp]
  | succ n ih =>
    have ht := ih (fun i => X i.succ) (fun i => J i.succ)
      (fun i => x i.succ) (fun i => h i.succ)
    change (project (X 0)).eval (read C ρ) ⊗ₘ
        (project (bundle (fun i : Fin n => X i.succ))).eval (read C ρ) =
      (scale C ρ (X 0) * scale C ρ (bundle (fun i : Fin n => X i.succ))) •
        ∑ v : ∀ i, J i, rankOne (combine C ρ X (fun i => x i (v i)))
    erw [h 0, ht, tensor_rank_sums]
    apply congrArg (_ • ·)
    refine Fintype.sum_equiv (Fin.consEquiv J) _ _ ?_
    rintro ⟨j, v⟩
    simp only [combine, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    rfl

end UMTC.Wiring
