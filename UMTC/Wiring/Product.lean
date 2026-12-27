module

public import UMTC.Wiring.Shapes
import UMTC.Wiring.Element
import UMTC.Model.Linear
import Mathlib.Algebra.BigOperators.Fin

/-!
# Parallel composition of all elementary graphs

The matrix coefficient of the tensor product factors as the product of
the individual coefficients. The empty bundle has value one.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Wiring

variable {A I : Type}

private theorem parallel_coefficient {C : UMTC.Category} {X Y X' Y' : Obj C}
    {x : 𝟙_ (Obj C) ⟶ X} {y : 𝟙_ (Obj C) ⟶ Y}
    {x' : 𝟙_ (Obj C) ⟶ X'} {y' : 𝟙_ (Obj C) ⟶ Y'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {a b : ℂ}
    (h : x ≫ f ≫ dagger y = a • 𝟙 (𝟙_ (Obj C)))
    (k : x' ≫ g ≫ dagger y' = b • 𝟙 (𝟙_ (Obj C))) :
    join x x' ≫ (f ⊗ₘ g) ≫ dagger (join y y') = (a * b) • 𝟙 (𝟙_ (Obj C)) := by
  rw [join, join, dagger_comp, dagger_tensorHom, dagger_leftUnitor_inv,
    CategoryTheory.Category.assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, CategoryTheory.Category.assoc x,    CategoryTheory.Category.assoc x', h, k, tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, id_whiskerRight, whiskerLeft_id,
    CategoryTheory.Category.id_comp, Linear.smul_comp, Linear.comp_smul,
    CategoryTheory.Category.id_comp, Iso.inv_hom_id]

private theorem parallel {n : ℕ} (X Y : Fin n → Circuit.Tree (Tag A I))
    (a : ∀ C : UMTC.Category, (A → C.Label) → (I → C.Index) → Fin n → ℂ)
    (h : ∀ i, ∃ g : Gate (flat cable (X i)) (flat cable (Y i)),
      ∀ (C : UMTC.Category) (ρ : A → C.Label) (v : I → C.Index),
        wave C ρ v (X i) ≫ g.eval (read C ρ) ≫ dagger (wave C ρ v (Y i)) =
          a C ρ v i • 𝟙 (unitObj C)) :
    ∃ g : Gate (flat cable (bundle X)) (flat cable (bundle Y)),
      ∀ (C : UMTC.Category) (ρ : A → C.Label) (v : I → C.Index),
        wave C ρ v (bundle X) ≫ g.eval (read C ρ) ≫ dagger (wave C ρ v (bundle Y)) =
          (∏ i, a C ρ v i) • 𝟙 (unitObj C) := by
  induction n with
  | zero =>
    refine ⟨.id .empty, fun C ρ v => ?_⟩
    rw [Fintype.prod_empty, one_smul]
    change 𝟙 (unitObj C) ≫ 𝟙 _ ≫ dagger (𝟙 _) = _
    rw [dagger_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp]
  | succ n ih =>
    obtain ⟨f, hf⟩ := h 0
    obtain ⟨g, hg⟩ := ih (fun i => X i.succ) (fun i => Y i.succ)
      (fun C ρ v i => a C ρ v i.succ) (fun i => h i.succ)
    refine ⟨.par f g, fun C ρ v => ?_⟩
    rw [Fin.prod_univ_succ]
    exact parallel_coefficient (hf C ρ v) (hg C ρ v)

/-- One braid realizes the product of all elementary graph evaluations. -/
theorem product (N : Network A) :
    ∃ g : Gate (flat cable (inputs N)) (flat cable (outputs N)),
      ∀ (C : UMTC.Category) (ρ : A → C.Label) (v : Out N.word → C.Index),
        wave C ρ v (inputs N) ≫ g.eval (read C ρ) ≫ dagger (wave C ρ v (outputs N)) =
          (∏ k, N.graph C.toData ρ v k) • 𝟙 (unitObj C) :=
  parallel (input N) (output N) (fun C ρ v => N.graph C.toData ρ v) (element N)

end UMTC.Wiring
