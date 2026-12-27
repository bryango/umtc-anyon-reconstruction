module

public import UMTC.Ambient.Presentation
public import UMTC.Ambient.Sums
import UMTC.Ambient.Unitary

/-!
# Canonical presentation of the additive model

The model already uses the decomposition of each simple tensor product
as its orthonormal fusion basis. The comparison maps on simples are identities,
and so are their extensions to all sums.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC

namespace Ambient.Bases

/-- The unit object and all products of simples already have their chosen bases. -/
abbrev model (C : UMTC.Category) : Bases C (Obj C) where
  toSums := Sums.model C
  ε := 𝟙 _
  ε_unitary := by simp
  μ _ _ := 𝟙 _
  μ_unitary _ _ := by simp

variable {C : UMTC.Category}

theorem model_map {X Y : Obj C} (f : X ⟶ Y) :
    (model C).frame.F.map f = f := Sums.model_map f

theorem model_J (X Y : Obj C) : (model C).frame.J X Y = 𝟙 (X ⊗ Y) := by
  apply (model C).frame.source_ext X Y
  intro x y
  erw [Frame.source_J, CategoryTheory.Category.comp_id]
  change 𝟙 _ ≫ (model C).frame.F.map (incl X x ⊗ₘ incl Y y) =
    (model C).frame.F.map (incl X x) ⊗ₘ (model C).frame.F.map (incl Y y)
  rw [CategoryTheory.Category.id_comp, model_map, model_map, model_map]
  rfl

theorem model_laws (C : UMTC.Category) : (model C).frame.Laws where
  assoc a b c := by
    dsimp only
    rw [model_J, model_J, model_map]
    change (𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  braid a b := by
    rw [model_map]
    change 𝟙 _ ≫ (β_ _ _).hom = (β_ _ _).hom ≫ 𝟙 _
    simp
  left a := by
    rw [model_map]
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom = (λ_ _).hom
    simp
  right a := by
    rw [model_map]
    change _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom = (ρ_ _).hom
    simp
  twist a := by
    rw [model_map]
    rfl

end Ambient.Bases

/-- Each unitary modular system presents its own finite additive model. -/
def PresentedCategory.model (C : UMTC.Category) : PresentedCategory where
  Carrier := Obj C
  system := C
  bases := Ambient.Bases.model C
  laws := Ambient.Bases.model_laws C

end UMTC
