module

public import UMTC.Ambient.SumsBasic
public import UMTC.Ambient.SumsScalar

/-!
# The canonical sum decomposition of the additive model

Each summand in the model is already indexed by a simple label.
Realizing its entries in the corresponding sums recovers the original morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Ambient.Sums

/-- The chosen summand inclusions give orthogonal sum coordinates on the model. -/
abbrev model (C : UMTC.Category) : Sums C (Obj C) where
  S := simple C
  schur a f := by
    refine ⟨entry f default default, simple_scalar f, ?_⟩
    intro z hz
    rw [hz, entry_smul, entry_id, ite_eq_left rfl, mul_one]
  disjoint h f := simple_zero h f
  T := id
  incl := Model.incl
  isometry := incl_self
  orthogonal := incl_orthogonal
  resolution := Model.resolution
  onto Y := ⟨Y, Iso.refl Y, by simp⟩

variable {C : UMTC.Category}

theorem model_scalar {a b : C.Label} (f : simple C a ⟶ simple C b) :
    (model C).scalar a b (entry f default default) = f := by
  by_cases h : a = b
  · subst b
    rw [scalar_self]
    exact (simple_scalar f).symm
  · rw [simple_zero h f, entry_zero, scalar_zero]

/-- Realizing a matrix in the canonical model acts identically on morphisms. -/
theorem model_map {X Y : Obj C} (f : X ⟶ Y) : (model C).map f = f := by
  unfold map
  simp_rw [← Model.extract_entry f, model_scalar]
  change (∑ x, ∑ y, dagger (Model.incl X x) ≫
    (Model.incl X x ≫ f ≫ dagger (Model.incl Y y)) ≫ Model.incl Y y) = f
  simp only [CategoryTheory.Category.assoc, ← Preadditive.comp_sum,
    Model.resolution, CategoryTheory.Category.comp_id]
  simp only [← CategoryTheory.Category.assoc, ← Preadditive.sum_comp,
    Model.resolution, CategoryTheory.Category.id_comp]

end UMTC.Ambient.Sums
