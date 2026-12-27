module

public import UMTC.Foundation.Semisimple
public import UMTC.Ambient.SumsModel

/-!
# Semisimplicity of the additive model

Each finite unitary modular system has a realization by finite graded sums
with their canonical inclusions. These sums give all of the objects of the model.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open UMTC.Model

namespace UMTC.Foundation.Semisimple

/-- The additive model has unitary braiding and twist. -/
abbrev model (C : UMTC.Category) : Semisimple where
  Carrier := Obj C
  braid_unitary := unitary_braiding
  twist_unitary := unitary_twist
  Label := C.Label
  unit := C.unit
  T ι hi x := ⟨ι, hi, x⟩

/-- Canonical sum decompositions on finite graded objects. -/
abbrev modelSums (C : UMTC.Category) : (model C).Sums where
  schur := (Ambient.Sums.model C).schur
  disjoint := (Ambient.Sums.model C).disjoint
  incl {ι hi} x i := Model.incl (C := C) ⟨ι, hi, x⟩ i
  isometry {ι hi} x := incl_self (C := C) ⟨ι, hi, x⟩
  orthogonal {ι hi x _ _} h := incl_orthogonal (C := C) (X := ⟨ι, hi, x⟩) h
  resolution {ι hi} x := Model.resolution (C := C) ⟨ι, hi, x⟩
  singleton a := by
    change Model.incl (simple C a) () = 𝟙 (simple C a)
    apply simple_ext
    rfl
  onto Y := ⟨Y.ι, Y.finite, Y.grade, Iso.refl Y, by simp⟩
  ε := 𝟙 _
  ε_unitary := by change IsUnitary (𝟙 (unitObj C)); simp

end UMTC.Foundation.Semisimple
