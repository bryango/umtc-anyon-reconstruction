module

public import UMTC.Intrinsic.Exterior
public import UMTC.Calculus.Extension
import UMTC.Intrinsic.CouponsMap
import UMTC.Intrinsic.SeparationMap

/-!
# Extending the exterior to the given category

Every endomorphism on a cable has unique fusion coordinates.
Pulling an exterior functional back along these coordinate maps gives
a multilinear functional on the actual morphism spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC

namespace PresentedCategory

variable (C : PresentedCategory)

/-- Identify the coordinate and realized endomorphism spaces of a cable. -/
def cableEquiv (L : BandLink) (ρ : L.Var → C.system.Label) (k : L.Port) :
    L.Slots C.system ρ k ≃ₗ[ℂ] C.slots L ρ k :=
  let X := (L.cable k).obj C.system ρ
  LinearEquiv.ofBijective (C.bases.toSums.functor.mapLinearMap ℂ (X := X) (Y := X))
    (C.bases.toSums.map_bijective (X := X) (Y := X))

theorem cableEquiv_insert (L : BandLink) (ρ : L.Var → C.system.Label)
    (k : L.Port) (u : L.Decorations C.system ρ) :
    (C.cableEquiv L ρ k).symm (C.insert ρ (L.cable k) (u k)) =
      L.insert C.system ρ u k := by
  apply (C.cableEquiv L ρ k).symm_apply_eq.mpr
  exact (C.map_insert ρ (L.cable k) (u k)).symm

end PresentedCategory

namespace Exterior

/-- Transport an exterior for the fusion coordinates to the given category. -/
def ofCoordinates (C : PresentedCategory) (E : LinkExterior C.system) : Exterior C where
  form L ρ := (E.form L ρ).compLinearMap (fun k => (C.cableEquiv L ρ k).symm.toLinearMap)
  separate L ρ u := by
    rw [MultilinearMap.compLinearMap_apply, C.separated_eq]
    have h : (fun k => (C.cableEquiv L ρ k).symm.toLinearMap
        (C.insert ρ (L.cable k) (u k))) = L.insert C.system ρ u :=
      funext fun k => C.cableEquiv_insert L ρ k u
    rw [h, E.separate]

end Exterior

/-- A concrete extension exists for every presented unitary modular category. -/
theorem Exterior.exists (C : PresentedCategory) : Nonempty (Exterior C) :=
  ⟨Exterior.ofCoordinates C (LinkExterior.diagonal C.system)⟩

end UMTC
