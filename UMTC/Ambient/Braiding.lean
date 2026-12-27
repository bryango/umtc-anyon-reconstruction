module

public import UMTC.Ambient.Unitary

/-!
# Preservation of the braiding and the twist

Naturality moves summand inclusions through a crossing or a twist.
Completeness of these inclusions then extends both simple-object equations
of a frame to arbitrary finite direct sums.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  [BraidedCategory A] [BalancedCategory A] (R : Frame C A) (h : R.Laws)

include h in
theorem map_twist (X : Obj C) :
    R.F.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (R.F.obj X) := by
  apply R.image_ext X
  intro x
  change R.F.map (incl X x) ≫ R.F.map (twistMap X) = _
  rw [← R.F.map_comp, twistMap_naturality, R.F.map_comp, h.twist]
  exact (BalancedCategory.twist.hom.naturality (R.F.map (incl X x))).symm

variable [MonoidalPreadditive A] [DaggerMonoidalCategory A]

include h in
theorem J_braid (X Y : Obj C) :
    R.J X Y ≫ R.F.map (β_ X Y).hom =
      (β_ (R.F.obj X) (R.F.obj Y)).hom ≫ R.J Y X := by
  apply R.source_ext X Y
  intro x y
  rw [R.source_J_assoc, source, braiding_naturality_assoc]
  change _ = _ ≫ R.source Y X y x ≫ R.J Y X
  rw [R.source_J, target, ← R.F.map_comp, braiding_naturality, R.F.map_comp,
    ← CategoryTheory.Category.assoc, h.braid, CategoryTheory.Category.assoc]
  rfl

end UMTC.Ambient.Frame
