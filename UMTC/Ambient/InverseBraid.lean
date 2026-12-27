module

public import UMTC.Ambient.Equivalence

/-!
# Transport of the braiding and twist to a quasi-inverse

The counit intertwines the braidings by naturality. Cancelling it after
applying the faithful forward functor proves the braided functor square
on the inverse. The same argument applies to the twist.
-/

public section

open CategoryTheory TauCeti BraidedCategory Functor.LaxMonoidal
open scoped MonoidalCategory

namespace UMTC.Ambient

universe u₁ v₁ u₂ v₂

variable {A : Type u₁} {B : Type u₂}
  [CategoryTheory.Category.{v₁} A] [CategoryTheory.Category.{v₂} B]
  [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
  (e : A ≌ B)

theorem inverse_braid [e.functor.Braided] [e.inverse.Monoidal] [e.IsMonoidal] (X Y : B) :
    μ e.inverse X Y ≫ e.inverse.map (β_ X Y).hom =
      (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫ μ e.inverse Y X := by
  apply e.functor.map_injective
  apply (cancel_mono (e.counit.app (Y ⊗ X))).mp
  erw [Functor.map_comp, Category.assoc, e.counit_naturality (β_ X Y).hom,
    e.functor_map_μ_inverse_comp_counit_app_tensor_assoc,
    braiding_naturality, Functor.map_comp, Category.assoc,
    e.functor_map_μ_inverse_comp_counit_app_tensor,
    Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc]

theorem inverse_twist [BalancedCategory A] [BalancedCategory B]
    (h : ∀ X, e.functor.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (e.functor.obj X)) (Y : B) :
    e.inverse.map (BalancedCategory.twist.hom.app Y) =
      BalancedCategory.twist.hom.app (e.inverse.obj Y) := by
  apply e.functor.map_injective
  apply (cancel_mono (e.counit.app Y)).mp
  erw [h, e.counit_naturality (BalancedCategory.twist.hom.app Y)]
  exact (BalancedCategory.twist (C := B)).hom.naturality (e.counit.app Y)

end UMTC.Ambient
