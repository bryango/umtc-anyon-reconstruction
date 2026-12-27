module

public import UMTC.Intrinsic.Coupons
public import UMTC.Intrinsic.Comparison

/-!
# Transport of the separated coupons

Naturality slides the tensorator past a splitting. On the two ends of a cut
the unit comparison and its adjoint then cancel.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC

open Model
open CategoryTheory.Functor.LaxMonoidal

theorem Model.cup_simple_split (C : UMTC.Category) (a : C.Label) :
    Model.cup (simple C a) = rootDim C a •
      splitMap C a (C.duality.dual a) C.unit (C.duality.cup a) := by
  apply hom_ext
  intro x p
  erw [entry_cup, entry_smul, entry_splitMap]
  by_cases h : p.i = C.duality.cup a
  · have hc : p = cupPoint (simple C a) p.x :=
      Pair.ext rfl (Subsingleton.elim (α := Unit) _ _) h
    rw [ite_eq_left hc, ite_eq_left ⟨h, by rw [C.coherent.cup]⟩, mul_one]
    rfl
  · have hn : p ≠ cupPoint (simple C a) p.x := fun he => h (congrArg Pair.i he)
    rw [ite_eq_right hn, ite_eq_right (fun hh => h hh.1), mul_zero]

namespace PresentedCategory

variable (C : PresentedCategory)

theorem bandCup_eq (a : C.system.Label) :
    C.bandCup a = C.bases.ε ≫ C.realization.F.map (Model.cup (simple C.system a)) := by
  erw [Model.cup_simple_split, C.realization.F.map_smul]
  erw [Linear.comp_smul, bandCup, cup, Linear.smul_comp, CategoryTheory.Category.assoc,
    C.splitting_μ]
  rfl

theorem bent_eq (a b c : C.system.Label) (i : C.system.Index) :
    C.bent a b c i = C.bases.ε ≫ C.realization.F.map (Model.bent C.system a b c i) := by
  let X := simple C.system a
  let Y := simple C.system b
  let Z := simple C.system (C.system.duality.dual c)
  change C.cup c ≫ C.splitting a b c i ▷ C.realization.F.obj Z ≫
    C.bases.μ a b ▷ C.realization.F.obj Z ≫ μ C.realization.F (X ⊗ Y) Z = _
  erw [← comp_whiskerRight_assoc, C.splitting_μ, μ_natural_left,
    C.μ_simple c (C.system.duality.dual c), ← CategoryTheory.Category.assoc (C.cup c)]
  exact (congrArg (fun f => f ≫ C.realization.F.map (splitMap C.system a b c i ▷ Z))
    (C.bandCup_eq c)).trans ((CategoryTheory.Category.assoc _ _ _).trans
      (congrArg (C.bases.ε ≫ ·) (C.realization.F.map_comp _ _).symm))

theorem map_rankOne {X : Obj C.system} (w : unitObj C.system ⟶ X)
    {v : 𝟙_ C.Carrier ⟶ C.realization.F.obj X} (hv : v = C.bases.ε ≫ C.realization.F.map w) :
    C.realization.F.map (rankOne w) = dagger v ≫ v := by
  subst v
  erw [rankOne, C.realization.F.map_comp, C.realization.F.map_dagger, dagger_comp,
    CategoryTheory.Category.assoc, C.bases.ε_unitary.dagger_hom_id_assoc]
  rfl

/-- Every separated local decoration has the same realization on its cable. -/
theorem map_insert {A : Type} (ρ : A → C.system.Label) (k : Cable A)
    (u : k.Decoration C.system ρ) :
    C.realization.F.map (k.insert C.system ρ u) = C.insert ρ k u := by
  cases k with
  | band a => exact C.map_rankOne _ (C.bandCup_eq (ρ a))
  | tube t =>
    rcases t with ⟨a,b,c⟩
    exact C.map_rankOne _ (C.bent_eq (ρ a) (ρ b) (ρ c) u)
  | one | pair | triple => rfl

end PresentedCategory

end UMTC
