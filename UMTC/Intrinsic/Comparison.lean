module

public import UMTC.Intrinsic.Bases
public import UMTC.Ambient.Classification

/-!
# The realization functor on a single fusion vertex

On singleton sums the tensorator is the chosen unitary fusion basis.
It takes each splitting to its coordinate inclusion.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC

namespace Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  [MonoidalPreadditive A] [DaggerMonoidalCategory A] (R : Frame C A)

theorem J_simple (a b : C.Label) :
    R.J (simple C a) (simple C b) = R.μ a b := by
  have incl_id (c : C.Label) : incl (simple C c) default = 𝟙 (simple C c) := by
    apply simple_ext
    rfl
  have h := R.source_J (simple C a) (simple C b) default default
  simp only [source, target, incl_id] at h
  erw [R.F.map_id, R.F.map_id, tensorHom_id, id_whiskerRight, tensorHom_id,
    id_whiskerRight, R.F.map_id, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id] at h
  exact h

end Ambient.Frame

namespace PresentedCategory

variable (C : PresentedCategory)

theorem μ_simple (a b : C.system.Label) :
    Functor.LaxMonoidal.μ C.realization.F (simple C.system a) (simple C.system b) =
      C.bases.μ a b :=
  C.bases.frame.J_simple a b

@[reassoc] theorem splitting_μ (a b c : C.system.Label) (i : C.system.Index) :
    C.splitting a b c i ≫ C.bases.μ a b =
      C.realization.F.map (splitMap C.system a b c i) := by
  erw [splitting, CategoryTheory.Category.assoc, (C.bases.μ_unitary a b).dagger_hom_id,
    CategoryTheory.Category.comp_id]
  rfl

end PresentedCategory

end UMTC
