module

public import UMTC.Ambient.Frame
import UMTC.Ambient.Ext
import UMTC.Ambient.Unitary
import UMTC.Ambient.Naturality

/-!
# Associativity of the realized tensorator

Both paths through the associativity diagram restrict to the corresponding
paths for three simple objects, followed by the same summand inclusion.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [DaggerMonoidalCategory A]
  [BraidedCategory A] [BalancedCategory A] (R : Frame C A)

/-- The associativity law on simple objects extends to every finite orthogonal sum. -/
theorem J_assoc (h : R.Laws) (X Y Z : Obj C) :
    R.J X Y ▷ R.F.obj Z ≫ R.J (X ⊗ Y) Z ≫ R.F.map (α_ X Y Z).hom =
      (α_ (R.F.obj X) (R.F.obj Y) (R.F.obj Z)).hom ≫
        R.F.obj X ◁ R.J Y Z ≫ R.J X (Y ⊗ Z) := by
  apply R.triple_ext X Y Z
  intro x y z
  have hn : (R.source X Y x y ⊗ₘ R.F.map (incl Z z)) ≫
      (α_ (R.F.obj X) (R.F.obj Y) (R.F.obj Z)).hom =
      (α_ (R.F.obj (simple C (X.grade x))) (R.F.obj (simple C (Y.grade y)))
        (R.F.obj (simple C (Z.grade z)))).hom ≫
        (R.F.map (incl X x) ⊗ₘ R.source Y Z y z) :=
    associator_naturality (R.F.map (incl X x)) (R.F.map (incl Y y)) (R.F.map (incl Z z))
  rw [tensorHom_comp_whiskerRight_assoc, R.source_J, ← whiskerRight_comp_tensorHom_assoc,
    target, R.J_natural_assoc, ← R.F.map_comp, associator_naturality, R.F.map_comp]
  rw [← Category.assoc (R.source X Y x y ⊗ₘ R.F.map (incl Z z)), hn,
    Category.assoc, tensorHom_comp_whiskerLeft_assoc, R.source_J,
    ← whiskerLeft_comp_tensorHom_assoc, target, R.J_natural]
  simpa only [Category.assoc] using congrArg
    (fun q => q ≫ R.F.map (incl X x ⊗ₘ (incl Y y ⊗ₘ incl Z z)))
    (h.assoc (X.grade x) (Y.grade y) (Z.grade z))

end UMTC.Ambient.Frame
