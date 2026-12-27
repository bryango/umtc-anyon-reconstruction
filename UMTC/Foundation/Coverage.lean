module

public import UMTC.Foundation.BraidMap
public import UMTC.Foundation.ModelStandard
public import UMTC.Foundation.Comparison
public import UMTC.Foundation.CStar
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Fusion coordinates for an arbitrary unitary modular tensor category

Start with a finite semisimple ribbon C*-category. The modularity
condition is nonvanishing of the determinant of the unnormalized
Hopf matrix. The resulting fusion bases and their coherence laws live
on the original category with its given tensor product and braiding.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]
    [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerMonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Simple (𝟙_ C)]
    (hb : ∀ X Y : C, IsUnitary (β_ X Y).hom)
    (ht : ∀ X : C, IsUnitary (BalancedCategory.twist.hom.app X))
    (hd : Foundation.Library.PositiveDimensions C)
    (hS : (sMatrix ℂ C).det ≠ 0)

/-- Equip a unitary modular C*-category with simple representatives and sums. -/
def UnitaryModularCategory.ofCStar : UnitaryModularCategory :=
  UnitaryModularCategory.ofRibbon C (Foundation.PositiveOnSimples.ofCStarCategory C)
    hb ht hd (Matrix.mulVec_injective_of_det_ne_zero hS)

/-- A unitary fusion presentation of the given ribbon category. -/
def PresentedCategory.ofCStar : PresentedCategory :=
  (UnitaryModularCategory.ofCStar C hb ht hd hS).presentation

theorem PresentedCategory.ofCStar_carrier :
    (PresentedCategory.ofCStar C hb ht hd hS).Carrier = C := rfl

/-- Compute the framing factor from the original T-matrix and dimensions. -/
theorem UnitaryModularCategory.ofCStar_anomaly :
    (UnitaryModularCategory.ofCStar C hb ht hd hS).anomaly = Foundation.Library.anomaly C :=
  UnitaryModularCategory.ofRibbon_anomaly C
    (Foundation.PositiveOnSimples.ofCStarCategory C) hb ht hd
    (Matrix.mulVec_injective_of_det_ne_zero hS)

theorem PresentedCategory.ofCStar_anomaly :
    (PresentedCategory.ofCStar C hb ht hd hS).system.anomaly = Foundation.Library.anomaly C :=
  (UnitaryModularCategory.ofCStar C hb ht hd hS).anomaly_eq.symm.trans
    (UnitaryModularCategory.ofCStar_anomaly C hb ht hd hS)

include hb ht hd hS in
/-- The fusion coordinates satisfy the associativity, braiding, unit
and twist diagrams for the original categorical structure on `C`. -/
theorem exists_fusion_coordinates :
    ∃ (system : UMTC.Category) (B : Ambient.Bases system C), B.frame.Laws := by
  let P := PresentedCategory.ofCStar C hb ht hd hS
  exact ⟨P.system, P.bases, P.laws⟩

end UMTC
