module

public import UMTC.RT.Library
public import UMTC.Foundation.Coverage
import UMTC.BraidColor.ObjectComparison
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The surgery sum in the original ribbon category

Identify the finite labels with the isomorphism classes of simple objects.
The representatives on each cycle differ by an isomorphism, so their
ribbon traces agree. Reindexing the colorings then identifies the entire
surgery formula, including the framing and signature factors.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.UnitaryModularCategory

open UMTC.Foundation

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
    (hd : Library.PositiveDimensions C)
    (hS : (sMatrix ℂ C).det ≠ 0)

local notation "U" => ofCStar C hb ht hd hS
local notation "hpos" => PositiveOnSimples.ofCStarCategory C
local notation "hinj" => Matrix.mulVec_injective_of_det_ne_zero hS

/-- The trace of the colored closure is unchanged by choosing the finite labels. -/
theorem ofCStar_coloredTrace {n : ℕ} (w : List (Crossing n))
    (x : Crossing.Cycle w → (U).Label) :
    (U).coloredTrace w x = Library.ribbonTrace C w (Library.indices C ∘ x) := by
  let Y := fun k => (Library.indices C (x k)).repr
  let e (k) : Y k ≅ (U).strand (x k) :=
    (ofRibbon_strand C hpos hb ht hd hinj (x k)).choose
  exact ((U).qtrace_closure w x Y e).symm.trans
    (ofRibbon_qtrace C hpos hb ht hd hinj (RibbonWord.closure C w Y))

/-- The signature-corrected Kirby sum is computed on the given category. -/
theorem ofCStar_braidRT (b : FramedBraid) :
    (U).braidRT b = Library.braidRT C b := by
  have hD : (U).D = Library.totalDimension C := ofRibbon_D C hpos hb ht hd hinj
  rw [braidRT, Library.braidRT, ofCStar_anomaly, coloredSurgery, hD]
  refine congrArg₂ (· * ·) rfl ?_
  refine congrArg₂ (· * ·) rfl ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Crossing.Cycle b.word))
    (Library.indices C)) _ _ fun x => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_)
    (ofCStar_coloredTrace C hb ht hd hS b.word x)
  exact congrArg₂ (· * ·) (ofRibbon_d C hpos hb ht hd hinj (x k))
    (congrArg (· ^ b.framing k) (ofRibbon_twist C hpos hb ht hd hinj (x k)))

/-- The two formulations of the ordinary RT surgery rule agree on every filling. -/
theorem ofCStar_RTFormula (Z : OrientedThreeManifold.{0} → ℂ) :
    UMTC.RTFormula (U) Z ↔ Library.RTFormula C Z := by
  simp only [UMTC.RTFormula, Library.RTFormula, ofCStar_braidRT]

end UMTC.UnitaryModularCategory
