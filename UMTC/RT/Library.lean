module

public import UMTC.Foundation.Observables
public import UMTC.BraidColor.Objects
public import UMTC.RT.Statement

/-!
# The RT surgery formula in an unbundled ribbon category

Color each component by an isomorphism class of simple objects.
Representatives label the strands of the braid. The categorical trace
of its closure is a scalar because the tensor unit is simple.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Library

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Simple (𝟙_ C)]

/-- The scalar of a colored braid closure in the diagram framing. -/
def ribbonTrace {n : ℕ} (w : List (Crossing n)) (x : Crossing.Cycle w → SimpleClasses C) : ℂ :=
  endAlgEquivOfSimple ℂ (𝟙_ C)
    (End.of (TauCeti.trace (RibbonWord.closure C w (fun k => (x k).repr))))

variable [Fintype (SimpleClasses C)]

/-- The normalized Kirby sum with the linking signature and extra framing twists. -/
def braidRT (b : FramedBraid) : ℂ :=
  (anomaly C ^ b.linkingSignature)⁻¹ *
    ((totalDimension C ^ (Fintype.card (Crossing.Cycle b.word) + 1))⁻¹ *
      ∑ x : Crossing.Cycle b.word → SimpleClasses C,
        (∏ k, simpleDim ℂ C (x k) * ((tMatrix ℂ C (x k) (x k))⁻¹) ^ b.framing k) *
          ribbonTrace C b.word x)

/-- The oriented surgery rule for any smoothing of the filled manifold. -/
def RTFormula (Z : OrientedThreeManifold.{0} → ℂ) : Prop :=
  ∀ (b : FramedBraid) (s : b.Smoothing), Z (b.surgeryClass s) = braidRT C b

end UMTC.Foundation.Library
