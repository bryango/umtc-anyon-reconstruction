module

public import UMTC.Foundation.Raw
public import Mathlib.Analysis.Real.Sqrt

/-!
# Normalized duality, spherical dimensions and modularity

For a simple object, a standard solution of the conjugate equations
has cups of squared norm equal to its quantum dimension. Each vacuum
channel is a line. Its two normalizations can differ by a phase.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} (B : A.Basis)

/-- The choice of simple duals, of the unit vectors in the vacuum channels
and of standard duality solutions. The squared norm of a cup is recorded
by the positive spherical dimension. -/
structure Duality where
  dual : A.Label → A.Label
  dual_dual : ∀ a, dual (dual a) = a
  cup : A.Label → A.Index
  cup_ch : ∀ a, A.ch (cup a) = (a, dual a, A.unit)
  dim : A.Label → ℝ
  dim_pos : ∀ a, 0 < dim a
  dim_trace : ∀ a, TauCeti.trace (𝟙 (A.S a)) = (dim a : ℂ) • 𝟙 (𝟙_ A.Carrier)
  phase : A.Label → ℂ
  phase_unitary : ∀ a, phase a * star (phase a) = 1
  pairing : ∀ a, ExactPairing (A.S a) (A.S (dual a))
  coev : ∀ a, (pairing a).coevaluation' = (Real.sqrt (dim a) : ℂ) •
    (B.ε ≫ B.v a (dual a) A.unit (cup a))
  ev : ∀ a, (pairing a).evaluation' = (phase a * (Real.sqrt (dim a) : ℂ)) •
    (dagger (B.v (dual a) a A.unit (cup (dual a))) ≫ dagger B.ε)

namespace Duality

variable {B : A.Basis} (D : B.Duality)

abbrev d (a : A.Label) : ℂ := D.dim a

def total : ℝ := Real.sqrt (∑ a, D.dim a ^ 2)

abbrev totalC : ℂ := D.total

/-- Twist eigenvalues and the normalized trace of the Hopf link. -/
structure Modular where
  twist : A.Label → ℂ
  twist_hom : ∀ a, BalancedCategory.twist.hom.app (A.S a) = twist a • 𝟙 _
  hopf : A.Label → A.Label → ℂ
  hopf_trace : ∀ a b, TauCeti.trace
      ((β_ (A.S a) (A.S b)).hom ≫ (β_ (A.S b) (A.S a)).hom) =
    (D.totalC * hopf a b) • 𝟙 (𝟙_ A.Carrier)
  columns : ∀ x y, ∑ s, hopf s x * star (hopf s y) = Tensor.delta x y

end Duality

end UMTC.Foundation.Raw.Basis
