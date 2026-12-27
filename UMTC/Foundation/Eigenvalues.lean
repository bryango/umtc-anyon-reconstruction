module

public import UMTC.Foundation.Normalization
public import UMTC.Foundation.Spin
public import UMTC.Foundation.TraceSum
import TauCeti.CategoryTheory.Monoidal.Pivotal.Braided
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The meridian eigenvalue of a simple object

Close the encircled strand to read off the eigenvalue from the Hopf link.
The column of the tensor unit fixes the normalization.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Foundation.Raw.Basis.Duality

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} {B : A.Basis} (D : B.Duality) (S : A.Label → A.Label → ℂ)

def IsHopf : Prop :=
  ∀ a b, TauCeti.trace ((β_ (A.S a) (A.S b)).hom ≫ (β_ (A.S b) (A.S a)).hom) =
    (D.totalC * S a b) • 𝟙 (𝟙_ A.Carrier)

variable (hS : D.IsHopf S)

include hS

theorem hopf_symm (x y : A.Label) : S x y = S y x := by
  apply mul_left_cancel₀ D.total_ne
  apply smul_left_injective ℂ B.unit_id_ne
  dsimp only
  rw [← hS, ← hS, TauCeti.trace_comm]

theorem hopf_unit (x : A.Label) : S A.unit x = D.d x / D.totalC := by
  apply (eq_div_iff D.total_ne).mpr
  apply smul_left_injective ℂ B.unit_id_ne
  change (S A.unit x * D.totalC) • 𝟙 (𝟙_ A.Carrier) = D.d x • 𝟙 (𝟙_ A.Carrier)
  rw [mul_comm, ← hS, trace_eq_leftTrace,
    Iso.leftTrace_braiding_comp_braiding_congr B.ε_unitary.toIso (Iso.refl (A.S x)),
    leftTrace_braiding_unit_comp_braiding, ← TauCeti.leftTrace_id, ← trace_eq_leftTrace]
  exact D.dim_trace x

theorem hopf_ne (x : A.Label) : S A.unit x ≠ 0 := by
  rw [D.hopf_unit S hS]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (D.dim_pos x).ne') D.total_ne

theorem hopf_norm : (∑ x, S x A.unit * star (S x A.unit)) = 1 := by
  have hw (x : A.Label) : S x A.unit * star (S x A.unit) =
      ((D.dim x ^ 2 / D.total ^ 2 : ℝ) : ℂ) := by
    rw [D.hopf_symm S hS x A.unit, D.hopf_unit S hS]
    simp [d, totalC, Complex.star_def, sq, div_mul_div_comm]
  simp only [hw, ← Complex.ofReal_sum, div_eq_mul_inv, ← Finset.sum_mul, D.total_sq]
  rw [mul_inv_cancel₀ (pow_ne_zero _ D.total_pos.ne'), Complex.ofReal_one]

theorem meridian_scalar (x i : A.Label) :
    Closure.partialTrace (A.S x) (A.S i)
      ((β_ (A.S x) (A.S i)).hom ≫ (β_ (A.S i) (A.S x)).hom) =
      (S i x / S A.unit x) • 𝟙 (A.S x) := by
  obtain ⟨z,hz,_⟩ := B.schur x (Closure.partialTrace (A.S x) (A.S i)
      ((β_ (A.S x) (A.S i)).hom ≫ (β_ (A.S i) (A.S x)).hom))
  have h := hS x i
  rw [trace_partial, hz, TauCeti.trace_smul, D.dim_trace, smul_smul] at h
  have hz' : z * D.d x = D.totalC * S x i := smul_left_injective ℂ B.unit_id_ne h
  rw [hz]
  refine congrArg (fun w : ℂ => w • 𝟙 (A.S x)) ((eq_div_iff (D.hopf_ne S hS x)).mpr ?_)
  rw [D.hopf_unit S hS, ← mul_div_assoc, hz', mul_div_cancel_left₀ _ D.total_ne,
    D.hopf_symm S hS x i]

end UMTC.Foundation.Raw.Basis.Duality
