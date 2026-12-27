module

public import UMTC.Presentation.Data
import UMTC.PowerSums
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Detecting the framing anomaly

Positive surgery on the unknot contributes a single inverse anomaly factor.
Extrapolation of the resulting power sums recovers this factor.
Only finitely many positive framings are needed, even without Vafa's theorem.
-/

@[expose] public section

noncomputable section

namespace UMTC

namespace Data

variable (C : Data)

theorem D_ne : C.D ≠ 0 := Complex.ofReal_ne_zero.mpr C.total_pos.ne'

theorem d_ne (i : C.Label) : C.d i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (C.dim_pos i).ne'

theorem sum_d_sq : ∑ i, C.d i ^ 2 = C.D ^ 2 := by
  simpa only [d, D, Complex.ofReal_sum, Complex.ofReal_pow]
    using congrArg Complex.ofReal C.total_sq

/-- The partition function on the oriented three-sphere. -/
def sphere : ℂ := C.D⁻¹

/-- Positive `p`-framed surgery on the unknot, in the convention `L(p,1)`. -/
def lens (p : ℕ) : ℂ :=
  C.anomaly⁻¹ * (C.D ^ 2)⁻¹ * ∑ i, C.d i ^ 2 * C.twist i ^ p

theorem lens_of_period {p : ℕ} (hp : ∀ i, C.twist i ^ p = 1) :
    C.lens p = C.anomaly⁻¹ := by
  simp only [lens, hp, mul_one, C.sum_d_sq]
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ C.D_ne), mul_one]

/-- The zeroth term of the positive-framing formula is the inverse anomaly.
Actual zero surgery has signature zero and is treated separately. -/
theorem lens_zero : C.lens 0 = C.anomaly⁻¹ :=
  C.lens_of_period (fun _ => pow_zero _)

private def lensWeight (i : C.Label) : ℂ :=
  C.anomaly⁻¹ * (C.D ^ 2)⁻¹ * C.d i ^ 2

private theorem lens_expansion (p : ℕ) :
    C.lens p = ∑ i, C.lensWeight i * C.twist i ^ p := by
  simp only [lens, lensWeight, Finset.mul_sum, mul_assoc]

/-- The first `rank C + rank B` positive surgeries determine the relative anomaly. -/
theorem anomaly_eq_of_lenses {C B : Data}
    (hc : ∀ i, C.twist i ≠ 0) (hb : ∀ i, B.twist i ≠ 0)
    (hl : ∀ p : ℕ, 0 < p → p ≤ Fintype.card C.Label + Fintype.card B.Label →
      C.lens p = B.lens p) :
    C.anomaly = B.anomaly := by
  apply inv_injective
  rw [← C.lens_zero, ← B.lens_zero, lens_expansion, lens_expansion]
  simp only [pow_zero, mul_one]
  apply sum_eq_of_positive_powers C.twist B.twist hc hb
  intro p hp hp'
  rw [← lens_expansion, ← lens_expansion, hl p hp hp']

/-- Equality on the sphere and positive lens surgeries determines both factors. -/
theorem normalization {C B : Data}
    (hc : ∀ i, C.twist i ≠ 0) (hb : ∀ i, B.twist i ≠ 0)
    (hs : C.sphere = B.sphere) (hl : ∀ p : ℕ, 0 < p → C.lens p = B.lens p) :
    C.D = B.D ∧ C.anomaly = B.anomaly := by
  exact ⟨inv_injective hs, anomaly_eq_of_lenses hc hb (fun p hp _ => hl p hp)⟩

end Data

namespace RibbonEquiv

variable {C B : Data} (E : RibbonEquiv C B)

include E

theorem D_eq : C.D = B.D := by
  apply congrArg Complex.ofReal
  apply (sq_eq_sq₀ C.total_pos.le B.total_pos.le).mp
  rw [← C.total_sq, ← B.total_sq]
  exact Fintype.sum_equiv E.label _ _ fun i => congrArg (· ^ 2) (E.dim i)

theorem d_eq (i : C.Label) : C.d i = B.d (E.label i) :=
  congrArg Complex.ofReal (E.dim i)

theorem anomaly_eq : C.anomaly = B.anomaly := by
  unfold Data.anomaly
  rw [E.D_eq]
  congr 1
  refine Fintype.sum_equiv E.label _ _ fun i => ?_
  rw [E.d_eq, E.twist]

theorem sphere_eq : C.sphere = B.sphere :=
  congrArg Inv.inv E.D_eq

theorem lens_eq (p : ℕ) : C.lens p = B.lens p := by
  unfold Data.lens
  rw [E.anomaly_eq, E.D_eq]
  congr 1
  refine Fintype.sum_equiv E.label _ _ fun i => ?_
  rw [E.d_eq, E.twist]

end RibbonEquiv

end UMTC
