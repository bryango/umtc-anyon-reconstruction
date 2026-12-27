module

public import UMTC.Presentation.Anomaly
import Mathlib.Algebra.Star.BigOperators

/-!
# The two Kirby blow-up factors

The negative Gauss sum is the conjugate of the positive one.
Unitarity of the normalized anomaly makes these factors reciprocal.
-/

@[expose] public section

noncomputable section

namespace UMTC.Blowup

/-- Normalized evaluation of a Kirby-colored unknot with integral framing. -/
def gauss (C : UMTC.Category) (p : ℤ) : ℂ :=
  (∑ i : C.Label, C.d i ^ 2 * C.twist i ^ p) / C.D

theorem gauss_eq (C : UMTC.Category) (p : ℤ) (hp : p = 1 ∨ p = -1) :
    gauss C p = C.anomaly ^ p := by
  rcases hp with rfl | rfl
  · simp only [gauss, zpow_one, Data.anomaly]
  · have ht (i : C.Label) : (C.twist i)⁻¹ = star (C.twist i) :=
      inv_eq_of_mul_eq_one_right (C.coherent.ribbon.twist_unitary i)
    have hd (i : C.Label) : star (C.d i) = C.d i := by simp [Data.d, Complex.star_def]
    have hD : star C.D = C.D := by simp [Data.D, Complex.star_def]
    rw [zpow_neg_one, inv_eq_of_mul_eq_one_right C.anomaly_unitary]
    simp only [gauss, zpow_neg_one, ht, Data.anomaly, star_div₀, star_sum, star_mul',
      star_pow, hd, hD]

end UMTC.Blowup
