module

public import UMTC.Surgery.Presentation
import UMTC.Surgery.Recover
import UMTC.Braid.Examples
import UMTC.Braid.Invariance

/-!
# Reconstruction without an anomaly restriction

Equality for ordinary braid surgeries fixes the framing correction.
Surgery on the links with marked meridians then determines the tensorator.
Conversely a unitary ribbon equivalence preserves both surgery formulas.
-/

public section

namespace UMTC

variable {C B : Data} (σ : SurgerySignature) (hc : C.Modular) (hb : B.Modular)

include hc hb

theorem recover_normalization (h : ∀ P, C.Z σ P = B.Z σ P) :
    C.D = B.D ∧ C.anomaly = B.anomaly := by
  apply Data.normalization hc.twist_ne hb.twist_ne
  · simpa only [Data.Z, σ.empty, zpow_zero, inv_one, one_mul,
      Data.kirbySum, Data.braidSum_empty] using h (.braid .empty)
  · intro p hp
    rw [C.lens_eq_braidSum hc, B.lens_eq_braidSum hb]
    simpa only [Data.Z, σ.positive p hp, zpow_one, Data.kirbySum]
      using h (.braid (.unknot p))

theorem ribbonEquiv_of_Z (hne : B.anomaly ≠ 0) (h : ∀ P, C.Z σ P = B.Z σ P) :
    Nonempty (RibbonEquiv C B) := by
  obtain ⟨hD, hz⟩ := recover_normalization σ hc hb h
  apply ribbonEquiv_of_bands hc hb hD
  intro L
  have hm := h (.bands L)
  rw [Data.Z, Data.Z, hz] at hm
  exact mul_left_cancel₀ (inv_ne_zero (zpow_ne_zero _ hne)) hm

theorem Z_of_ribbonEquiv (E : RibbonEquiv C B) (P : Surgery) :
    C.Z σ P = B.Z σ P := by
  rw [Data.Z, Data.Z, E.anomaly_eq]
  congr 1
  cases P with
  | braid b => exact E.braidSum_eq b
  | bands L => exact E.bandSum_eq hc hb L

/-- For arbitrary fusion data, it suffices that a single Gauss sum is nonzero.
For a unitary modular category this follows from the coherence laws. -/
theorem reconstruction (hne : B.anomaly ≠ 0) :
    (∀ P : Surgery, C.Z σ P = B.Z σ P) ↔ Nonempty (RibbonEquiv C B) :=
  ⟨ribbonEquiv_of_Z σ hc hb hne, fun ⟨E⟩ => Z_of_ribbonEquiv σ hc hb E⟩

end UMTC
