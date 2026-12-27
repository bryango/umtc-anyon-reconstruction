module

public import UMTC.Classification
import UMTC.Braid.Examples

/-!
# Lens spaces and normalization

Positive integer surgery on a single unknot reads off the framing anomaly
when the framing is a multiple of the twist period.
Zero surgery gives the normalization on the product of a sphere with a circle.
-/

@[expose] public section

noncomputable section

namespace UMTC

namespace Category

variable (C : Category)

theorem partition_empty : C.partition (.braid .empty) = C.D⁻¹ := by
  rw [partition, Data.Z, linkingSignature.empty, zpow_zero, inv_one, one_mul,
    Data.kirbySum, Data.braidSum_empty, Data.sphere]

theorem partition_unknot {p : ℕ} (hp : 0 < p) :
    C.partition (.braid (.unknot p)) = C.lens p := by
  rw [partition, Data.Z, linkingSignature.positive p hp, zpow_one,
    Data.kirbySum, C.lens_eq_braidSum C.coherent.modular]

theorem partition_of_period {p : ℕ} (hp : 0 < p) (h : ∀ i, C.twist i ^ p = 1) :
    C.partition (.braid (.unknot p)) = C.anomaly⁻¹ := by
  rw [C.partition_unknot hp, C.lens_of_period h]

/-- Zero surgery on the unknot presents S² × S¹. -/
theorem partition_zero_unknot : C.partition (.braid (.unknot 0)) = 1 := by
  have h := C.lens_eq_braidSum C.coherent.modular 0
  rw [C.lens_zero] at h
  have hb := mul_left_cancel₀ (inv_ne_zero C.anomaly_ne)
    ((mul_one C.anomaly⁻¹).trans h)
  rw [partition, Data.Z, show linkingSignature.value (.braid (.unknot 0)) = 0
    from FramedBraid.signature_zero_unknot, zpow_zero, inv_one, one_mul, Data.kirbySum, ← hb]

/-- The convention in which S³ has invariant one. -/
def normalized (P : Surgery) : ℂ := C.D * C.partition P

theorem normalized_empty : C.normalized (.braid .empty) = 1 := by
  rw [normalized, C.partition_empty, mul_inv_cancel₀ C.D_ne]

theorem normalized_zero_unknot : C.normalized (.braid (.unknot 0)) = C.D := by
  rw [normalized, C.partition_zero_unknot, mul_one]

end Category

/-- The classification also holds with the sphere normalized to one. -/
theorem normalized_iff (C B : Category) :
    (∀ P, C.normalized P = B.normalized P) ↔ Nonempty (C.Equivalence B) := by
  constructor
  · intro h
    have hD := h (.braid (.unknot 0))
    rw [C.normalized_zero_unknot, B.normalized_zero_unknot] at hD
    apply (classification C B linkingSignature).mp
    intro P
    exact mul_left_cancel₀ C.D_ne ((h P).trans
      (congrArg (· * B.partition P) hD.symm))
  · rintro ⟨E⟩ P
    exact congrArg₂ (· * ·) E.toRibbonEquiv.D_eq
      ((classification C B linkingSignature).mpr ⟨E⟩ P)

end UMTC
