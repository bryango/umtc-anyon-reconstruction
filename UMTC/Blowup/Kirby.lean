module

public import UMTC.RT.Statement
public import UMTC.Blowup.Disk
public import UMTC.Blowup.Framing
public import UMTC.Blowup.Sum
import UMTC.Foundation.BraidMap
import UMTC.Intrinsic.BraidMap
import UMTC.Intrinsic.WeightsMap
import UMTC.BraidColor.Evaluation

/-!
# Invariance of the ordinary RT sum under the first Kirby move

The normalized Gauss sum of a split unknot of framing `p = ±1` is the
`p`-th power of the anomaly. Its contribution cancels the change in
the signature correction for every unitary modular category.
-/

public section

noncomputable section

namespace UMTC

/-- The linking matrix of the split union adds the sign of the framing
to the signature, including the case of a degenerate matrix. -/
theorem FramedBraid.linkingSignature_addUnknot_general (b : FramedBraid) (p : ℤ) :
    (b.addUnknot p).linkingSignature = b.linkingSignature + p.sign := by
  rw [← show (b.addUnknot p).signature = (b.addUnknot p).linkingSignature from
    (b.addUnknot p).signature_linkingMatrix,
    ← show b.signature = b.linkingSignature from b.signature_linkingMatrix]
  exact b.signature_addUnknot_general p

/-- For a unit-framed unknot the signature changes by the framing. -/
theorem FramedBraid.linkingSignature_addUnknot (b : FramedBraid) (p : ℤ)
    (hp : p = 1 ∨ p = -1) :
    (b.addUnknot p).linkingSignature = b.linkingSignature + p := by
  rw [linkingSignature_addUnknot_general]
  rcases hp with rfl | rfl <;> rfl

namespace UnitaryModularCategory

variable (C : UnitaryModularCategory) (b : FramedBraid) (p : ℤ)

/-- The normalized Gauss sum for the `p`-th power of the twist. -/
@[expose] def normalizedGaussSum : ℂ :=
  (∑ i : C.Label, C.d i ^ 2 * C.twist i ^ p) / C.D

private theorem normalizedGaussSum_eq_model :
    C.normalizedGaussSum p = Blowup.gauss C.presentation.system p := by
  simp only [normalizedGaussSum, C.d_eq, C.twist_eq, C.D_eq,
    ← C.presentation.d_eq, ← C.presentation.twist_eq, C.presentation.D_eq, Blowup.gauss]
  rfl

/-- The positive and negative Gauss sums are reciprocal. -/
theorem normalizedGaussSum_unit (hp : p = 1 ∨ p = -1) :
    C.normalizedGaussSum p = C.anomaly ^ p := by
  rw [C.normalizedGaussSum_eq_model, C.anomaly_eq, Blowup.gauss_eq _ p hp]

private theorem coloredSurgery_eq_model :
    C.coloredSurgery b = Model.surgeryBraid C.presentation.system b := by
  rw [← C.surgeryBraid_eq_coloredSurgery, C.surgeryBraid_eq, C.presentation.surgeryBraid_eq]

/-- The Kirby sum factors for an arbitrary split integer-framed unknot. -/
theorem coloredSurgery_addUnknot_general :
    C.coloredSurgery (b.addUnknot p) = C.coloredSurgery b * C.normalizedGaussSum p := by
  rw [C.coloredSurgery_eq_model, C.coloredSurgery_eq_model, C.normalizedGaussSum_eq_model,
    Model.surgeryBraid_addUnknot]

/-- Before correcting by the signature, a unit-framed unknot contributes
the anomaly or its inverse according to the sign of the framing. -/
theorem coloredSurgery_addUnknot (hp : p = 1 ∨ p = -1) :
    C.coloredSurgery (b.addUnknot p) = C.coloredSurgery b * C.anomaly ^ p := by
  rw [C.coloredSurgery_addUnknot_general b p, C.normalizedGaussSum_unit p hp]

/-- The contribution of a split unknot of any integer framing to the RT sum. -/
theorem braidRT_addUnknot_general :
    C.braidRT (b.addUnknot p) =
      C.braidRT b * ((C.anomaly ^ p.sign)⁻¹ * C.normalizedGaussSum p) := by
  have h : C.anomaly ≠ 0 := C.anomaly_eq ▸ C.presentation.system.anomaly_ne
  rw [braidRT, braidRT, b.linkingSignature_addUnknot_general, C.coloredSurgery_addUnknot_general,
    zpow_add₀ h, mul_inv, mul_mul_mul_comm]

/-- The first Kirby move for the ordinary signature-corrected RT invariant. -/
theorem braidRT_addUnknot (hp : p = 1 ∨ p = -1) :
    C.braidRT (b.addUnknot p) = C.braidRT b := by
  have h : C.anomaly ≠ 0 := C.anomaly_eq ▸ C.presentation.system.anomaly_ne
  have hs : p.sign = p := by rcases hp with rfl | rfl <;> rfl
  rw [C.braidRT_addUnknot_general, C.normalizedGaussSum_unit p hp, hs,
    inv_mul_cancel₀ (zpow_ne_zero p h), mul_one]

end UnitaryModularCategory

end UMTC
