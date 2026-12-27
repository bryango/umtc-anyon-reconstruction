module

public import UMTC.RT.Manifolds
import UMTC.Presentation.Normalization
import UMTC.Presentation.Anomaly
import UMTC.Braid.Examples

/-!
# Sphere normalization and a finite framing test

The empty diagram reads off the inverse total dimension. The signature
of zero surgery on the unknot is zero, so its value is one. In the
convention where the three-sphere has value one, this second surgery
recovers the total dimension instead.
-/

public section

namespace UMTC

namespace UnitaryModularCategory

variable (C : UnitaryModularCategory)

theorem empty_value : C.braidRT .empty = C.D⁻¹ := by
  rw [C.braidRT_eq, Category.braidRT, FramedBraid.signature_empty, zpow_zero, inv_one,
    one_mul, Data.braidSum_empty, Data.sphere, C.total_in_coordinates]

theorem zero_value : C.braidRT (.unknot 0) = 1 := by
  let B := C.presentation.system
  have h := B.lens_eq_braidSum B.coherent.modular 0
  rw [B.lens_zero] at h
  rw [C.braidRT_eq, Category.braidRT, FramedBraid.signature_zero_unknot, zpow_zero,
    inv_one, one_mul]
  exact mul_left_cancel₀ (inv_ne_zero B.anomaly_ne) (h.symm.trans (mul_one _).symm)

theorem positive_value (p : ℕ) (hp : 0 < p) :
    C.braidRT (.unknot p) = C.presentation.system.lens p := by
  rw [C.braidRT_eq, Category.braidRT, FramedBraid.signature_unknot p hp, zpow_one,
    C.presentation.system.lens_eq_braidSum C.presentation.system.coherent.modular]

/-- A rank-dependent finite bound, which does not use a twist period. -/
theorem anomaly_of_positive_surgeries (D : UnitaryModularCategory)
    (h : ∀ p : ℕ, 0 < p → p ≤ Fintype.card C.Label + Fintype.card D.Label →
      C.braidRT (.unknot p) = D.braidRT (.unknot p)) :
    C.anomaly = D.anomaly := by
  rw [C.anomaly_eq, D.anomaly_eq]
  apply Data.anomaly_eq_of_lenses C.presentation.system.coherent.modular.twist_ne
    D.presentation.system.coherent.modular.twist_ne
  intro p hp hle
  rw [← C.positive_value p hp, ← D.positive_value p hp]
  exact h p hp hle

end UnitaryModularCategory

variable {C D : UnitaryModularCategory} {ZC ZD : OrientedThreeManifold.{0} → ℂ}

/-- Multiplication by any fixed nonzero normalization on each theory
can be undone using the same zero surgery on the two sides. -/
theorem RTFormula.rescaled_iff (hC : RTFormula C ZC) (hD : RTFormula D ZD)
    (c d : ℂ) (hc : c ≠ 0) :
    (∀ M : ClosedThreeManifold.{0}, c * ZC M.toClass = d * ZD M.toClass) ↔
      c = d ∧ ∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass := by
  constructor
  · intro h
    let b := FramedBraid.unknot 0
    let s := b.surgery.smoothing
    have he := h s.manifold
    change c * ZC (b.surgeryClass s) = d * ZD (b.surgeryClass s) at he
    rw [hC, hD, C.zero_value, D.zero_value, mul_one, mul_one] at he
    subst d
    exact ⟨rfl, fun M => mul_left_cancel₀ hc (h M)⟩
  · rintro ⟨rfl, h⟩ M
    exact congrArg (c * ·) (h M)

/-- The manifold classification with the three-sphere normalized to one. -/
theorem rt_sphere_one_iff (cover : BraidPresentation) (hC : RTFormula C ZC) (hD : RTFormula D ZD) :
    (∀ M : ClosedThreeManifold.{0}, C.D * ZC M.toClass = D.D * ZD M.toClass) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  rw [hC.rescaled_iff hD C.D D.D C.total_ne_zero, ← rt_reconstruction cover hC hD]
  exact ⟨And.right, fun h => ⟨(C.normalization_of_braids D (hC.eq_on_braids hD h)).1, h⟩⟩

end UMTC
