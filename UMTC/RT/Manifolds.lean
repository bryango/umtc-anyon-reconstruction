module

public import UMTC.RT.Reconstruction
public import UMTC.RT.Moments

/-!
# Passing between surgery diagrams and closed three-manifolds

The forward implication uses only the evaluation of surgeries on the
constructed links. The reverse implication uses coverage by framed links.
-/

public section

namespace UMTC

variable {C D : UnitaryModularCategory} {ZC ZD : OrientedThreeManifold.{0} → ℂ}

/-- Evaluate at the same geometric filling in both theories. -/
theorem RTFormula.eq_on_braids (hC : RTFormula C ZC) (hD : RTFormula D ZD)
    (h : ∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass) :
    ∀ b, C.braidRT b = D.braidRT b := by
  intro b
  let s := b.surgery.smoothing
  exact (hC b s).symm.trans ((h s.manifold).trans (hD b s))

/-- Only evaluations of the constructed fillings are needed to recover
the category. This direction uses no presentation theorem. -/
theorem RTFormula.reconstruct (hC : RTFormula C ZC) (hD : RTFormula D ZD)
    (h : ∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass) :
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  obtain ⟨hd, hz⟩ := C.normalization_of_braids D (hC.eq_on_braids hD h)
  apply C.equivalence_of_moments D hd
  intro l hl
  let b := MarkedLink.momentBraid l hl
  have hm := (MarkedLink.momentBraid_surgery l hl C ZC hC).symm.trans
    ((h b.surgery.smoothing.manifold).trans (MarkedLink.momentBraid_surgery l hl D ZD hD))
  rw [hd, hz] at hm
  exact mul_left_cancel₀ (inv_ne_zero D.total_ne_zero)
    (mul_left_cancel₀ (inv_ne_zero (zpow_ne_zero _ D.anomaly_ne_zero)) hm)

/-- A common framed link presentation transfers equality to a given manifold. -/
theorem BraidPresentation.eq_on_manifolds (cover : BraidPresentation)
    (hC : RTFormula C ZC) (hD : RTFormula D ZD)
    (h : ∀ b, C.braidRT b = D.braidRT b) :
    ∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass := by
  intro M
  obtain ⟨b, s, hm⟩ := cover M
  rw [← (b.surgeryClass_eq_iff s M).mpr hm, hC b s, hD b s, h]

/-- The geometric version of the classification, with the standard topology
and surgery inputs separated by their uses in the two directions. -/
theorem rt_reconstruction (cover : BraidPresentation)
    (hC : RTFormula C ZC) (hD : RTFormula D ZD) :
    (∀ M : ClosedThreeManifold.{0}, ZC M.toClass = ZD M.toClass) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) :=
  ⟨hC.reconstruct hD, fun h => cover.eq_on_manifolds hC hD ((C.classification D).mpr h)⟩

end UMTC
