module

public import UMTC.RT.Statement
public import UMTC.RT.Contractions
public import UMTC.Detection.LinkMatching
public import UMTC.RT.ObservationMap
public import UMTC.Foundation.BraidMap
public import UMTC.Intrinsic.BraidMap
import UMTC.BraidColor.Evaluation
import UMTC.Extraction
import UMTC.Braid.Evaluation
import UMTC.Braid.Invariance
import UMTC.Braid.Examples
import UMTC.Presentation.Unit
import UMTC.Presentation.Gauge
import UMTC.Presentation.Anomaly

/-!
# Reconstruction from ordinary framed braids

The signature of the geometric linking matrix fixes the orientation convention.
The empty braid and positive unknots determine both normalization constants.
Once the signature corrections cancel, the probe construction and the
realization of all contractions give the unitary ribbon functor.
-/

public section

noncomputable section

namespace UMTC

/-- The ordinary surgery formula in a system of fusion coordinates. -/
@[expose] def Category.braidRT (C : Category) (b : FramedBraid) : ℂ :=
  (C.anomaly ^ b.signature)⁻¹ * C.toData.braidSum b

namespace Category

variable (C B : Category)

/-- Recover the total dimension and framing anomaly from ordinary unknots.
No meridian constructions enter this computation. -/
theorem normalization_of_braids (h : ∀ b, C.braidRT b = B.braidRT b) :
    C.D = B.D ∧ C.anomaly = B.anomaly := by
  apply Data.normalization C.coherent.modular.twist_ne B.coherent.modular.twist_ne
  · simpa only [braidRT, FramedBraid.signature_empty, zpow_zero, inv_one, one_mul,
      Data.braidSum_empty] using h .empty
  · intro p hp
    rw [C.lens_eq_braidSum C.coherent.modular, B.lens_eq_braidSum B.coherent.modular]
    simpa only [braidRT, FramedBraid.signature_unknot p hp, zpow_one] using h (.unknot p)

theorem equivalence_of_matching {e : C.Label ≃ B.Label} (he : Circuit.Test.Matching C B e) :
    Nonempty (C.Equivalence B) := by
  obtain ⟨E⟩ := ribbonEquiv_of_contracts C.toData B.toData e he.unit he.dim he.twist
    he.index_card he.contractions
  exact equivalence_of_gauge E

theorem equivalence_of_braids (h : ∀ b, C.braidRT b = B.braidRT b) :
    Nonempty (C.Equivalence B) := by
  obtain ⟨hD, hz⟩ := C.normalization_of_braids B h
  have hraw (b : FramedBraid) : C.toData.braidSum b = B.toData.braidSum b := by
    have he := h b
    rw [braidRT, braidRT, hz] at he
    exact mul_left_cancel₀ (inv_ne_zero (zpow_ne_zero _ B.anomaly_ne)) he
  obtain ⟨e, he⟩ := MarkedLink.matching_of_braidSum hD hraw
  exact C.equivalence_of_matching B he

theorem braid_iff :
    (∀ b, C.braidRT b = B.braidRT b) ↔ Nonempty (C.Equivalence B) := by
  refine ⟨C.equivalence_of_braids B, ?_⟩
  rintro ⟨E⟩ b
  rw [braidRT, braidRT, E.toRibbonEquiv.anomaly_eq, E.toRibbonEquiv.braidSum_eq]

end Category

namespace UnitaryModularCategory

variable (C : UnitaryModularCategory)

theorem braidRT_eq (b : FramedBraid) :
    C.braidRT b = C.presentation.system.braidRT b := by
  rw [braidRT, Category.braidRT, C.anomaly_eq, ← show b.signature = b.linkingSignature from
    b.signature_linkingMatrix, ← C.surgeryBraid_eq_coloredSurgery, C.surgeryBraid_eq,
    C.presentation.surgeryBraid_eq,
    Model.surgeryBraid_eq]

theorem total_ne_zero : C.D ≠ 0 :=
  C.total_in_coordinates.symm ▸ C.presentation.system.D_ne

theorem anomaly_ne_zero : C.anomaly ≠ 0 :=
  C.anomaly_eq.symm ▸ C.presentation.system.anomaly_ne

variable (D : UnitaryModularCategory)

/-- Recover both constants before passing to marked links. -/
theorem normalization_of_braids (h : ∀ b, C.braidRT b = D.braidRT b) :
    C.D = D.D ∧ C.anomaly = D.anomaly := by
  rw [C.total_in_coordinates, D.total_in_coordinates, C.anomaly_eq, D.anomaly_eq]
  apply C.presentation.system.normalization_of_braids D.presentation.system
  exact fun b => (C.braidRT_eq b).symm.trans ((h b).trans (D.braidRT_eq b))

/-- Ranks r and s require joint moments of order at most r^r + s^r - 1. -/
theorem equivalence_of_short_moments (hd : C.D = D.D)
    (h : ∀ l : List (MarkedLink C.Label),
      l.length < Fintype.card C.Label ^ Fintype.card C.Label +
        Fintype.card D.Label ^ Fintype.card C.Label →
      (∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) →
        C.jointMoment l = D.jointMoment l) :
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  rw [C.total_in_coordinates, D.total_in_coordinates] at hd
  obtain ⟨e, he⟩ := MarkedLink.matching_of_short_moments
    (C := C.presentation.system) (B := D.presentation.system) hd (fun l hn hl =>
      (C.jointMoment_eq l).symm.trans ((h l hn hl).trans (D.jointMoment_eq l)))
  exact (C.presentation.equivalence_iff D.presentation).mp ((coordinates_iff _ _).mp
    (C.presentation.system.equivalence_of_matching D.presentation.system he))

/-- Geometric joint moments on the label set of the first category suffice.
The common assignment obtained by interpolation fixes every contraction. -/
theorem equivalence_of_moments (hd : C.D = D.D)
    (h : ∀ l : List (MarkedLink C.Label),
      (∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) →
        C.jointMoment l = D.jointMoment l) :
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) :=
  C.equivalence_of_short_moments D hd (fun l _ => h l)

/-- No topological input is needed for classification on ordinary framed braids. -/
theorem classification :
    (∀ b, C.braidRT b = D.braidRT b) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  simp only [braidRT_eq]
  exact (C.presentation.system.braid_iff D.presentation.system).trans
    ((coordinates_iff _ _).trans (C.presentation.equivalence_iff D.presentation))

end UnitaryModularCategory

end UMTC
