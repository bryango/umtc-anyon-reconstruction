module

public import UMTC.Intrinsic.Statement
public import UMTC.Intrinsic.Reduction
public import UMTC.Intrinsic.Extension
public import UMTC.Ambient.Classification
public import UMTC.Classification
import UMTC.Extraction

/-!
# Reconstruction from the surgery rule in the given category
-/

public section

namespace UMTC

variable {M : Type*} (S : SurgeryModel M) (C : PresentedCategory)

/-- The surgery rule is unchanged by passage to fusion coordinates. -/
theorem SurgeryModel.hasExteriorFormula_iff (Z : M → ℂ) :
    S.HasExteriorFormula C Z ↔ S.Computes C.system Z := by
  constructor
  · rintro ⟨E, h⟩
    exact ⟨E.coordinates, fun P => (h P).trans (E.partition_coordinates S.signature P)⟩
  · intro h
    obtain ⟨E⟩ := Exterior.exists C
    exact ⟨E, fun P => (h.reduced P).trans (E.partition_eq S.signature P).symm⟩

/-- One way to retain all surgery representatives of every manifold. -/
theorem exterior_presentations :
    (SurgeryModel.presentations linkingSignature).HasExteriorFormula C C.system.partition :=
  ((SurgeryModel.presentations linkingSignature).hasExteriorFormula_iff C _).mpr (computes_presentations _)

/-- Descent to any surjective surgery presentation with the usual computation rule. -/
theorem classification_rt (D : PresentedCategory) (ZC ZD : M → ℂ)
    (hC : S.HasExteriorFormula C ZC) (hD : S.HasExteriorFormula D ZD) :
    (∀ m, ZC m = ZD m) ↔ Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) :=
  (classification_on_model S C.system D.system ZC ZD
    ((S.hasExteriorFormula_iff C ZC).mp hC) ((S.hasExteriorFormula_iff D ZD).mp hD)).trans
    ((coordinates_iff _ _).trans (C.equivalence_iff D))

end UMTC
