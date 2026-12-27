module

public import UMTC.Statement
public import UMTC.Presentation.Anomaly
import UMTC.Reconstruction
import UMTC.Calculus.Reduction
import UMTC.Calculus.Extension
import UMTC.Presentation.Unit

/-!
# Classification by oriented partition functions
-/

public section

namespace UMTC

theorem classification (C B : Category) (σ : SurgerySignature) :
    (∀ P, C.toData.Z σ P = B.toData.Z σ P) ↔ Nonempty (C.Equivalence B) := by
  rw [reconstruction σ C.coherent.modular B.coherent.modular B.anomaly_ne]
  exact ⟨fun ⟨E⟩ => Category.equivalence_of_gauge E, fun ⟨E⟩ => ⟨E.toRibbonEquiv⟩⟩

theorem SurgeryModel.Computes.reduced {M : Type*} {S : SurgeryModel M} {C : Category}
    {Z : M → ℂ} (h : S.Computes C Z) (P : Surgery) :
    Z (S.fill P) = C.toData.Z S.signature P := by
  obtain ⟨E, he⟩ := h
  rw [he, E.partition_eq]

/-- A model may retain all of its presentations, including repetitions. -/
def SurgeryModel.presentations (σ : SurgerySignature) : SurgeryModel Surgery where
  fill := id
  covers := Function.surjective_id
  signature := σ

theorem computes_presentations (C : Category) :
    (SurgeryModel.presentations linkingSignature).Computes C C.partition := by
  obtain ⟨E⟩ := LinkExterior.exists C
  exact ⟨E, fun P => (E.partition_eq linkingSignature P).symm⟩

theorem classification_on_model {M : Type*} (S : SurgeryModel M) (C B : Category)
    (ZC ZB : M → ℂ) (hc : S.Computes C ZC) (hb : S.Computes B ZB) :
    (∀ m, ZC m = ZB m) ↔ Nonempty (C.Equivalence B) := by
  rw [← classification C B S.signature]
  constructor
  · intro h P
    rw [← hc.reduced, ← hb.reduced, h]
  · intro h m
    obtain ⟨P, rfl⟩ := S.covers m
    rw [hc.reduced, hb.reduced, h]

end UMTC
