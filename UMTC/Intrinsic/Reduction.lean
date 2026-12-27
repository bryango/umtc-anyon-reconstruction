module

public import UMTC.Intrinsic.Exterior
public import UMTC.Intrinsic.SeparationMap
public import UMTC.Intrinsic.CouponsMap
public import UMTC.Intrinsic.MeridianMap
public import UMTC.Intrinsic.BraidMap
public import UMTC.Calculus.Reduction

/-!
# The intrinsic surgery sum in fusion coordinates

Pull the exterior back along the realization of each cable. Separated
fillings and genuine meridian operators both commute with realization.
The same holds for all colored closures of framed braid words.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace UMTC.Exterior

variable {C : PresentedCategory} (E : Exterior C)

/-- Evaluate the same exterior on morphisms expressed in orthogonal sum coordinates. -/
def coordinates : LinkExterior C.system where
  form L ρ := (E.form L ρ).compLinearMap fun _ => C.realization.F.mapLinearMap ℂ
  separate L ρ u := by
    change E.form L ρ (fun k => C.realization.F.map ((L.cable k).insert C.system ρ (u k))) = _
    simp only [C.map_insert, E.separate, C.separated_eq]

theorem colored_eq (L : BandLink) (ρ : L.Var → C.system.Label) (s : L.Port → C.system.Label) :
    E.colored L ρ s = E.coordinates.colored L ρ s := by
  change E.form L ρ _ = E.form L ρ (fun k =>
    C.realization.F.map (LinkExterior.meridian ((L.cable k).obj C.system ρ) (s k)))
  exact congrArg (E.form L ρ) (funext fun k => (C.map_meridian _ (s k)).symm)

theorem surgery_eq (L : BandLink) : E.surgery L = E.coordinates.surgery L := by
  simp only [surgery, LinkExterior.surgery, C.D_eq, C.d_eq, E.colored_eq]

theorem partition_coordinates (σ : SurgerySignature) (P : Surgery) :
    E.partition σ P = E.coordinates.partition σ P := by
  cases P <;> simp only [partition, LinkExterior.partition, LinkExterior.raw, C.anomaly_eq,
    C.surgeryBraid_eq, E.surgery_eq]

/-- The evaluation can be computed entirely from the finite fusion data. -/
theorem partition_eq (σ : SurgerySignature) (P : Surgery) :
    E.partition σ P = C.system.toData.Z σ P :=
  (E.partition_coordinates σ P).trans (E.coordinates.partition_eq σ P)

theorem independent (F : Exterior C) (σ : SurgerySignature) (P : Surgery) :
    E.partition σ P = F.partition σ P :=
  (E.partition_eq σ P).trans (F.partition_eq σ P).symm

end UMTC.Exterior
