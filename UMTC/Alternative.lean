module

public import UMTC.Intrinsic.Classification
public import UMTC.Extraction
public import UMTC.Geometry.Manifold

/-!
# Alternative expressions in fusion coordinates

These corollaries use the local exterior interface for diagrams with
specified meridians. The main braid and three-manifold theorems
have separate proofs using only ordinary Artin words.
-/

public section

namespace UMTC

/-- A unitary modular category is determined up to unitary ribbon equivalence
by its values on closed connected oriented surgery presentations. -/
theorem partition_iff (C B : Category) :
    (∀ P : Surgery, C.partition P = B.partition P) ↔ Nonempty (Model.RibbonEquivalence C B) :=
  (classification C B linkingSignature).trans (coordinates_iff C B)

/-- The same classification directly from the categorical surgery sums,
with any admissible choice of the colored exterior on each side. -/
theorem surgery_iff (C B : Category) (E : LinkExterior C) (F : LinkExterior B)
    (σ : SurgerySignature) :
    (∀ P, E.partition σ P = F.partition σ P) ↔ Nonempty (Model.RibbonEquivalence C B) := by
  simp only [LinkExterior.partition_eq]
  exact (classification C B σ).trans (coordinates_iff C B)

/-- Descent to closed manifolds using the two surgery computation rules. -/
theorem closed_iff {M : Type*} (S : SurgeryModel M) (C B : Category)
    (ZC ZB : M → ℂ) (hc : S.Computes C ZC) (hb : S.Computes B ZB) :
    (∀ m : M, ZC m = ZB m) ↔ Nonempty (Model.RibbonEquivalence C B) :=
  (classification_on_model S C B ZC ZB hc hb).trans (coordinates_iff C B)

/-- Classification of the original categories, with fusion bases for evaluating the links.
The equivalence may act arbitrarily on objects and on the chosen bases. -/
theorem classify (C : PresentedCategory) (D : PresentedCategory) :
    (∀ P : Surgery, C.system.partition P = D.system.partition P) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) :=
  (partition_iff C.system D.system).trans (C.equivalence_iff D)

/-- All colors, operators, and traces are evaluated in the two given categories. -/
theorem intrinsic_iff (C : PresentedCategory) (D : PresentedCategory)
    (E : Exterior C) (F : Exterior D) (σ : SurgerySignature) :
    (∀ P, E.partition σ P = F.partition σ P) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  simp only [Exterior.partition_coordinates]
  exact (surgery_iff _ _ E.coordinates F.coordinates σ).trans (C.equivalence_iff D)

/-- The oriented RT invariant on closed connected three-manifolds determines a
unitary modular tensor category up to unitary ribbon equivalence.
The hypotheses specify the surgery presentation theorem and the RT computation rule. -/
theorem presented_rt_iff (S : SurgeryModel OrientedThreeManifold)
    (C : PresentedCategory) (D : PresentedCategory)
    (ZC ZD : OrientedThreeManifold → ℂ)
    (hC : S.HasExteriorFormula C ZC) (hD : S.HasExteriorFormula D ZD) :
    (∀ M : ClosedThreeManifold, ZC M.toClass = ZD M.toClass) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  rw [← classification_rt S C D ZC ZD hC hD]
  exact ⟨fun h M => Quotient.inductionOn M h, fun h M => h M.toClass⟩

end UMTC
