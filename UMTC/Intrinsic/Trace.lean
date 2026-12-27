module

public import UMTC.Ambient.Presentation
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic

/-!
# Scalar trace in the given ribbon category

The chosen unit object is simple. Its endomorphisms identify canonically with ℂ,
so the spherical trace of any endomorphism has a well-defined scalar value.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

theorem unit_schur (f : 𝟙_ C.Carrier ⟶ 𝟙_ C.Carrier) :
    ∃! z : ℂ, f = z • 𝟙 (𝟙_ C.Carrier) := by
  let u : 𝟙_ C.Carrier ≅ C.bases.T (Model.unitObj C.system) :=
    { hom := C.bases.ε
      inv := TauCeti.dagger C.bases.ε
      hom_inv_id := ((isUnitary_iff _).mp C.bases.ε_unitary).1
      inv_hom_id := ((isUnitary_iff _).mp C.bases.ε_unitary).2 }
  let i := C.bases.toSums.simpleIso C.system.unit ≪≫ u.symm
  refine (existsUnique_congr (p := fun z : ℂ => i.hom ≫ f ≫ i.inv = z • 𝟙 _) ?_).mp
    (C.bases.schur C.system.unit _)
  intro z
  rw [← cancel_epi i.hom, ← cancel_mono i.inv]
  simp only [CategoryTheory.Category.assoc, Linear.comp_smul, Linear.smul_comp,
    CategoryTheory.Category.id_comp, Iso.hom_inv_id]

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- Scalar of the trace for the canonical spherical structure induced by the twist. -/
def qtrace {X : C.Carrier} (f : X ⟶ X) : ℂ :=
  (C.unit_schur (TauCeti.trace f)).exists.choose

theorem trace_eq_smul {X : C.Carrier} (f : X ⟶ X) :
    TauCeti.trace f = C.qtrace f • 𝟙 (𝟙_ C.Carrier) :=
  (C.unit_schur (TauCeti.trace f)).exists.choose_spec

theorem qtrace_eq_of_trace {X : C.Carrier} (f : X ⟶ X) {z : ℂ}
    (h : TauCeti.trace f = z • 𝟙 (𝟙_ C.Carrier)) : C.qtrace f = z :=
  (C.unit_schur (TauCeti.trace f)).unique (C.trace_eq_smul f) h

theorem qtrace_cyclic {X Y : C.Carrier} (f : X ⟶ Y) (g : Y ⟶ X) :
    C.qtrace (f ≫ g) = C.qtrace (g ≫ f) :=
  C.qtrace_eq_of_trace _ ((TauCeti.trace_comm f g).trans (C.trace_eq_smul _))

end UMTC.PresentedCategory
