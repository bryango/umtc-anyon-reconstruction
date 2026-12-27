module

public import UMTC.Foundation.Standard
public import UMTC.Foundation.FusionBases
public import UMTC.Foundation.Bases
import UMTC.Foundation.Coherence
import UMTC.Foundation.NormalizeDual
import UMTC.Foundation.Entries
import UMTC.Foundation.Orthogonal
import UMTC.Foundation.LawAssoc
import UMTC.Foundation.LawBraid
import UMTC.Foundation.LawUnit

/-!
# Every unitary modular category admits fusion coordinates

Choose the orthogonal splittings of the products of simple objects.
Schur's lemma gives the matrices of the associator and braiding.
All the coherence equations have already been deduced from the
corresponding categorical diagrams. The presentation retains precisely
the original carrier, morphisms, structural maps and simple representatives.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.UnitaryModularCategory

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable (C : UnitaryModularCategory)

/-- The twist computed by closing a single strand is its scalar endomorphism. -/
theorem twist_hom (a : C.Label) :
    BalancedCategory.twist.hom.app (C.strand a) = C.twist a • 𝟙 _ := by
  obtain ⟨z, hz, _⟩ := C.sums.schur a (BalancedCategory.twist.hom.app (C.strand a))
  have ht := C.trace_eq_smul (BalancedCategory.twist.hom.app (C.strand a))
  have hv : C.qtrace (BalancedCategory.twist.hom.app (C.strand a)) = z * C.d a := by
    apply (C.unit_schur (TauCeti.trace (BalancedCategory.twist.hom.app (C.strand a)))).unique ht
    rw [hz, TauCeti.trace_smul, C.dim_trace, smul_smul]
  rw [twist, hv, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (C.dim_pos a).ne')]
  exact hz

local notation "B" => C.sums.fusionBasis

theorem standard_duals : ∃ D : (B).Duality, D.dim = C.dim :=
  (B).duality_of_positive C.dim C.dim_pos C.dim_trace

def duals : (B).Duality := C.standard_duals.choose

theorem duals_dim : C.duals.dim = C.dim := C.standard_duals.choose_spec

def modular : C.duals.Modular where
  twist := C.twist
  twist_hom := C.twist_hom
  hopf := C.hopf
  hopf_trace a b := by
    unfold Foundation.Raw.Basis.Duality.totalC Foundation.Raw.Basis.Duality.total
    rw [C.duals_dim]
    exact C.hopf_trace a b
  columns := C.columns

local notation "G" => C.sums.fusionBasis.fusion

/-- Matrix entries exist by Schur's lemma, and their support follows from naturality. -/
theorem matrix_entries : ∃ (f : (G).FM) (r : (G).RM),
    (G).FEntries f ∧ (G).REntries r ∧ (G).FSupports f ∧ (G).RSupports r :=
  (B).orth.entries

def F : (G).FM := C.matrix_entries.choose
def R : (G).RM := C.matrix_entries.choose_spec.choose

theorem entries : (G).FEntries C.F ∧ (G).REntries C.R ∧
    (G).FSupports C.F ∧ (G).RSupports C.R :=
  C.matrix_entries.choose_spec.choose_spec

theorem coherent : (C.modular.data C.F C.R).Coherence (C.modular.duality C.F C.R) :=
  C.modular.coherence C.F C.R C.entries.1 C.entries.2.1 C.entries.2.2.1 C.entries.2.2.2

theorem frame_laws : (C.modular.bases C.F C.R C.coherent).frame.Laws where
  assoc := C.modular.law_assoc C.F C.R C.coherent C.entries.1 C.entries.2.2.1
  braid := C.modular.law_braid C.F C.R C.coherent C.entries.2.1 C.entries.2.2.2
  left := C.modular.law_left C.F C.R C.coherent
  right := C.modular.law_right C.F C.R C.coherent
  twist := C.modular.law_twist C.F C.R C.coherent

/-- A presentation of the given category on its original objects and morphisms. -/
def presentation : PresentedCategory where
  Carrier := C.Carrier
  system := C.modular.system C.F C.R C.coherent
  bases := C.modular.bases C.F C.R C.coherent
  laws := C.frame_laws

theorem presentation_carrier : C.presentation.Carrier = C.Carrier := rfl

theorem presentation_label : C.presentation.system.Label = C.Label := rfl

theorem presentation_incl (X : Model.Obj C.presentation.system) (x : X.ι) :
    C.presentation.bases.incl X x = C.sums.incl X.grade x := rfl

end UMTC.UnitaryModularCategory
