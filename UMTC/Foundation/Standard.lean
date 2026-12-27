module

public import UMTC.Foundation.Category
public import UMTC.Tensor.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# A unitary modular tensor category

The input uses orthogonal sums of simple representatives in a linear
dagger ribbon category. Quantum dimensions are positive for the
spherical structure of the ribbon twist. Modularity is the unitarity
of the normalized matrix of Hopf link traces.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC

universe u v

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- A finite semisimple unitary ribbon category with simple unit,
positive dimensions and unitary normalized Hopf pairing. -/
structure UnitaryModularCategory where
  A : Foundation.Semisimple.{u,v}
  sums : A.Sums
  dim : A.Label → ℝ
  dim_pos : ∀ a, 0 < dim a
  dim_trace : ∀ a, TauCeti.trace (𝟙 (A.S a)) = (dim a : ℂ) • 𝟙 (𝟙_ A.Carrier)
  hopf : A.Label → A.Label → ℂ
  hopf_trace : ∀ a b, TauCeti.trace
      ((β_ (A.S a) (A.S b)).hom ≫ (β_ (A.S b) (A.S a)).hom) =
    ((Real.sqrt (∑ i, dim i ^ 2) : ℂ) * hopf a b) • 𝟙 (𝟙_ A.Carrier)
  columns : ∀ x y, ∑ s, hopf s x * star (hopf s y) = Tensor.delta x y

namespace UnitaryModularCategory

variable (C : UnitaryModularCategory)

abbrev Carrier := C.A.Carrier
abbrev Label := C.A.Label
abbrev strand (a : C.Label) := C.A.S a
abbrev d (a : C.Label) : ℂ := C.dim a
def D : ℂ := Real.sqrt (∑ i, C.dim i ^ 2)

theorem unit_schur (f : 𝟙_ C.Carrier ⟶ 𝟙_ C.Carrier) :
    ∃! z : ℂ, f = z • 𝟙 (𝟙_ C.Carrier) := by
  let i : C.A.S C.A.unit ≅ 𝟙_ C.Carrier :=
    { hom := dagger C.sums.ε
      inv := C.sums.ε
      hom_inv_id := ((isUnitary_iff _).mp C.sums.ε_unitary).2
      inv_hom_id := ((isUnitary_iff _).mp C.sums.ε_unitary).1 }
  refine (existsUnique_congr (p := fun z : ℂ => i.hom ≫ f ≫ i.inv = z • 𝟙 _) ?_).mp
    (C.sums.schur C.A.unit _)
  intro z
  constructor
  · intro h
    have hu := congrArg (fun g => i.inv ≫ g ≫ i.hom) h
    simpa only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      CategoryTheory.Category.comp_id, Linear.smul_comp, Linear.comp_smul,
      CategoryTheory.Category.id_comp] using hu
  · intro h
    rw [h, Linear.smul_comp, Linear.comp_smul, CategoryTheory.Category.id_comp, Iso.hom_inv_id]

/-- The canonical ribbon trace, as a complex number. -/
def qtrace {X : C.Carrier} (f : X ⟶ X) : ℂ :=
  (C.unit_schur (TauCeti.trace f)).exists.choose

theorem trace_eq_smul {X : C.Carrier} (f : X ⟶ X) :
    TauCeti.trace f = C.qtrace f • 𝟙 (𝟙_ C.Carrier) :=
  (C.unit_schur (TauCeti.trace f)).exists.choose_spec

/-- The twist scalar on a simple object. -/
def twist (a : C.Label) : ℂ :=
  C.qtrace (BalancedCategory.twist.hom.app (C.strand a)) / C.d a

/-- The multiplicative central charge. -/
def anomaly : ℂ := (∑ a, C.d a ^ 2 * C.twist a) / C.D

end UnitaryModularCategory

end UMTC
