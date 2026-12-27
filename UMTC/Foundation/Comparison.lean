module

public import UMTC.Foundation.Library
public import UMTC.Foundation.Observables
public import UMTC.Foundation.Presentation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Modular data on the original simple objects

The singleton sums used for the fusion coordinates are unitarily
isomorphic to the original simple representatives. Their modular
data agree with the library formulas. TauCeti uses inverse twists on
the diagonal of the T-matrix and the unnormalized S-matrix.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C]

namespace Foundation.Library

/-- The positive twist is the reciprocal of the corresponding diagonal entry. -/
theorem twist_eq (a : SimpleClasses C) {Y : C} (e : a.repr ≅ Y) (z : ℂ)
    (h : BalancedCategory.twist.hom.app Y = z • 𝟙 Y) :
    z = (tMatrix ℂ C a a)⁻¹ := by
  have hz : BalancedCategory.twist.hom.app a.repr = z • 𝟙 a.repr := by
    apply (cancel_mono e.hom).mp
    have hn := (BalancedCategory.twist (C := C)).hom.naturality e.hom
    simpa only [Functor.id_map, Functor.id_obj, h, Linear.comp_smul, Linear.smul_comp,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id] using hn.symm
  have et : endAlgEquivOfSimple ℂ a.repr
      (End.of (BalancedCategory.twist.inv.app a.repr)) = tMatrix ℂ C a a := by
    rw [tMatrix_apply_eq, balancedOfBraidedPivotal_pivotalOfBalanced]
  have hi : BalancedCategory.twist.inv.app a.repr = tMatrix ℂ C a a • 𝟙 a.repr :=
    (endAlgEquivOfSimple_apply_eq_iff _ _).mp et
  have ht := (BalancedCategory.twist (C := C)).hom_inv_id_app a.repr
  rw [hz, hi] at ht
  change (z • 𝟙 a.repr) ≫ (tMatrix ℂ C a a • 𝟙 a.repr) = 𝟙 a.repr at ht
  rw [Linear.smul_comp, CategoryTheory.Category.id_comp, smul_smul] at ht
  exact eq_inv_of_mul_eq_one_left
    (smul_left_injective ℂ (id_ne_zero a.repr) (ht.trans (one_smul ℂ _).symm))

end Foundation.Library

namespace UnitaryModularCategory

open Foundation Foundation.Library

variable [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]
    [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C]
    [RibbonCategory C] [Simple (𝟙_ C)]
    (hpos : PositiveOnSimples C)
    (hb : ∀ X Y : C, IsUnitary (β_ X Y).hom)
    (ht : ∀ X : C, IsUnitary (BalancedCategory.twist.hom.app X))
    (hd : PositiveDimensions C)
    (hS : Function.Injective (sMatrix ℂ C).mulVec)

local notation "U" => ofRibbon C hpos hb ht hd hS

theorem ofRibbon_strand (i : Labels C) :
    ∃ e : (indices C i).repr ≅ (U).strand i, IsUnitary e.hom := by
  let E := Biproducts.representatives (Library.simple C) (labels_bijective C) hpos hb ht
  exact ⟨(E.unitary i).toIso, by rw [IsUnitary.toIso_hom]; exact E.unitary i⟩

theorem ofRibbon_qtrace {X : C} (f : X ⟶ X) :
    (U).qtrace f = endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.trace f)) :=
  ((endAlgEquivOfSimple_apply_eq_iff (End.of (TauCeti.trace f)) ((U).qtrace f)).mpr
    ((U).trace_eq_smul f)).symm

theorem ofRibbon_d (i : Labels C) :
    (U).d i = simpleDim ℂ C (indices C i) := (hd (indices C i)).choose_spec.2.symm

theorem ofRibbon_D : (U).D = totalDimension C := by
  rw [D, totalDimension, ← (indices C).sum_comp]
  simp only [← ofRibbon_d C hpos hb ht hd hS, d, Complex.ofReal_re]
  rfl

theorem ofRibbon_hopf (i j : Labels C) :
    (U).hopf i j = sMatrix ℂ C (indices C i) (indices C j) / totalDimension C := by
  rw [← ofRibbon_D C hpos hb ht hd hS]
  rfl

theorem ofRibbon_twist (i : Labels C) :
    (U).twist i = (tMatrix ℂ C (indices C i) (indices C i))⁻¹ := by
  obtain ⟨e, _⟩ := ofRibbon_strand C hpos hb ht hd hS i
  exact Library.twist_eq C (indices C i) e _ ((U).twist_hom i)

/-- Fusion coordinates preserve the multiplicative central charge. -/
theorem ofRibbon_anomaly : (U).anomaly = Library.anomaly C := by
  rw [anomaly, Library.anomaly, ofRibbon_D, ← (indices C).sum_comp]
  apply congrArg (· / totalDimension C)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (congrArg (· ^ 2) (ofRibbon_d C hpos hb ht hd hS i))
    (ofRibbon_twist C hpos hb ht hd hS i)

end UnitaryModularCategory

end UMTC
