module

public import UMTC.Foundation.Biproducts
public import UMTC.Foundation.Conditions

/-!
# From the standard categorical hypotheses to a unitary modular category

Use the simple isomorphism classes and the unnormalized Hopf matrix of TauCeti.
No choices of fusion multiplicities, simple duals or orthogonal bases occur
in the hypotheses. The category of objects and morphisms is unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation

universe u v w

/-- Permuting the indices and normalizing by a nonzero scalar preserve injectivity. -/
theorem injective_reindex {I : Type} {J : Type w} [Fintype I] [Fintype J]
    (e : I ≃ J) (S : Matrix J J ℂ) (d : ℂ) (hd : d ≠ 0)
    (h : Function.Injective S.mulVec) :
    Function.Injective (Matrix.of fun i j => S (e i) (e j) / d).mulVec := by
  intro x y hxy
  have hx : ∀ f : I → ℂ, ∀ i : I,
      S.mulVec (f ∘ e.symm) (e i) = d * (Matrix.of fun i j => S (e i) (e j) / d).mulVec f i := by
    intro f i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← e.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply, Function.comp_apply, e.symm_apply_apply, ← mul_assoc,
      mul_div_cancel₀ _ hd]
  have he : x ∘ e.symm = y ∘ e.symm := by
    apply h
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hx, hx, hxy]
  funext i
  simpa using congrFun he (e i)

namespace Library

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Simple (𝟙_ C)]

theorem trace_dim (a : SimpleClasses C) (d : ℝ) (h : simpleDim ℂ C a = (d : ℂ)) :
    TauCeti.trace (𝟙 a.repr) = (d : ℂ) • 𝟙 (𝟙_ C) := by
  rw [trace_eq_leftTrace, leftTrace_id]
  rw [Iso.simpleDim_eq_of_iso (i := a) (Iso.refl _)] at h
  exact (endAlgEquivOfSimple_apply_eq_iff (End.of (leftDim a.repr)) (d : ℂ)).mp h

theorem hopf (a b : SimpleClasses C) :
    TauCeti.trace ((β_ a.repr b.repr).hom ≫ (β_ b.repr a.repr).hom) =
      sMatrix ℂ C a b • 𝟙 (𝟙_ C) := by
  rw [trace_eq_leftTrace, Iso.sMatrix_eq_of_iso (i := a) (j := b) (Iso.refl _) (Iso.refl _)]
  exact (endAlgEquivOfSimple_smul_id (k := ℂ)
    (End.of (leftTrace ((β_ a.repr b.repr).hom ≫ (β_ b.repr a.repr).hom)))).symm

variable [Fintype (SimpleClasses C)]

abbrev Labels := Fin (Fintype.card (SimpleClasses C))
def indices : Labels C ≃ SimpleClasses C := (Fintype.equivFin _).symm
abbrev simple (i : Labels C) : C := (indices C i).repr

omit [Linear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [BalancedCategory C] [RibbonCategory C] [Simple (𝟙_ C)] in
theorem labels_bijective : Function.Bijective (fun i => SimpleClasses.classOf (simple C i)) := by
  simp only [simple, SimpleClasses.classOf_repr]
  exact (indices C).bijective

variable (hd : PositiveDimensions C)

def dim (i : Labels C) : ℝ := (hd (indices C i)).choose

omit [RibbonCategory C] in
theorem dim_pos (i : Labels C) : 0 < dim C hd i := (hd _).choose_spec.1

theorem dim_trace (i : Labels C) :
    TauCeti.trace (𝟙 (simple C i)) = (dim C hd i : ℂ) • 𝟙 (𝟙_ C) :=
  trace_dim C _ _ (hd _).choose_spec.2

def total : ℂ := Real.sqrt (∑ i, dim C hd i ^ 2)

omit [RibbonCategory C] in
theorem total_ne : total C hd ≠ 0 := by
  have h : 0 < ∑ i, dim C hd i ^ 2 :=
    Finset.sum_pos (fun i _ => pow_pos (dim_pos C hd i) 2)
      ⟨(indices C).symm (SimpleClasses.classOf (𝟙_ C)), Finset.mem_univ _⟩
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos h).ne'

def normalized (a b : Labels C) : ℂ := sMatrix ℂ C (indices C a) (indices C b) / total C hd

theorem normalized_trace (a b : Labels C) :
    TauCeti.trace ((β_ (simple C a) (simple C b)).hom ≫ (β_ (simple C b) (simple C a)).hom) =
      (total C hd * normalized C hd a b) • 𝟙 (𝟙_ C) := by
  rw [normalized, mul_div_cancel₀ _ (total_ne C hd)]
  exact hopf C _ _

end Library

end UMTC.Foundation

namespace UMTC.UnitaryModularCategory

open UMTC.Foundation
open UMTC.Foundation.Library

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]
    [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerMonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Simple (𝟙_ C)]
    (hpos : PositiveOnSimples C)
    (hb : ∀ X Y : C, IsUnitary (β_ X Y).hom)
    (ht : ∀ X : C, IsUnitary (BalancedCategory.twist.hom.app X))
    (hd : PositiveDimensions C)

/-- A finite semisimple unitary ribbon category with positive dimensions and
nondegenerate Hopf pairing supplies the entire input to reconstruction. -/
def ofRibbon (hS : Function.Injective (sMatrix ℂ C).mulVec) : UnitaryModularCategory :=
  Biproducts.modular (Library.simple C) (labels_bijective C) hpos hb ht
    (Library.dim C hd) (Library.dim_pos C hd) (Library.dim_trace C hd) (normalized C hd)
    (normalized_trace C hd)
    (injective_reindex (indices C) (sMatrix ℂ C) (total C hd) (total_ne C hd) hS)

theorem ofRibbon_carrier (hS : Function.Injective (sMatrix ℂ C).mulVec) :
    (ofRibbon C hpos hb ht hd hS).Carrier = C := rfl

end UMTC.UnitaryModularCategory
