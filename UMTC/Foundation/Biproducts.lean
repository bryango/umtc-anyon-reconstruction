module

public import UMTC.Foundation.OrthogonalSums
public import UMTC.Foundation.Representatives
public import UMTC.Foundation.Nondegenerate
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unitary modular categories from finite semisimplicity

Start with a ribbon category having finite-dimensional Hom spaces and a
finite list of simple representatives. Positivity provides the orthogonal
decompositions, including the comparison with the simple tensor unit.
The category, tensor structure, dagger and twist are unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Biproducts

universe u v

variable {C : Type u} [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]

theorem schur (S : C) [Simple S] (f : S ⟶ S) : ∃! z : ℂ, f = z • 𝟙 _ := by
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id ℂ f
  exact ⟨z, hz.symm, fun y hy => smul_left_injective ℂ (id_ne_zero S) (hy.symm.trans hz.symm)⟩

variable [IsFiniteSemisimpleCategory C] [DaggerCategory C] [DaggerPreadditive C]
    [DaggerLinear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [DaggerMonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Simple (𝟙_ C)]
    {I : Type} [Fintype I] (s : I → C) [∀ i, Simple (s i)]
    (hs : Function.Bijective fun i => SimpleClasses.classOf (s i))
    (hpos : PositiveOnSimples C)
    (hb : ∀ X Y : C, IsUnitary (β_ X Y).hom)
    (ht : ∀ X : C, IsUnitary (BalancedCategory.twist.hom.app X))

/-- Choose the simple label of the unit and realize sums as ordinary biproducts. -/
abbrev category : Semisimple where
  Carrier := C
  Label := I
  unit := (simple_unitary s hs hpos (𝟙_ C)).choose
  T _ _ := sum s
  braid_unitary := hb
  twist_unitary := ht

/-- The chosen orthogonal resolutions give the data of a family of representatives. -/
def representatives : (category s hs hpos hb ht).Representatives where
  s := s
  schur a := schur (s a)
  disjoint := disjoint s hs
  incl x := (sum_resolution s hs hpos x).some.incl
  isometry x := (sum_resolution s hs hpos x).some.isometry
  orthogonal {_ _ x} := (sum_resolution s hs hpos x).some.orthogonal
  resolution x := (sum_resolution s hs hpos x).some.total
  onto := onto s hs hpos
  ε := (simple_unitary s hs hpos (𝟙_ C)).choose_spec.choose
  ε_unitary := (simple_unitary s hs hpos (𝟙_ C)).choose_spec.choose_spec

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- Positive dimensions and nondegeneracy of the normalized Hopf pairing
on the original representatives suffice to produce a unitary modular category. -/
def modular (dim : I → ℝ) (hd : ∀ a, 0 < dim a)
    (htrace : ∀ a, TauCeti.trace (𝟙 (s a)) = (dim a : ℂ) • 𝟙 (𝟙_ C))
    (hopf : I → I → ℂ)
    (hh : ∀ a b, TauCeti.trace ((β_ (s a) (s b)).hom ≫ (β_ (s b) (s a)).hom) =
      ((Real.sqrt (∑ i, dim i ^ 2) : ℂ) * hopf a b) • 𝟙 (𝟙_ C))
    (hmod : Function.Injective (Matrix.of hopf).mulVec) :
    UnitaryModularCategory :=
  let E := representatives s hs hpos hb ht
  E.modular dim hd htrace hopf hh
    ((E.sums.hopf_unitary_iff dim hd
      (fun a => (E.trace_singleton a).trans (htrace a)) hopf
      (fun a b => (E.hopf_singleton a b).trans (hh a b))).mp hmod)

end UMTC.Foundation.Biproducts
