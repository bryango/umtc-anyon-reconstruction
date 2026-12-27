module

public import UMTC.Foundation.Orthonormal
public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TauCeti.CategoryTheory.Dagger.Biproduct
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Orthogonal decompositions of objects

A positive dagger gives an inner product on each multiplicity space.
For an orthonormal basis, the adjoints are the dual basis in the
opposite Hom space. The semisimple resolution of the identity then
gives a decomposition into pairwise orthogonal simple summands.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped Classical

namespace UMTC.Foundation

universe u v

/-- A resolution of the identity by the inclusions of a finite family. -/
structure Resolution {C : Type u} [CategoryTheory.Category.{v} C] [Preadditive C]
    [DaggerCategory C] {J : Type} [Fintype J] (f : J → C) (X : C) where
  incl : ∀ j, f j ⟶ X
  isometry : ∀ j, incl j ≫ dagger (incl j) = 𝟙 _
  orthogonal : ∀ {i j}, i ≠ j → incl i ≫ dagger (incl j) = 0
  total : ∑ j, dagger (incl j) ≫ incl j = 𝟙 X

namespace Resolution

variable {C : Type u} [CategoryTheory.Category.{v} C] [Preadditive C] [DaggerCategory C]
    {J : Type} [Fintype J] {f : J → C} {X Y : C} (R : Resolution f X)

/-- The projections of an orthogonal sum are the adjoints of the inclusions. -/
def bicone : Bicone f where
  pt := X
  ι := R.incl
  π j := dagger (R.incl j)
  ι_π i j := by
    by_cases h : i = j
    · subst j
      simpa only [dite_eq_left rfl, eqToHom_refl] using R.isometry i
    · rw [dite_eq_right h, R.orthogonal h]

theorem isOrthogonal : R.bicone.IsOrthogonal :=
  (Bicone.isOrthogonal_iff R.bicone).mpr fun j => dagger_dagger (R.incl j)

/-- The resolution equation is the remaining biproduct axiom. -/
def isBilimit : R.bicone.IsBilimit := isBilimitOfTotal R.bicone R.total

include R in
theorem hasOrthogonalBiproduct : HasOrthogonalBiproduct f :=
  ⟨⟨⟨R.bicone, R.isBilimit⟩, R.isOrthogonal⟩⟩

include R in
/-- Orthogonal sums of the same family are unitarily isomorphic. -/
theorem unitary (Q : Resolution f Y) : ∃ i : X ≅ Y, IsUnitary i.hom :=
  ⟨_, R.isOrthogonal.isUnitary_conePointUniqueUpToIso_hom Q.isOrthogonal
    R.isBilimit.isLimit Q.isBilimit.isLimit⟩

end Resolution

/-- Positivity of the dagger on arrows from simple objects. -/
def PositiveOnSimples (C : Type u) [CategoryTheory.Category.{v} C] [Preadditive C]
    [Linear ℂ C] [DaggerCategory C] : Prop :=
  ∀ (S : C) [Simple S] (X : C) (f : S ⟶ X), f ≠ 0 →
    ∃ r : ℝ, 0 < r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 _

namespace Biproducts

variable {C : Type u} [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
    {I : Type} (s : I → C) [∀ i, Simple (s i)]
    (hs : Function.Bijective fun i => SimpleClasses.classOf (s i))

/-- Indices for the copies of one simple in an object. -/
abbrev Mult (X : C) (a : I) := Fin (Module.finrank ℂ (s a ⟶ X))

/-- All simple summands of an object, counted with multiplicity. -/
abbrev Copies (X : C) := Σ a : I, Mult s X a

include hs in
omit [Linear ℂ C] in
theorem disjoint {a b : I} (h : a ≠ b) (f : s a ⟶ s b) : f = 0 := by
  by_contra hf
  exact h (hs.1 (SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨f, hf⟩))

variable [Fintype I] [IsFiniteSemisimpleCategory C]
    [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] (hpos : PositiveOnSimples C)

include hs hpos in
/-- Every object has an orthogonal resolution by simple summands. -/
theorem resolution (X : C) : Nonempty (Resolution (fun i : Copies s X => s i.1) X) := by
  choose b hb using fun a => exists_orthonormal_basis (s a) X (hpos (s a) X)
  refine ⟨⟨fun i => b i.1 i.2, ?_, ?_, ?_⟩⟩
  · intro i
    exact (hb i.1 i.2 i.2).trans (ite_eq_left rfl)
  · rintro ⟨a, i⟩ ⟨d, j⟩ h
    by_cases had : a = d
    · subst d
      exact (hb a i j).trans (ite_eq_right (fun hij => h (congrArg (Sigma.mk a) hij)))
    · exact disjoint s hs had _
  · have hg (a : I) (i : Mult s X a) : dagger (b a i) = (b a).homDual i :=
      ((b a).eq_homDual_iff _ i).mpr (fun j => hb a j i)
    rw [Fintype.sum_sigma]
    simp only [hg]
    exact sum_sum_homDual_comp_eq_id_of_bijective (k := ℂ) s hs X b

include hs hpos in
/-- A simple object is unitarily isomorphic to one of the representatives. -/
theorem simple_unitary (X : C) [Simple X] :
    ∃ (a : I) (ε : X ⟶ s a), IsUnitary ε := by
  obtain ⟨R⟩ := resolution s hs hpos X
  have hn : Nonempty (Copies s X) := by
    by_contra! h
    exact id_ne_zero X (by simpa only [Fintype.sum_empty] using R.total.symm)
  obtain ⟨i⟩ := hn
  have hi : R.incl i ≠ 0 := by
    intro h
    exact id_ne_zero (s i.1) (by rw [← R.isometry i, h, zero_comp])
  let := isIso_of_hom_simple hi
  refine ⟨i.1, dagger (R.incl i), IsUnitary.dagger ?_⟩
  refine (isUnitary_iff _).mpr ⟨R.isometry i, ?_⟩
  rw [← cancel_epi (R.incl i), ← CategoryTheory.Category.assoc, R.isometry,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

end Biproducts

end UMTC.Foundation
