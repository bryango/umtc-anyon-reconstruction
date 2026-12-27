module

public import UMTC.Foundation.Standard
import TauCeti.CategoryTheory.Monoidal.Pivotal.Braided

/-!
# Arbitrary representatives of simple objects

Given a finite family of simples and orthogonal sums, the inclusion
of a simple object in its singleton sum is unitary. It identifies
the chosen representatives with the corresponding singleton sums.
Conjugation by this comparison preserves traces and the Hopf pairing.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Semisimple

/-- The simple representatives can be chosen independently of the direct sums. -/
structure Representatives (A : Semisimple) where
  s : A.Label → A.Carrier
  schur : ∀ a (f : s a ⟶ s a), ∃! z : ℂ, f = z • 𝟙 _
  disjoint : ∀ {a b}, a ≠ b → ∀ f : s a ⟶ s b, f = 0
  incl : ∀ {ι : Type} [Fintype ι] (x : ι → A.Label) (i : ι), s (x i) ⟶ A.T ι x
  isometry : ∀ {ι : Type} [Fintype ι] (x : ι → A.Label) i, incl x i ≫ dagger (incl x i) = 𝟙 _
  orthogonal : ∀ {ι : Type} [Fintype ι] {x : ι → A.Label} {i j}, i ≠ j →
    incl x i ≫ dagger (incl x j) = 0
  resolution : ∀ {ι : Type} [Fintype ι] (x : ι → A.Label), ∑ i, dagger (incl x i) ≫ incl x i = 𝟙 _
  onto : ∀ Y, ∃ (ι : Type) (_ : Fintype ι) (x : ι → A.Label), ∃ i : A.T ι x ≅ Y, IsUnitary i.hom
  ε : 𝟙_ A.Carrier ⟶ s A.unit
  ε_unitary : IsUnitary ε

namespace Representatives

variable {A : Semisimple} (E : A.Representatives)

/-- The canonical comparison with the singleton sum. -/
abbrev j (a : A.Label) : E.s a ⟶ A.S a := E.incl (fun _ : Unit => a) ()

theorem unitary (a : A.Label) : IsUnitary (E.j a) := by
  refine (isUnitary_iff _).mpr ⟨E.isometry _ _, ?_⟩
  have h := E.resolution (fun _ : Unit => a)
  rw [Fintype.sum_unique] at h
  exact h

include E in
theorem schur_singleton (a : A.Label) (f : A.S a ⟶ A.S a) : ∃! z : ℂ, f = z • 𝟙 _ := by
  let i := (E.unitary a).toIso
  refine (existsUnique_congr (p := fun z : ℂ => i.hom ≫ f ≫ i.inv = z • 𝟙 _) ?_).mp
    (E.schur a _)
  intro z
  rw [← cancel_epi i.hom, ← cancel_mono i.inv]
  simp only [CategoryTheory.Category.assoc, Linear.comp_smul, Linear.smul_comp,
    CategoryTheory.Category.id_comp, Iso.hom_inv_id]

include E in
theorem disjoint_singleton {a b : A.Label} (h : a ≠ b) (f : A.S a ⟶ A.S b) : f = 0 := by
  let i := (E.unitary a).toIso
  let j := (E.unitary b).toIso
  rw [← cancel_epi i.hom, ← cancel_mono j.inv, Limits.comp_zero, Limits.zero_comp]
  exact E.disjoint h _

/-- Use the singleton sums as the simple representatives. -/
def sums : A.Sums where
  schur := E.schur_singleton
  disjoint := E.disjoint_singleton
  incl x i := dagger (E.j (x i)) ≫ E.incl x i
  isometry x i := by
    rw [dagger_comp, dagger_dagger, CategoryTheory.Category.assoc,
      ← CategoryTheory.Category.assoc (E.incl x i), E.isometry, CategoryTheory.Category.id_comp,
      (E.unitary _).dagger_hom_id]
  orthogonal {ι hi x i j} h := by
    rw [dagger_comp, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc (E.incl x i),
      E.orthogonal h, Limits.zero_comp, Limits.comp_zero]
  resolution x := by
    simp only [dagger_comp, dagger_dagger, CategoryTheory.Category.assoc,
      (E.unitary _).hom_dagger_id_assoc, E.resolution]
  singleton a := (E.unitary a).dagger_hom_id
  onto := E.onto
  ε := E.ε ≫ E.j A.unit
  ε_unitary := E.ε_unitary.comp (E.unitary _)

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

theorem trace_singleton (a : A.Label) :
    TauCeti.trace (𝟙 (A.S a)) = TauCeti.trace (𝟙 (E.s a)) := by
  rw [trace_id, trace_id, quantumDim_congr (E.unitary a).toIso]

theorem hopf_singleton (a b : A.Label) :
    TauCeti.trace ((β_ (A.S a) (A.S b)).hom ≫ (β_ (A.S b) (A.S a)).hom) =
      TauCeti.trace ((β_ (E.s a) (E.s b)).hom ≫ (β_ (E.s b) (E.s a)).hom) := by
  rw [trace_eq_leftTrace, trace_eq_leftTrace,
    Iso.leftTrace_braiding_comp_braiding_congr (E.unitary a).toIso (E.unitary b).toIso]

/-- Construct the modular category from traces computed on the original representatives. -/
def modular (dim : A.Label → ℝ) (hd : ∀ a, 0 < dim a)
    (htrace : ∀ a, TauCeti.trace (𝟙 (E.s a)) = (dim a : ℂ) • 𝟙 (𝟙_ A.Carrier))
    (hopf : A.Label → A.Label → ℂ)
    (hh : ∀ a b, TauCeti.trace ((β_ (E.s a) (E.s b)).hom ≫ (β_ (E.s b) (E.s a)).hom) =
      ((Real.sqrt (∑ i, dim i ^ 2) : ℂ) * hopf a b) • 𝟙 (𝟙_ A.Carrier))
    (hmod : ∀ x y, ∑ s, hopf s x * star (hopf s y) = Tensor.delta x y) :
    UnitaryModularCategory where
  A := A
  sums := E.sums
  dim := dim
  dim_pos := hd
  dim_trace a := (E.trace_singleton a).trans (htrace a)
  hopf := hopf
  hopf_trace a b := (E.hopf_singleton a b).trans (hh a b)
  columns := hmod

end Representatives

end UMTC.Foundation.Semisimple
