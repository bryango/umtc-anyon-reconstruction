module

public import UMTC.Foundation.Semisimple
import UMTC.Foundation.UnitSquare

/-!
# Orthogonal decompositions of objects

A unitary realization of an object as a sum gives a family of isometries
with orthogonal images resolving its identity. We extend these morphisms
by zero when the proposed source label differs from the summand.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Semisimple

variable {A : Semisimple}

/-- An orthogonal decomposition of an object with a finite set of summands. -/
structure Splittings (A : Semisimple) (X : A.Carrier) where
  ι : Type
  [finite : Fintype ι]
  grade : ι → A.Label
  inc : ∀ i, A.S (grade i) ⟶ X
  iso : ∀ i, inc i ≫ dagger (inc i) = 𝟙 _
  orth : ∀ {i j}, i ≠ j → inc i ≫ dagger (inc j) = 0
  full : (∑ i, dagger (inc i) ≫ inc i) = 𝟙 X

attribute [instance] Splittings.finite

namespace Splittings

variable {X : A.Carrier} (D : A.Splittings X)

/-- A simple object with a chosen unitary identification has a single summand. -/
def single (a : A.Label) {f : A.S a ⟶ X} (hf : IsUnitary f) : A.Splittings X where
  ι := Unit
  grade _ := a
  inc _ := f
  iso _ := hf.hom_dagger_id
  orth h := (h (Subsingleton.elim _ _)).elim
  full := by rw [Fintype.sum_unique]; exact hf.dagger_hom_id

/-- The source label can be specified independently of the index. -/
def atLabel (a : A.Label) (i : D.ι) : A.S a ⟶ X :=
  if h : a = D.grade i then eqToHom (congrArg A.S h) ≫ D.inc i else 0

theorem at_grade (i : D.ι) : D.atLabel (D.grade i) i = D.inc i := by
  simp [atLabel]

theorem single_atLabel {a : A.Label} {f : A.S a ⟶ X} (hf : IsUnitary f) :
    (single a hf).atLabel a () = f :=
  (single a hf).at_grade ()

theorem support {a : A.Label} {i : D.ι} (h : D.atLabel a i ≠ 0) : D.grade i = a := by
  by_contra he
  exact h (dite_eq_right (Ne.symm he))

theorem inner (a : A.Label) (i j : D.ι) :
    D.atLabel a i ≫ dagger (D.atLabel a j) =
      (if D.grade i = a then Tensor.delta i j else 0) • 𝟙 _ := by
  by_cases ha : D.grade i = a
  · subst a
    rw [D.at_grade, ite_eq_left rfl, Tensor.delta]
    by_cases h : i = j
    · subst j
      rw [D.at_grade, D.iso, ite_eq_left rfl, one_smul]
    · rw [ite_eq_right h, zero_smul]
      unfold atLabel
      split
      · rw [dagger_comp, ← CategoryTheory.Category.assoc, D.orth h, Limits.zero_comp]
      · rw [dagger_zero, Limits.comp_zero]
  · rw [ite_eq_right ha, zero_smul, atLabel, dite_eq_right (Ne.symm ha), Limits.zero_comp]

end Splittings

namespace Sums

variable (E : A.Sums)

include E in
theorem decomposable (X : A.Carrier) : Nonempty (A.Splittings X) := by
  obtain ⟨ι, hi, x, e, he⟩ := E.onto X
  refine ⟨{ ι := ι, grade := x, inc := fun i => E.incl x i ≫ e.hom
            iso := ?_, orth := ?_, full := ?_ }⟩
  · intro i
    rw [dagger_comp, CategoryTheory.Category.assoc, he.hom_dagger_id_assoc, E.isometry]
  · intro i j h
    rw [dagger_comp, CategoryTheory.Category.assoc, he.hom_dagger_id_assoc, E.orthogonal h]
  · simp only [dagger_comp, CategoryTheory.Category.assoc, ← Preadditive.comp_sum]
    simp only [← CategoryTheory.Category.assoc _ _ e.hom, ← Preadditive.sum_comp, E.resolution]
    rw [CategoryTheory.Category.comp_id, he.dagger_hom_id]

/-- Use the inverse unitors for products with the unit. -/
def pair (a b : A.Label) : A.Splittings (A.S a ⊗ A.S b) :=
  if h : a = A.unit then by
    subst a
    exact Splittings.single b
      ((isUnitary_leftUnitor_inv (A.S b)).comp (E.ε_unitary.whiskerRight (A.S b)))
  else if h : b = A.unit then by
    subst b
    exact Splittings.single a
      ((isUnitary_rightUnitor_inv (A.S a)).comp (E.ε_unitary.whiskerLeft (A.S a)))
  else Classical.choice (E.decomposable _)

theorem pair_left (a : A.Label) :
    ∃ i : (E.pair A.unit a).ι, (E.pair A.unit a).grade i = a ∧
      (E.pair A.unit a).atLabel a i = (λ_ (A.S a)).inv ≫ E.ε ▷ A.S a := by
  rw [pair, dite_eq_left rfl]
  exact ⟨(), rfl, Splittings.single_atLabel _⟩

theorem pair_right (a : A.Label) :
    ∃ i : (E.pair a A.unit).ι, (E.pair a A.unit).grade i = a ∧
      (E.pair a A.unit).atLabel a i = (ρ_ (A.S a)).inv ≫ A.S a ◁ E.ε := by
  by_cases h : a = A.unit
  · subst a
    rw [← E.unit_square]
    exact E.pair_left _
  · rw [pair, dite_eq_right h, dite_eq_left rfl]
    exact ⟨(), rfl, Splittings.single_atLabel _⟩

end Sums

end UMTC.Foundation.Semisimple
