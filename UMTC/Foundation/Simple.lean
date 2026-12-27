module

public import UMTC.Foundation.Raw

/-!
# Simple summands of the generator

Each chosen representative appears once in the generator.
Compression to its summands detects the diagonal scalar of any endomorphism.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

variable {A : Raw} (B : A.Basis)

@[reassoc] theorem jj (a : A.Label) : B.j a ≫ dagger (B.j a) = 𝟙 _ :=
  B.isometry id a

@[reassoc] theorem jj_ne {a b : A.Label} (h : a ≠ b) :
    B.j a ≫ dagger (B.j b) = 0 := B.orthogonal h

include B in
theorem id_ne (a : A.Label) : 𝟙 (A.S a) ≠ 0 := by
  intro h
  apply one_ne_zero (α := ℂ)
  exact (B.schur a 0).unique (by rw [h, smul_zero]) (by rw [zero_smul])

theorem P_dagger (a : A.Label) : dagger (B.P a) = B.P a := by
  rw [P, dagger_comp, dagger_dagger]

@[reassoc] theorem jP (a b : A.Label) :
    B.j a ≫ B.P b = Tensor.delta a b • B.j a := by
  rw [P, ← CategoryTheory.Category.assoc]
  by_cases he : a = b
  · subst b
    simp [B.jj, Tensor.delta]
  · simp [B.jj_ne he, Tensor.delta, he]

@[reassoc] theorem Pj (a b : A.Label) :
    B.P a ≫ dagger (B.j b) = Tensor.delta a b • dagger (B.j b) := by
  rw [P, CategoryTheory.Category.assoc]
  by_cases he : a = b
  · subst b
    simp [B.jj, Tensor.delta]
  · simp [B.jj_ne he, Tensor.delta, he]

theorem P_ne (a : A.Label) : B.P a ≠ 0 := by
  intro h
  have hj := B.jP a a
  rw [h, Tensor.delta, ite_eq_left rfl, one_smul, Limits.comp_zero] at hj
  apply B.id_ne a
  rw [← B.jj a, ← hj, Limits.zero_comp]

@[reassoc] theorem PP (a b : A.Label) :
    B.P a ≫ B.P b = Tensor.delta a b • B.P a := by
  rw [P, CategoryTheory.Category.assoc, B.jP, Linear.comp_smul]

theorem sumP : (∑ a, B.P a) = 𝟙 _ :=
  B.resolution id

theorem schur_P (a b : A.Label) (f : A.G ⟶ A.G) :
    ∃ z : ℂ, B.P a ≫ f ≫ B.P b = z • B.P a ∧ (z ≠ 0 → a = b) := by
  by_cases he : a = b
  · subst b
    obtain ⟨z, hz, _⟩ := B.schur a (B.j a ≫ f ≫ dagger (B.j a))
    refine ⟨z, ?_, fun _ => rfl⟩
    rw [P, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc f,
      ← CategoryTheory.Category.assoc (B.j a), hz, Linear.smul_comp, Linear.comp_smul,
      CategoryTheory.Category.id_comp]
  · refine ⟨0, ?_, fun hn => (hn rfl).elim⟩
    rw [P, P, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc f,
      ← CategoryTheory.Category.assoc (B.j a), B.disjoint he (B.j a ≫ f ≫ dagger (B.j b)),
      Limits.zero_comp, Limits.comp_zero, zero_smul]

end UMTC.Foundation.Raw.Basis
