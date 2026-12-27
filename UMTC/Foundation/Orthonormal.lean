module

public import TauCeti.CategoryTheory.Dagger.Basic
public import TauCeti.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Orthonormal bases of splittings

Schur's lemma makes the composition of a splitting with the adjoint of
another splitting a scalar on their common simple source.
Dagger positivity makes this pairing a Hermitian inner product.
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace UMTC.Foundation

universe u v

variable {C : Type u} [CategoryTheory.Category.{v} C] [Abelian C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  (S X : C) [Simple S]
  (h : ∀ f : S ⟶ X, f ≠ 0 → ∃ r : ℝ, 0 < r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 _)

include h in
@[instance_reducible] private def splittingCore : InnerProductSpace.Core ℂ (S ⟶ X) where
  inner f g := homPairing ℂ S X g (dagger f)
  conj_inner_symm f g := by
    apply Eq.symm
    rw [homPairing_eq_iff]
    have he := congrArg dagger (homPairing_smul_id (k := ℂ) f (dagger g))
    rw [dagger_smul, dagger_id, dagger_comp, dagger_dagger] at he
    exact he.symm
  re_inner_nonneg f := by
    by_cases hf : f = 0
    · simp [hf]
    obtain ⟨r, hr, he⟩ := h f hf
    rw [(homPairing_eq_iff _ _ _).mpr he]
    exact hr.le
  add_left f g k := by rw [dagger_add, map_add]
  smul_left f g r := by rw [dagger_smul, map_smul]; rfl
  definite f hf := by
    by_contra hn
    obtain ⟨r, hr, he⟩ := h f hn
    have hz := (homPairing_eq_iff _ _ _).mpr he
    exact (Complex.ofReal_ne_zero.mpr hr.ne') (hz.symm.trans hf)

include h in
/-- Choose an orthonormal basis of the space of arrows from a simple object. -/
theorem exists_orthonormal_basis :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (S ⟶ X))) ℂ (S ⟶ X),
      ∀ i j, b i ≫ dagger (b j) = if i = j then 𝟙 _ else 0 := by
  let core := splittingCore S X h
  let : NormedAddCommGroup (S ⟶ X) := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (S ⟶ X) := .ofCore core.toCore
  let b := stdOrthonormalBasis ℂ (S ⟶ X)
  refine ⟨b.toBasis, fun i j => ?_⟩
  have he : homPairing ℂ S X (b i) (dagger (b j)) = if j = i then 1 else 0 :=
    b.inner_eq_ite j i
  change b i ≫ dagger (b j) = _
  rw [(homPairing_eq_iff _ _ _).mp he]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

end UMTC.Foundation
