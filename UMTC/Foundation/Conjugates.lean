module

public import UMTC.Foundation.Multiplicity
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Conjugation of simple labels

Duality carries scalar endomorphisms to scalar endomorphisms.
An orthogonal decomposition of such a nonzero object has exactly one summand.
The braiding exchanges the two strands of a vacuum vector,
so conjugation is an involution on the chosen representatives.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

variable {A : Raw} (B : A.Basis)

include B in
theorem dual_schur (a : A.Label) (f : (A.S a)ᘁ ⟶ (A.S a)ᘁ) :
    ∃ z : ℂ, f = z • 𝟙 _ := by
  obtain ⟨z, hz, _⟩ := B.schur a (leftAdjointMate f)
  refine ⟨z, ?_⟩
  have h := congrArg (fun g : A.S a ⟶ A.S a => rightAdjointMate g) hz
  erw [rightAdjointMate_leftAdjointMate, rightAdjointMate_smul, rightAdjointMate_id] at h
  exact h

include B in
theorem dual_id_ne (a : A.Label) : 𝟙 ((A.S a)ᘁ) ≠ 0 := by
  intro h
  apply B.id_ne a
  apply rightAdjointMate_injective
  rw [rightAdjointMate_id, rightAdjointMate_zero, h]

include B in
/-- A nonzero object with scalar endomorphisms is a chosen simple up to isomorphism. -/
theorem representative {X : A.Carrier} (hne : 𝟙 X ≠ 0)
    (hs : ∀ f : X ⟶ X, ∃ z : ℂ, f = z • 𝟙 _) :
    ∃ b, Nonempty (A.S b ≅ X) := by
  obtain ⟨ι, hi, x, e, _⟩ := B.onto X
  have hι : Nonempty ι := by
    by_contra! h
    have he := B.resolution x
    rw [Fintype.sum_empty] at he
    exact hne (by rw [← e.inv_hom_id, ← CategoryTheory.Category.id_comp e.hom, ← he,
      Limits.zero_comp, Limits.comp_zero])
  obtain ⟨i⟩ := hι
  let f := B.incl x i ≫ e.hom
  let g := e.inv ≫ dagger (B.incl x i)
  have hfg : f ≫ g = 𝟙 _ := by
    simp only [f, g, CategoryTheory.Category.assoc, e.hom_inv_id_assoc, B.isometry]
  obtain ⟨z, hz⟩ := hs (g ≫ f)
  have h1 : z = 1 := by
    apply smul_left_injective ℂ (B.id_ne (x i))
    change z • 𝟙 (A.S (x i)) = (1 : ℂ) • 𝟙 (A.S (x i))
    calc
      _ = f ≫ (g ≫ f) ≫ g := by
        rw [hz, Linear.smul_comp, Linear.comp_smul, CategoryTheory.Category.id_comp, hfg]
      _ = _ := by rw [CategoryTheory.Category.assoc g f g, hfg,
        CategoryTheory.Category.comp_id, hfg, one_smul]
  rw [h1, one_smul] at hz
  exact ⟨x i, ⟨⟨f, g, hfg, hz⟩⟩⟩

include B in
theorem dual_representative (a : A.Label) :
    ∃ b, Nonempty (ExactPairing (A.S a) (A.S b)) := by
  obtain ⟨b, ⟨i⟩⟩ := B.representative (B.dual_id_ne a) (B.dual_schur a)
  exact ⟨b, ⟨exactPairingCongrRight i⟩⟩

include B in
/-- Choose the duals on the finite set of labels. -/
theorem conjugates :
    ∃ dual : A.Label → A.Label, (∀ a, dual (dual a) = a) ∧
      Nonempty (∀ a, ExactPairing (A.S a) (A.S (dual a))) := by
  choose dual p using B.dual_representative
  let pair := fun a => Classical.choice (p a)
  refine ⟨dual, fun a => ?_, ⟨pair⟩⟩
  by_contra hn
  obtain ⟨i, hi⟩ := B.vacuum_exists (pair a)
  have hv := B.vacuum_zero (pair (dual a)) (Ne.symm hn)
    (B.v a (dual a) A.unit i ≫ (β_ (A.S a) (A.S (dual a))).hom)
  apply B.vacuum_ne hi
  rw [← cancel_mono (β_ (A.S a) (A.S (dual a))).hom, hv, Limits.zero_comp]

end UMTC.Foundation.Raw.Basis
