module

public import UMTC.Foundation.Rigidity
public import UMTC.Foundation.Simple
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# The multiplicity of the vacuum

Bending the first strand identifies the vacuum channel with the space
of maps out of the simple dual. Schur's lemma now determines its dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

variable {A : Raw} (B : A.Basis) {a b c : A.Label}

/-- Bend a vacuum splitting to an arrow from the simple dual. -/
def vacuumEquiv (p : ExactPairing (A.S a) (A.S b)) (c : A.Label) :
    (A.S A.unit ⟶ A.S a ⊗ A.S c) ≃ₗ[ℂ] (A.S b ⟶ A.S c) := by
  let _ := p
  let e := (whiskerLeftIso (A.S b) B.ε_unitary.toIso).symm ≪≫ ρ_ (A.S b)
  exact (tensorLeftHomLinearEquiv ℂ (A.S A.unit) (A.S a) (A.S b) (A.S c)).symm.trans
    (Linear.homCongr ℂ e (Iso.refl (A.S c)))

include B in
/-- Every nonzero vacuum splitting spans its channel. -/
theorem vacuum_line (p : ExactPairing (A.S a) (A.S b))
    {w : A.S A.unit ⟶ A.S a ⊗ A.S b} (hw : w ≠ 0)
    (f : A.S A.unit ⟶ A.S a ⊗ A.S b) : ∃! z : ℂ, f = z • w := by
  let e := B.vacuumEquiv p b
  obtain ⟨x, hx, _⟩ := B.schur b (e f)
  obtain ⟨y, hy, _⟩ := B.schur b (e w)
  have hn : y ≠ 0 := by
    intro h
    rw [h, zero_smul] at hy
    exact hw (e.injective (hy.trans (map_zero e).symm))
  have he : f = (x / y) • w := by
    apply e.injective
    rw [map_smul, hx, hy, smul_smul, div_mul_cancel₀ _ hn]
  exact ⟨x / y, he, fun _ hz => smul_left_injective ℂ hw (hz.symm.trans he)⟩

include B in
theorem vacuum_zero (p : ExactPairing (A.S a) (A.S b)) (hc : c ≠ b)
    (f : A.S A.unit ⟶ A.S a ⊗ A.S c) : f = 0 := by
  let e := B.vacuumEquiv p c
  exact e.injective ((B.disjoint hc.symm (e f)).trans (map_zero e).symm)

theorem vacuum_ne {i : A.Index} (hi : A.ch i = (a,b,A.unit)) :
    B.v a b A.unit i ≠ 0 := by
  intro h
  have hv := B.vv a b A.unit i i
  rw [h, Limits.zero_comp, ite_eq_left hi, Tensor.delta, ite_eq_left rfl, one_smul] at hv
  exact B.id_ne _ hv.symm

include B in
theorem vacuum_unique (p : ExactPairing (A.S a) (A.S b)) {i j : A.Index}
    (hi : A.ch i = (a,b,A.unit)) (hj : A.ch j = (a,b,A.unit)) : i = j := by
  by_contra h
  obtain ⟨z, hz, _⟩ := B.vacuum_line p (B.vacuum_ne hj) (B.v a b A.unit i)
  have hc := B.vv a b A.unit i j
  rw [hz, Linear.smul_comp, B.vv, ite_eq_left hj, ite_eq_left hi,
    Tensor.delta, Tensor.delta, ite_eq_left rfl, ite_eq_right h, one_smul, zero_smul] at hc
  have he := smul_left_injective ℂ (B.id_ne A.unit) (hc.trans (zero_smul ℂ _).symm)
  rw [he, zero_smul] at hz
  exact B.vacuum_ne hi hz

include B in
/-- A vacuum channel exists for any pair of simple duals. -/
theorem vacuum_exists (p : ExactPairing (A.S a) (A.S b)) :
    ∃ i, A.ch i = (a,b,A.unit) := by
  let e := B.vacuumEquiv p b
  let f := e.symm (𝟙 _)
  have hf : f ≠ 0 := fun h => B.id_ne _ (e.symm.injective (h.trans (map_zero _).symm))
  by_contra hn
  apply hf
  rw [← CategoryTheory.Category.comp_id f, ← B.full, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← CategoryTheory.Category.assoc]
  by_cases hi : A.unit = A.c i
  · have hv : B.v a b (A.c i) i = 0 := by
      by_contra h
      exact hn ⟨i, (B.support h).trans (by rw [hi])⟩
    rw [hv, Limits.comp_zero]
  · rw [B.disjoint hi (f ≫ dagger _), Limits.zero_comp]

namespace Duality

variable {B : A.Basis} (D : B.Duality)

/-- Exactly the tensor product with the dual contains the vacuum, once. -/
theorem rigid_mult (a b : A.Label) :
    Fintype.card {i : A.Index // A.ch i = (a,b,A.unit)} =
      if b = D.dual a then 1 else 0 := by
  by_cases h : b = D.dual a
  · subst b
    rw [ite_eq_left rfl, Fintype.card_eq_one_iff]
    exact ⟨⟨D.cup a, D.cup_ch a⟩, fun i =>
      Subtype.ext (B.vacuum_unique (D.pairing a) i.property (D.cup_ch a))⟩
  · rw [ite_eq_right h, Fintype.card_eq_zero_iff]
    exact ⟨fun i => B.vacuum_ne i.property (B.vacuum_zero (D.pairing a) h _)⟩

end Duality

end UMTC.Foundation.Raw.Basis
