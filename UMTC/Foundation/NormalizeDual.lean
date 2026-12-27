module

public import UMTC.Foundation.Multiplicity
public import UMTC.Foundation.PairingTrace
import UMTC.Foundation.TraceSum
import UMTC.Foundation.Conjugates

/-!
# Standard normalization of the duality solutions

Choose the positive square root of the dimension as the coefficient of the cup.
The twist followed by the braiding carries one vacuum line unitarily to the
opposite vacuum line. The ribbon trace then fixes the coefficient of the cap
up to the corresponding phase.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} (B : A.Basis) {a b : A.Label} {i j : A.Index}

private theorem vacuum_scalar (p : ExactPairing (A.S a) (A.S b)) (hi : A.ch i = (a,b,A.unit))
    (f : 𝟙_ A.Carrier ⟶ A.S a ⊗ A.S b) :
    ∃ z : ℂ, f = z • (B.ε ≫ B.v a b A.unit i) := by
  obtain ⟨z, hz, _⟩ := B.vacuum_line p (B.vacuum_ne hi) (dagger B.ε ≫ f)
  have hu := congrArg (B.ε ≫ ·) hz
  rw [B.ε_unitary.hom_dagger_id_assoc, Linear.comp_smul] at hu
  exact ⟨z, hu⟩

private theorem vacuum_norm (hi : A.ch i = (a,b,A.unit)) :
    (B.ε ≫ B.v a b A.unit i) ≫ dagger (B.ε ≫ B.v a b A.unit i) = 𝟙 _ := by
  rw [dagger_comp, CategoryTheory.Category.assoc,
    ← CategoryTheory.Category.assoc (B.v _ _ _ _), B.vv, ite_eq_left hi,
    Tensor.delta, ite_eq_left rfl, one_smul, CategoryTheory.Category.id_comp,
    B.ε_unitary.hom_dagger_id]

private theorem choose_coev (p : ExactPairing (A.S a) (A.S b))
    (hi : A.ch i = (a,b,A.unit)) (r : ℂ) (hr : r ≠ 0) :
    ∃ q : ExactPairing (A.S a) (A.S b),
      q.coevaluation' = r • (B.ε ≫ B.v a b A.unit i) := by
  obtain ⟨z, hz⟩ := B.vacuum_scalar p hi p.coevaluation'
  have hn : z ≠ 0 := by
    let _ := p
    intro he
    rw [he, zero_smul] at hz
    exact coevaluation_ne_zero (X := A.S a) (Y := A.S b)
      (fun h => B.id_ne a ((Limits.IsZero.iff_id_eq_zero _).mp h)) hz
  refine ⟨rescalePairing p (r / z) (div_ne_zero hr hn), ?_⟩
  change (r / z) • p.coevaluation' = _
  rw [hz, smul_smul, div_mul_cancel₀ _ hn]

private theorem vacuum_unitary (q : ExactPairing (A.S b) (A.S a))
    (hi : A.ch i = (a,b,A.unit)) (hj : A.ch j = (b,a,A.unit))
    (U : A.S a ⊗ A.S b ⟶ A.S b ⊗ A.S a) (hu : IsUnitary U) :
    ∃ z : ℂ, z * star z = 1 ∧ (B.ε ≫ B.v a b A.unit i) ≫ U = z • (B.ε ≫ B.v b a A.unit j) := by
  obtain ⟨z, hz⟩ := B.vacuum_scalar q hj ((B.ε ≫ B.v a b A.unit i) ≫ U)
  refine ⟨z, ?_, hz⟩
  have he := congrArg (fun g => g ≫ dagger g) hz
  rw [dagger_comp, CategoryTheory.Category.assoc (B.ε ≫ _), hu.hom_dagger_id_assoc,
    B.vacuum_norm hi, dagger_smul, Linear.smul_comp, Linear.comp_smul,
    B.vacuum_norm hj, smul_smul] at he
  exact smul_left_injective ℂ B.unit_id_ne (he.symm.trans (one_smul ℂ _).symm)

private theorem normalize_ev (p : ExactPairing (A.S a) (A.S b))
    (q : ExactPairing (A.S b) (A.S a))
    (hi : A.ch i = (a,b,A.unit)) (hj : A.ch j = (b,a,A.unit))
    (r : ℂ) (hr : r ≠ 0) (htr : TauCeti.trace (𝟙 (A.S a)) = (r * r) • 𝟙 (𝟙_ A.Carrier))
    (hp : p.coevaluation' = r • (B.ε ≫ B.v a b A.unit i)) :
    ∃ w : ℂ, w * star w = 1 ∧ p.evaluation' = (w * r) •
      (dagger (B.v b a A.unit j) ≫ dagger B.ε) := by
  let U := BalancedCategory.twist.hom.app (A.S a) ▷ A.S b ≫ (β_ (A.S a) (A.S b)).hom
  have hu : IsUnitary U :=
    ((A.twist_unitary (A.S a)).whiskerRight (A.S b)).comp (A.braid_unitary _ _)
  obtain ⟨z, hz, hZ⟩ := B.vacuum_unitary q hi hj U hu
  obtain ⟨c, hc⟩ := B.vacuum_scalar q hj (dagger p.evaluation')
  have he := congrArg dagger hc
  rw [dagger_dagger, dagger_smul] at he
  refine ⟨star z, by rw [star_star, mul_comm, hz], ?_⟩
  have ht : p.coevaluation' ≫ U ≫ p.evaluation' = (r * r) • 𝟙 (𝟙_ A.Carrier) :=
    (pairing_trace p).symm.trans htr
  rw [hp, he, Linear.smul_comp, ← CategoryTheory.Category.assoc, hZ, Linear.smul_comp,
    Linear.comp_smul, B.vacuum_norm hj, smul_smul, smul_smul, mul_assoc] at ht
  have hs := mul_left_cancel₀ hr (smul_left_injective ℂ B.unit_id_ne ht)
  have hs' : star c = star z * r := by
    rw [← hs, ← mul_assoc, mul_comm (star z), hz, one_mul]
  rw [he, hs', dagger_comp]

/-- Every duality on simple representatives can be normalized in the given
orthonormal bases. The dimension is the positive canonical ribbon trace. -/
theorem duality_exists (dual : A.Label → A.Label) (hdual : ∀ a, dual (dual a) = a)
    (p : ∀ a, ExactPairing (A.S a) (A.S (dual a))) (dim : A.Label → ℝ)
    (hpos : ∀ a, 0 < dim a)
    (htrace : ∀ a, TauCeti.trace (𝟙 (A.S a)) = (dim a : ℂ) • 𝟙 (𝟙_ A.Carrier)) :
    ∃ D : B.Duality, D.dual = dual ∧ D.dim = dim := by
  choose cup hcup using fun a => B.vacuum_exists (p a)
  let r : A.Label → ℂ := fun a => Real.sqrt (dim a)
  have hr (a : A.Label) : r a ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (hpos a)).ne'
  have htr (a : A.Label) : TauCeti.trace (𝟙 (A.S a)) = (r a * r a) • 𝟙 (𝟙_ A.Carrier) := by
    rw [htrace, show r a * r a = (dim a : ℂ) by
      unfold r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos a).le]]
  have q (a : A.Label) : ExactPairing (A.S (dual a)) (A.S a) := by
    have q := p (dual a)
    rw [hdual] at q
    exact q
  have hc (a : A.Label) : A.ch (cup (dual a)) = (dual a,a,A.unit) := by
    rw [hcup, hdual]
  choose pair hpair using fun a => B.choose_coev (p a) (hcup a) (r a) (hr a)
  choose phase hphase hev using fun a =>
    B.normalize_ev (pair a) (q a) (hcup a) (hc a) (r a) (hr a) (htr a) (hpair a)
  exact ⟨⟨dual, hdual, cup, hcup, dim, hpos, htrace, phase, hphase, pair, hpair, hev⟩, rfl, rfl⟩

/-- Positive quantum dimensions suffice to choose standard solutions on simples. -/
theorem duality_of_positive (dim : A.Label → ℝ) (hpos : ∀ a, 0 < dim a)
    (htrace : ∀ a, TauCeti.trace (𝟙 (A.S a)) = (dim a : ℂ) • 𝟙 (𝟙_ A.Carrier)) :
    ∃ D : B.Duality, D.dim = dim := by
  obtain ⟨dual, hdual, ⟨p⟩⟩ := B.conjugates
  obtain ⟨D, _, he⟩ := B.duality_exists dual hdual p dim hpos htrace
  exact ⟨D, he⟩

end UMTC.Foundation.Raw.Basis
