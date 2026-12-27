module

public import UMTC.Foundation.Rigidity
public import UMTC.Foundation.Simple
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Fusion multiplicities and Frobenius reciprocity

Orthogonal resolution of a product supplies a basis of every splitting space.
Bending the first input and taking the dagger then gives reciprocity at the
level of multiplicities.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

variable {A : Raw} (B : A.Basis)

theorem channel_independent (a b c : A.Label) :
    LinearIndependent ℂ (fun i : {i : A.Index // A.ch i = (a,b,c)} => B.v a b c i.val) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro z hz j
  have h := congrArg (fun f => f ≫ dagger (B.v a b c j.val)) hz
  rw [Preadditive.sum_comp, Limits.zero_comp, Fintype.sum_eq_single j] at h
  · rw [Linear.smul_comp, B.vv, ite_eq_left j.property, Tensor.delta, ite_eq_left rfl,
      one_smul] at h
    exact smul_left_injective ℂ (B.id_ne c) (h.trans (zero_smul ℂ _).symm)
  · intro i hi
    rw [Linear.smul_comp, B.vv, ite_eq_left i.property, Tensor.delta,
      ite_eq_right (fun h => hi (Subtype.ext h)), zero_smul, smul_zero]

theorem channel_spans (a b c : A.Label) :
    ⊤ ≤ Submodule.span ℂ
      (Set.range fun i : {i : A.Index // A.ch i = (a,b,c)} => B.v a b c i.val) := by
  intro f _
  rw [← CategoryTheory.Category.comp_id f, ← B.full, Preadditive.comp_sum]
  apply Submodule.sum_mem
  intro i _
  rw [← CategoryTheory.Category.assoc]
  by_cases h : c = A.c i
  · subst c
    by_cases hi : A.ch i = (a,b,A.c i)
    · obtain ⟨z, hz, _⟩ := B.schur (A.c i) (f ≫ dagger (B.v a b (A.c i) i))
      rw [hz, Linear.smul_comp, CategoryTheory.Category.id_comp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩, rfl⟩)
    · have hv : B.v a b (A.c i) i = 0 := by_contra fun hn => hi (B.support hn)
      rw [hv, Limits.comp_zero]
      exact Submodule.zero_mem _
  · rw [B.disjoint h (f ≫ dagger _), Limits.zero_comp]
    exact Submodule.zero_mem _

/-- Orthonormal splittings in a fixed fusion channel. -/
def channelBasis (a b c : A.Label) :
    Module.Basis {i : A.Index // A.ch i = (a,b,c)} ℂ (A.S c ⟶ A.S a ⊗ A.S b) :=
  Module.Basis.mk (B.channel_independent a b c) (B.channel_spans a b c)

include B in
theorem channel_rank (a b c : A.Label) :
    Fintype.card {i : A.Index // A.ch i = (a,b,c)} =
      Module.finrank ℂ (A.S c ⟶ A.S a ⊗ A.S b) :=
  (Module.finrank_eq_card_basis (B.channelBasis a b c)).symm

namespace Duality

variable {B : A.Basis} (D : B.Duality)

/-- The fusion coefficients obey Frobenius reciprocity. -/
theorem reciprocity (i j k : A.Label) :
    Fintype.card {t : A.Index // A.ch t = (i,j,k)} =
      Fintype.card {t : A.Index // A.ch t = (D.dual i,k,j)} := by
  let _ := D.pairing i
  rw [B.channel_rank, B.channel_rank]
  exact (tensorLeftHomLinearEquiv ℂ (A.S k) (A.S i) (A.S (D.dual i)) (A.S j)).finrank_eq.symm.trans
    (daggerLinearEquiv ℂ (A.S (D.dual i) ⊗ A.S k) (A.S j)).finrank_eqₛₗ

end Duality

end UMTC.Foundation.Raw.Basis
