module

public import UMTC.Calculus.Definitions
public import UMTC.Model.Summands
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Completeness of trivalent splittings

The splittings of the tensor product of two simples resolve the identity.
Restricting to a fixed channel gives reconstruction by the ribbon trace,
with the dimension of the simple output as the normalization.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Slide

variable (C : UMTC.Category)

theorem resolution (a i : C.Label) :
    ∑ j, ∑ k, dagger (splitMap C a i j k) ≫ splitMap C a i j k =
      𝟙 (simple C a ⊗ simple C i) := by
  apply hom_ext
  intro p q
  erw [entry_id]
  change Pair (simple C a) (simple C i) at p q
  have hpq : p = q ↔ p.i = q.i :=
    ⟨congrArg Pair.i, Pair.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  simp only [entry_univ_sum, entry_comp, Fintype.sum_unique, entry_dagger, entry_splitMap,
    apply_ite star, star_one, star_zero, ite_mul, zero_mul, one_mul, hpq]
  rw [Fintype.sum_eq_single (C.channel p.i).2.2]
  · rw [Fintype.sum_eq_single p.i]
    · simp [eq_comm, and_iff_left_of_imp]
    · intro k hk
      simp [Ne.symm hk]
  · intro j hj
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : p.i = k
    · subst k; simp [Ne.symm hj]
    · simp [hk]

theorem reconstruct (a i j : C.Label) (v : simple C j ⟶ simple C a ⊗ simple C i) :
    ∑ k, qtrace (v ≫ dagger (splitMap C a i j k)) • splitMap C a i j k = C.d j • v := by
  have h : ∑ k, (v ≫ dagger (splitMap C a i j k)) ≫ splitMap C a i j k = v := by
    have hv := congrArg (v ≫ ·) (resolution C a i)
    simp only [CategoryTheory.Category.comp_id, Preadditive.comp_sum,
      ← CategoryTheory.Category.assoc] at hv
    rw [Fintype.sum_eq_single j] at hv
    · exact hv
    · intro b hb
      exact Finset.sum_eq_zero fun k _ => by
        rw [simple_zero (Ne.symm hb) (v ≫ dagger (splitMap C a i b k)), Limits.zero_comp]
  calc
    _ = C.d j • ∑ k, (v ≫ dagger (splitMap C a i j k)) ≫ splitMap C a i j k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [qtrace_simple, mul_smul]
      congr 1
      have p := congrArg (· ≫ splitMap C a i j k) (simple_scalar (v ≫ dagger (splitMap C a i j k)))
      rw [Linear.smul_comp, CategoryTheory.Category.id_comp] at p
      exact p.symm
    _ = _ := by rw [h]

end UMTC.Slide
