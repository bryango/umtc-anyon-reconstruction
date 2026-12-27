module

public import UMTC.Foundation.Data

/-!
# The orthogonal sums and the fusion comparison

The unitary comparison identifies each splitting of a product of simple
objects with the inclusion of its summand. These identifications use the
same underlying objects, morphisms and tensor product as the original category.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM) (h : (M.data f r).Coherence (M.duality f r))

local notation "C" => M.system f r h

/-- Realize each finite list of simple summands by its chosen orthogonal sum. -/
abbrev sums : UMTC.Ambient.Sums C A.Carrier where
  S := A.S
  schur := B.schur
  disjoint := B.disjoint
  T X := A.T X.ι X.grade
  incl X x := B.incl X.grade x
  isometry X x := B.isometry X.grade x
  orthogonal {X x y} hn := B.orthogonal hn
  resolution X := B.resolution X.grade
  onto Y := by
    obtain ⟨ι, hi, x, e, he⟩ := B.onto Y
    exact ⟨⟨ι,hi,x⟩, e, he⟩

variable (a b : A.Label)

local notation "X" => simple C a
local notation "Y" => simple C b

/-- The comparison from the tensor product to its multiplicity decomposition. -/
def comparison : A.S a ⊗ A.S b ⟶ (M.sums f r h).T (tensor X Y) :=
  ∑ p : Pair X Y, dagger (B.v a b (A.c p.i) p.i) ≫ B.incl (tensor X Y).grade p

private theorem disjoint_vertices {i j : A.Index} (hne : i ≠ j) {c d : A.Label} :
    B.v a b c i ≫ dagger (B.v a b d j) = 0 := by
  by_cases hc : c = d
  · subst d
    rw [B.vv, Tensor.delta, ite_eq_right hne, ite_self, zero_smul]
  · exact B.disjoint hc _

private theorem index_injective : Function.Injective (fun p : Pair X Y => p.i) :=
  fun _ _ hij => Pair.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) hij

private theorem v_comparison (p : Pair X Y) :
    B.v a b (A.c p.i) p.i ≫ M.comparison f r h a b = B.incl (tensor X Y).grade p := by
  rw [comparison, Preadditive.comp_sum, Finset.sum_eq_single p]
  · have hp : A.ch p.i = (a,b,A.c p.i) := Prod.ext p.left (Prod.ext p.right rfl)
    rw [← CategoryTheory.Category.assoc, B.vv, ite_eq_left hp, Tensor.delta,
      ite_eq_left rfl, one_smul, CategoryTheory.Category.id_comp]
  · intro q _ hne
    have hi : p.i ≠ q.i := (M.index_injective f r h a b).ne (Ne.symm hne)
    rw [← CategoryTheory.Category.assoc, disjoint_vertices a b hi, Limits.zero_comp]
  · simp

private theorem incl_dagger_comparison (p : Pair X Y) :
    B.incl (tensor X Y).grade p ≫ dagger (M.comparison f r h a b) = B.v a b (A.c p.i) p.i := by
  rw [comparison, dagger_sum, Preadditive.comp_sum, Finset.sum_eq_single p]
  · rw [dagger_comp, dagger_dagger, ← CategoryTheory.Category.assoc,
      B.isometry, CategoryTheory.Category.id_comp]
  · intro q _ hne
    rw [dagger_comp, ← CategoryTheory.Category.assoc, B.orthogonal (Ne.symm hne),
      Limits.zero_comp]
  · simp

private theorem sum_valid :
    (∑ p : Pair X Y, dagger (B.v a b (A.c p.i) p.i) ≫ B.v a b (A.c p.i) p.i) = 𝟙 _ := by
  rw [← B.full a b]
  refine Fintype.sum_of_injective Pair.i (M.index_injective f r h a b) _ _ ?_ (fun p => rfl)
  intro i hi
  by_contra he
  have hv : B.v a b (A.c i) i ≠ 0 := fun hz => he (by rw [hz, Limits.comp_zero])
  have hc := B.support hv
  exact hi ⟨⟨(), (), i, congrArg Prod.fst hc, congrArg (fun c => c.2.1) hc⟩, rfl⟩

theorem comparison_unitary : IsUnitary (M.comparison f r h a b) := by
  rw [isUnitary_iff]
  constructor
  · conv_lhs => lhs; rw [comparison]
    simp only [Preadditive.sum_comp, CategoryTheory.Category.assoc,
      M.incl_dagger_comparison f r h a b]
    exact M.sum_valid f r h a b
  · conv_lhs => lhs; arg 1; rw [comparison]
    simp only [dagger_sum, dagger_comp, dagger_dagger, Preadditive.sum_comp,
      CategoryTheory.Category.assoc, M.v_comparison f r h a b]
    exact B.resolution (tensor X Y).grade

/-- The fusion bases of the original category in the extracted coordinates. -/
abbrev bases : UMTC.Ambient.Bases C A.Carrier where
  toSums := M.sums f r h
  ε := B.ε
  ε_unitary := B.ε_unitary
  μ := M.comparison f r h
  μ_unitary := M.comparison_unitary f r h

@[reassoc] theorem v_mu (p : Pair X Y) :
    B.v a b (A.c p.i) p.i ≫ (M.bases f r h).μ a b = B.incl (tensor X Y).grade p :=
  M.v_comparison f r h a b p

end UMTC.Foundation.Raw.Basis.Duality.Modular
