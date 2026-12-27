module

public import UMTC.BraidColor.Crossing
public import UMTC.Foundation.Braid

/-!
# Colored braids as summands of a braid on the generator

The tensor product of the chosen simple inclusions identifies a colored
comb with an orthogonal summand of the comb on the generator.
Cyclicity computes the trace on this summand by inserting its projector.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory)

/-- Include each strand in the direct sum of simple representatives. -/
def coloredIncl : (n : ℕ) → (x : Fin n → C.Label) → (C.coloredComb n x ⟶ C.braidComb n)
  | 0, _ => 𝟙 _
  | n + 1, x => coloredIncl n (Fin.init x) ⊗ₘ C.sums.incl id (x (Fin.last n))

@[reassoc] theorem coloredIncl_isometry (n : ℕ) (x : Fin n → C.Label) :
    C.coloredIncl n x ≫ dagger (C.coloredIncl n x) = 𝟙 _ := by
  induction n with
  | zero =>
    change 𝟙 (𝟙_ C.Carrier) ≫ dagger (𝟙 (𝟙_ C.Carrier)) = 𝟙 _
    simp
  | succ n ih =>
    erw [coloredIncl, dagger_tensorHom, tensorHom_comp_tensorHom, ih,
      C.sums.isometry, id_tensorHom_id]
    rfl

theorem coloredIncl_projection (n : ℕ) (x : Fin n → C.Label) :
    dagger (C.coloredIncl n x) ≫ C.coloredIncl n x = C.braidColor n x := by
  induction n with
  | zero =>
    change dagger (𝟙 (𝟙_ C.Carrier)) ≫ 𝟙 (𝟙_ C.Carrier) = 𝟙 _
    simp
  | succ n ih =>
    erw [coloredIncl, dagger_tensorHom, tensorHom_comp_tensorHom, ih]
    rfl

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- An intertwiner with the colored summand identifies the two closures. -/
theorem closedBraid_of_intertwine {n : ℕ} (w : List (Crossing n)) (x : Fin n → C.Label)
    (f : C.coloredComb n x ⟶ C.coloredComb n x)
    (h : C.coloredIncl n x ≫ C.braidWord w = f ≫ C.coloredIncl n x) :
    C.closedBraid w x = C.qtrace f := by
  refine (C.unit_schur _).unique (C.trace_eq_smul (C.braidColor n x ≫ C.braidWord w)) ?_
  rw [← C.coloredIncl_projection, CategoryTheory.Category.assoc, h, TauCeti.trace_comm,
    CategoryTheory.Category.assoc, C.coloredIncl_isometry, CategoryTheory.Category.comp_id]
  exact C.trace_eq_smul f

end UMTC.UnitaryModularCategory
