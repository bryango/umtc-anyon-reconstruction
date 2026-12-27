module

public import UMTC.Foundation.Decompositions
public import TauCeti.CategoryTheory.Linear.Biproduct
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Choosing orthogonal sums of an arbitrary list of simples

The multiplicity of a simple in the ordinary biproduct is the number of
its appearances in the list. Reindexing an orthogonal resolution of the
biproduct by these appearances gives orthogonal inclusions for the list.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped Classical

namespace UMTC.Foundation.Biproducts

universe u v

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [CategoryTheory.Category.{v} C] [Abelian C]
    {I : Type} (s : I → C) {J : Type} [Fintype J]

/-- The underlying object is an ordinary biproduct in the original category. -/
abbrev sum (x : J → I) := ⨁ fun j => s (x j)

variable [Linear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [∀ i, Simple (s i)] (hs : Function.Bijective fun i => SimpleClasses.classOf (s i))

include hs in
/-- Schur's lemma counts the copies of each simple in the biproduct. -/
theorem multiplicity (x : J → I) (a : I) :
    Module.finrank ℂ (s a ⟶ sum s x) = Fintype.card {j // x j = a} := by
  have h (j : J) : Nonempty (s a ≅ s (x j)) ↔ x j = a := by
    rw [← SimpleClasses.classOf_eq_iff_nonempty_iso, hs.1.eq_iff, eq_comm]
  rw [finrank_homTo_biproduct, Fintype.card_subtype]
  simp only [finrank_hom_simple_simple, h, Finset.sum_boole, Nat.cast_id]

variable [Fintype I] [IsFiniteSemisimpleCategory C] [DaggerCategory C]
    [DaggerPreadditive C] [DaggerLinear ℂ C] (hpos : PositiveOnSimples C)

include hs hpos in
/-- Choose orthogonal inclusions with the prescribed ordering and repetitions. -/
theorem sum_resolution (x : J → I) :
    Nonempty (Resolution (fun j => s (x j)) (sum s x)) := by
  obtain ⟨R⟩ := resolution s hs hpos (sum s x)
  let E (a : I) : {j // x j = a} ≃ Mult s (sum s x) a :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, multiplicity s hs x])
  let e : J ≃ Copies s (sum s x) :=
    (Equiv.sigmaFiberEquiv x).symm.trans (Equiv.sigmaCongrRight E)
  refine ⟨⟨fun j => R.incl (e j), fun j => R.isometry (e j),
    fun h => R.orthogonal (e.injective.ne h), ?_⟩⟩
  exact (e.sum_comp (fun i => dagger (R.incl i) ≫ R.incl i)).trans R.total

include hs hpos in
theorem hasOrthogonalBiproduct (x : J → I) :
    HasOrthogonalBiproduct (fun j => s (x j)) :=
  (sum_resolution s hs hpos x).some.hasOrthogonalBiproduct

include s hs hpos in
/-- Every object is unitarily isomorphic to the chosen sum of its simple summands. -/
theorem onto (X : C) : ∃ (J : Type) (_ : Fintype J) (x : J → I),
    ∃ i : sum s x ≅ X, IsUnitary i.hom := by
  let x : Copies s X → I := Sigma.fst
  refine ⟨Copies s X, inferInstance, x, ?_⟩
  exact (sum_resolution s hs hpos x).some.unitary (resolution s hs hpos X).some

end UMTC.Foundation.Biproducts
