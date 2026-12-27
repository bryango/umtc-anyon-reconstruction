module

public import UMTC.Model.Monoidal
public import UMTC.Model.TensoratorAssoc
public import UMTC.Model.TensoratorUnit
public import UMTC.Model.TensoratorBraid

/-!
# The braided tensor functor on finite sums

The reconstructed unit and tensorator are natural unitary isomorphisms.
They make the linear dagger equivalence a braided strong monoidal functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace UMTC.Model

variable {C B : UMTC.Category} (E : C.Equivalence B)

/-- Strong monoidal structure with each inverse given by the adjoint. -/
def relabelCore : (relabel E).CoreMonoidal where
  εIso := unitaryIso (unitMap_unitary E)
  μIso X Y := unitaryIso (tensorator_unitary E X Y)
  μIso_hom_natural_left f Y := tensorator_naturality E f (𝟙 Y)
  μIso_hom_natural_right X g := tensorator_naturality E (𝟙 X) g
  associativity := tensorator_assoc E
  left_unitality X := (tensorator_left E X).symm
  right_unitality X := (tensorator_right E X).symm

instance : (relabel E).Braided where
  toMonoidal := (relabelCore E).toMonoidal
  braided := tensorator_braid E

instance : (relabel E).IsUnitaryMonoidal where
  isUnitary_ε := unitMap_unitary E
  isUnitary_μ := tensorator_unitary E

end UMTC.Model
