module

public import UMTC.Extraction.Definitions

/-!
# Transport to a functor that relabels simple summands

A unitary choice of bases in the images of the simple summands identifies
the underlying functor with a relabeling. Conjugating the structural maps
preserves their unitarity, the associativity diagram and the braiding diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Model

variable {C B : UMTC.Category} {E : RibbonEquivalence C B}

/-- Isomorphic simple summands have the same grade. -/
theorem label_eq_of_iso {a b : C.Label} (i : simple C a ≅ simple C b) : a = b := by
  have h : entry i.hom () () ≠ 0 := by
    intro hz
    have he := congrArg (fun f => entry f () ()) i.hom_inv_id
    erw [entry_comp, entry_id] at he
    change (∑ y : Unit, entry i.hom () y * entry i.inv y ()) = _ at he
    simp [hz] at he
    exact he rfl
  exact support h

namespace Alignment

variable (A : Alignment E)

/-- The unit comparison identifies the labels of the two units. -/
theorem unit : A.label C.unit = B.unit :=
  label_eq_of_iso ((A.η.app (unitObj C)) ≪≫ (Functor.Monoidal.εIso E.F).symm)

/-- Naturality identifies the twists in the aligned bases. -/
theorem twistMap_eq (X : Obj C) :
    (regrade A.label).map (twistMap X) = twistMap ((regrade A.label).obj X) := by
  have ht : E.F.map (twistMap X) = twistMap (E.F.obj X) := E.twist X
  apply (cancel_mono (A.η.hom.app X)).mp
  rw [A.η.hom.naturality, ht, twistMap_naturality]

theorem twist (a : C.Label) : C.twist a = B.twist (A.label a) := by
  have h := congrArg (fun f => entry f () ()) (A.twistMap_eq (simple C a))
  change entry (twistMap (simple C a)) () () =
    entry (twistMap (simple B (A.label a))) () () at h
  erw [entry_twistMap, entry_twistMap] at h
  split_ifs at h <;> first | exact h | exact False.elim ((by assumption : ¬ () = ()) rfl)

theorem unitary_inv (X : Obj C) : IsUnitary (A.η.inv.app X) := by
  rw [← Iso.app_inv, ← (A.η.app X).dagger_hom_eq_inv_of_isUnitary (A.unitary X)]
  exact (A.unitary X).dagger

/-- The tensorator expressed in the chosen bases. -/
def J (X Y : Obj C) :
    tensor ((regrade A.label).obj X) ((regrade A.label).obj Y) ⟶
      (regrade A.label).obj (tensor X Y) :=
  (A.η.hom.app X ⊗ₘ A.η.hom.app Y) ≫
    Functor.LaxMonoidal.μ E.F X Y ≫ A.η.inv.app (X ⊗ Y)

theorem unitary_J (X Y : Obj C) : IsUnitary (A.J X Y) :=
  ((A.unitary X).tensorHom (A.unitary Y)).comp
    ((Functor.isUnitary_μ E.F X Y).comp (A.unitary_inv (X ⊗ Y)))

theorem braid_J (X Y : Obj C) :
    A.J X Y ≫ (regrade A.label).map (braidMap X Y) =
      braidMap ((regrade A.label).obj X) ((regrade A.label).obj Y) ≫ A.J Y X := by
  change A.J X Y ≫ (regrade A.label).map (β_ X Y).hom =
    (β_ ((regrade A.label).obj X) ((regrade A.label).obj Y)).hom ≫ A.J Y X
  simp only [J, Category.assoc]
  rw [← A.η.inv.naturality, Functor.LaxBraided.braided_assoc,
    BraidedCategory.braiding_naturality_assoc]

/-- The aligned functor supplies coherent unitary matrices on all tensor products. -/
def comparison : Comparison C B where
  label := A.label
  unit := A.unit
  twist := A.twist
  J := A.J
  unitary := A.unitary_J
  natural f g := by
    let := Functor.Monoidal.transport A.η.symm
    exact Functor.LaxMonoidal.μ_natural (regrade A.label) f g
  assoc X Y Z := by
    let := Functor.Monoidal.transport A.η.symm
    exact Functor.LaxMonoidal.associativity (regrade A.label) X Y Z
  braid := A.braid_J

end Alignment

end UMTC.Model
