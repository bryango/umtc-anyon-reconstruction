module

public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.CategoryTheory.Dagger.Basic

/-!
# Equivalence with a chosen unitary counit

Choose one representative in the source for each object in the target.
Conjugating arrows by the chosen isomorphisms before taking preimages
makes those very isomorphisms the components of the counit.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace UMTC.Ambient

universe u v u' v'

variable {A : Type u} {B : Type v} [CategoryTheory.Category.{u'} A]
    [CategoryTheory.Category.{v'} B] (F : A ⥤ B) [F.IsEquivalence]

/-- Choose a quasi-inverse using prescribed representatives and isomorphisms. -/
def chosenInverse (X : B → A) (i : ∀ Y, F.obj (X Y) ≅ Y) : B ⥤ A where
  obj := X
  map {Y Z} f := F.preimage ((i Y).hom ≫ f ≫ (i Z).inv)
  map_id Y := by apply F.map_injective; simp
  map_comp f g := by apply F.map_injective; simp

/-- The forward functor is definitionally `F`, and the counit is the chosen family. -/
def chosenEquivalence (X : B → A) (i : ∀ Y, F.obj (X Y) ≅ Y) : A ≌ B where
  functor := F
  inverse := chosenInverse F X i
  unitIso := NatIso.ofComponents (fun a => (F.preimageIso (i (F.obj a))).symm)
    (fun f => F.map_injective (by simp [chosenInverse]))
  counitIso := NatIso.ofComponents i (by simp [chosenInverse])
  functor_unitIso_comp a := by
    change F.map (F.preimage (i (F.obj a)).inv) ≫ (i (F.obj a)).hom = _
    rw [F.map_preimage, Iso.inv_hom_id]

theorem unitary_equivalence [DaggerCategory B]
    (h : ∀ Y, ∃ X, ∃ i : F.obj X ≅ Y, IsUnitary i.hom) :
    ∃ e : A ≌ B, e.functor = F ∧ ∀ Y, IsUnitary (e.counit.app Y) := by
  choose X i hi using h
  exact ⟨chosenEquivalence F X i, rfl, hi⟩

end UMTC.Ambient
