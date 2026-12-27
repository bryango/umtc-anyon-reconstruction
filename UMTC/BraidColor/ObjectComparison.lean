module

public import UMTC.BraidColor.Objects
public import UMTC.BraidColor.Statement

/-!
# Changing representatives in a colored braid closure

Tensor the chosen isomorphisms along the strands. Naturality moves this
tensor product through the word, exchanging the two factors at each
crossing. On closing the braid the initial and final identifications agree,
so cyclicity of the ribbon trace removes them.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory) {n : ℕ}

private theorem last_compare {X X' A A' B B' : C.Carrier}
    (u : X ⟶ X') (a : A ⟶ A') (b : B ⟶ B') (neg : Bool) :
    RibbonWord.last C.Carrier X A B neg ≫ ((u ⊗ₘ b) ⊗ₘ a) =
      ((u ⊗ₘ a) ⊗ₘ b) ≫ C.coloredLast X' A' B' neg := by
  cases neg <;> simp only [RibbonWord.last, coloredLast, Bool.false_eq_true, ↓reduceIte,
    CategoryTheory.Category.assoc]
  · rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, braiding_naturality,
      ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality]
  · rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, braiding_inv_naturality,
      ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality]

section

variable {K : Type} (x : K → C.Label) (Y : K → C.Carrier) (e : ∀ k, Y k ≅ C.strand (x k))

private def strandIso : (n : ℕ) → (f : Fin n → K) →
    RibbonWord.comb C.Carrier n (Y ∘ f) ≅ C.coloredComb n (x ∘ f)
  | 0, _ => Iso.refl _
  | n + 1, f => tensorIso (strandIso n (Fin.init f)) (e (f (Fin.last n)))

private theorem change_strand {a b : K} (h : a = b) :
    eqToHom (congrArg Y h) ≫ (e b).hom =
      (e a).hom ≫ eqToHom (congrArg C.strand (congrArg x h)) := by
  subst b
  simp

private theorem change_comb {f g : Fin n → K} (h : f = g) :
    eqToHom (congrArg (fun s => RibbonWord.comb C.Carrier n (Y ∘ s)) h) ≫
        (C.strandIso x Y e n g).hom =
      (C.strandIso x Y e n f).hom ≫ eqToHom (congrArg (fun s => C.coloredComb n (x ∘ s)) h) := by
  subst g
  simp

private theorem surrounded_compare (l : ℕ) (neg : Bool) (r : ℕ)
    (f g : Fin (l+2+r) → K) (h : Crossing.Tracks l r neg f g) :
    RibbonWord.surrounded C.Carrier l neg r (Y ∘ f) (Y ∘ g) (fun i => congrArg Y (h i)) ≫
        (C.strandIso x Y e _ g).hom =
      (C.strandIso x Y e _ f).hom ≫
        C.coloredSurrounded l neg r (x ∘ f) (x ∘ g) (fun i => congrArg x (h i)) := by
  induction r with
  | zero =>
    erw [RibbonWord.surrounded, coloredSurrounded, strandIso, strandIso, strandIso, strandIso,
      tensorIso_hom, tensorIso_hom, tensorIso_hom, tensorIso_hom,
      CategoryTheory.Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      C.change_comb x Y e h.prefix.symm, C.change_strand x Y e h.penultimate.symm,
      C.change_strand x Y e h.final.symm, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
      ← CategoryTheory.Category.assoc, C.last_compare, CategoryTheory.Category.assoc]
    rfl
  | succ r ih =>
    erw [RibbonWord.surrounded, coloredSurrounded, strandIso, strandIso, tensorIso_hom,
      tensorIso_hom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih _ _ h.init,
      C.change_strand x Y e h.last.symm]
    rfl

private theorem artin_compare (a : Crossing n) (f g : Fin n → K) (h : ∀ i, g (a.swap i) = f i) :
    RibbonWord.artin C.Carrier a (Y ∘ f) (Y ∘ g) (fun i => congrArg Y (h i)) ≫
        (C.strandIso x Y e n g).hom =
      (C.strandIso x Y e n f).hom ≫
        C.coloredArtin a (x ∘ f) (x ∘ g) (fun i => congrArg x (h i)) := by
  rcases a with ⟨l,r,rfl,b⟩
  exact C.surrounded_compare x Y e l b r f g h

private theorem word_compare (w : List (Crossing n)) (f g : Fin n → K)
    (h : ∀ i, g (Crossing.permutation w i) = f i) :
    RibbonWord.word C.Carrier w (Y ∘ f) (Y ∘ g) (fun i => congrArg Y (h i)) ≫
        (C.strandIso x Y e n g).hom =
      (C.strandIso x Y e n f).hom ≫
        C.coloredWord w (x ∘ f) (x ∘ g) (fun i => congrArg x (h i)) := by
  induction w generalizing f g with
  | nil =>
    exact C.change_comb x Y e (funext (show ∀ i, g i = f i from h)).symm
  | cons a w ih =>
    erw [RibbonWord.word, coloredWord, CategoryTheory.Category.assoc,
      ih (g ∘ Crossing.permutation w) g (fun _ => rfl), ← CategoryTheory.Category.assoc,
      C.artin_compare x Y e a f (g ∘ Crossing.permutation w) h, CategoryTheory.Category.assoc]
    rfl

end

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- Replacing the object on each closed component by an isomorphic
simple representative preserves the colored ribbon trace. -/
theorem qtrace_closure (w : List (Crossing n)) (x : Crossing.Cycle w → C.Label)
    (Y : Crossing.Cycle w → C.Carrier) (e : ∀ k, Y k ≅ C.strand (x k)) :
    C.qtrace (RibbonWord.closure C.Carrier w Y) = C.coloredTrace w x := by
  let i := C.strandIso x Y e n (Crossing.cycle w)
  let F := C.coloredWord w (x ∘ Crossing.cycle w) (x ∘ Crossing.cycle w)
    (fun j => congrArg x (Crossing.cycle_permutation w j))
  have h : RibbonWord.closure C.Carrier w Y ≫ i.hom = i.hom ≫ F :=
    C.word_compare x Y e w _ _ (Crossing.cycle_permutation w)
  refine (C.unit_schur _).unique (C.trace_eq_smul (RibbonWord.closure C.Carrier w Y)) ?_
  rw [← CategoryTheory.Category.comp_id (RibbonWord.closure C.Carrier w Y), ← i.hom_inv_id,
    ← CategoryTheory.Category.assoc, h, TauCeti.trace_comm, Iso.inv_hom_id_assoc]
  exact C.trace_eq_smul F

end UMTC.UnitaryModularCategory
