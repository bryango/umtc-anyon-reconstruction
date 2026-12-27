module

public import UMTC.Foundation.TreeComparison
import UMTC.Foundation.Support

/-!
# Associativity in the extracted fusion bases

On the two trees of a triple of simple objects, the entry of the given
associator is its generator coefficient. Comparing all these entries
gives the associativity diagram of the realization.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM) (h : (M.data f r).Coherence (M.duality f r))

local notation "C" => M.system f r h
local notation "P" => M.bases f r h

theorem law_assoc (hf : B.fusion.FEntries f) (hs : B.fusion.FSupports f) (a b c : A.Label) :
    let X := simple C a
    let Y := simple C b
    let Z := simple C c
    (P).frame.μ a b ▷ (P).frame.F.obj Z ≫ (P).frame.J (X ⊗ Y) Z ≫
        (P).frame.F.map (α_ X Y Z).hom =
      (α_ ((P).frame.F.obj X) ((P).frame.F.obj Y) ((P).frame.F.obj Z)).hom ≫
        (P).frame.F.obj X ◁ (P).frame.μ b c ≫ (P).frame.J X (Y ⊗ Z) := by
  intro X Y Z
  erw [← CategoryTheory.Category.assoc]
  refine M.law_of_entries f r h
    (X := tensor (tensor X Y) Z) (Y := tensor X (tensor Y Z))
    ((P).μ a b ▷ A.S c ≫ (P).frame.J (tensor X Y) Z)
    (A.S a ◁ (P).μ b c ≫ (P).frame.J X (tensor Y Z))
    (assocMap X Y Z) (α_ (A.S a) (A.S b) (A.S c)).hom
    ((((P).μ_unitary a b).whiskerRight (A.S c)).comp ((P).frame.J_unitary (tensor X Y) Z))
    ((((P).μ_unitary b c).whiskerLeft (A.S a)).comp ((P).frame.J_unitary X (tensor Y Z)))
    (fun p d => B.ls a b c d (A.c p.x.i) p.x.i p.i)
    (fun q d => B.rs a b c d (A.c q.y.i) q.y.i q.i)
    (M.ls_compare f r h a b c) (M.rs_compare f r h a b c) ?_
  intro p q e
  have hi : A.ch p.x.i = (a,b,A.c p.x.i) := Prod.ext p.x.left (Prod.ext p.x.right rfl)
  have hj : A.ch p.i = (A.c p.x.i,c,A.c p.i) := Prod.ext p.left (Prod.ext p.right rfl)
  have hk : A.ch q.y.i = (b,c,A.c q.y.i) := Prod.ext q.y.left (Prod.ext q.y.right rfl)
  have hl : A.ch q.i = (a,A.c q.y.i,A.c p.i) := Prod.ext q.left (Prod.ext q.right e.symm)
  rw [entry_assocMap, ite_eq_left
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  change _ = (M.data f r).f p.x.i p.i q.y.i q.i • 𝟙 _
  rw [M.data_f f r hs]
  exact B.localF hf a b c (A.c p.i) (A.c p.x.i) (A.c q.y.i)
    p.x.i p.i q.y.i q.i hi hj hk hl

end UMTC.Foundation.Raw.Basis.Duality.Modular
