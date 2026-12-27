module

public import UMTC.Wiring.Trees
public import UMTC.Compiler.Pure
import UMTC.Wiring.PermJoin

/-!
# Routing blocks of strands

Normalize both parenthesizations to right-associated lists. A permutation
of the lists can be implemented with adjacent braidings of entire blocks.
All braids are chosen before the category and the states are specified.
-/

public section

open CategoryTheory MonoidalCategory
open UMTC.Circuit

namespace UMTC.Wiring

variable {K B : Type} {τ : K → Circuit.Tree B} {X Y Z W : Circuit.Tree K}

private def Route (τ : K → Circuit.Tree B) (X Y : Circuit.Tree K) : Prop :=
  ∃ g : Gate (flat τ X) (flat τ Y), g.Pure ∧
    ∀ (C : UMTC.Category) (S : B → Model.Obj C) (x : ∀ k, 𝟙_ (Model.Obj C) ⟶ (τ k).obj S),
      joined τ S x X ≫ g.eval S = joined τ S x Y

private theorem Route.refl (τ : K → Circuit.Tree B) (X : Circuit.Tree K) : Route τ X X := by
  refine ⟨.id _, trivial, fun C S x => ?_⟩
  rw [Gate.eval, CategoryTheory.Category.comp_id]

private theorem Route.trans (h : Route τ X Y) (k : Route τ Y Z) : Route τ X Z := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨.seq f g, ⟨hf, hg⟩, fun C S x => by
    rw [Gate.eval, ← CategoryTheory.Category.assoc, ef, eg]⟩

private theorem Route.pair (h : Route τ X Y) (k : Route τ Z W) :
    Route τ (X.pair Z) (Y.pair W) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨.par f g, ⟨hf, hg⟩, fun C S x => ?_⟩
  erw [Gate.eval, joined, join_map, ef, eg]
  rfl

private def Both (τ : K → Circuit.Tree B) (X Y : Circuit.Tree K) : Prop := Route τ X Y ∧ Route τ Y X

private theorem Both.refl (τ : K → Circuit.Tree B) (X : Circuit.Tree K) : Both τ X X :=
  ⟨Route.refl τ X, Route.refl τ X⟩

private theorem Both.trans (h : Both τ X Y) (k : Both τ Y Z) : Both τ X Z :=
  ⟨h.1.trans k.1, k.2.trans h.2⟩

private theorem Both.pair (h : Both τ X Y) (k : Both τ Z W) :
    Both τ (X.pair Z) (Y.pair W) :=
  ⟨h.1.pair k.1, h.2.pair k.2⟩

private theorem Both.assoc (τ : K → Circuit.Tree B) (X Y Z : Circuit.Tree K) :
    Both τ ((X.pair Y).pair Z) (X.pair (Y.pair Z)) := by
  constructor
  · exact ⟨.assoc (flat τ X) (flat τ Y) (flat τ Z), trivial,
      fun _ _ _ => join_assoc _ _ _⟩
  · refine ⟨.unassoc (flat τ X) (flat τ Y) (flat τ Z), trivial, fun C S x => ?_⟩
    exact (Iso.comp_inv_eq _).mpr (join_assoc _ _ _).symm

private theorem Both.left (τ : K → Circuit.Tree B) (X : Circuit.Tree K) :
    Both τ (.pair .empty X) X := by
  constructor
  · exact ⟨.left (flat τ X), trivial, fun _ _ _ => join_left _⟩
  · refine ⟨.unleft (flat τ X), trivial, fun C S x => ?_⟩
    exact (Iso.comp_inv_eq _).mpr (join_left _).symm

private theorem Both.right (τ : K → Circuit.Tree B) (X : Circuit.Tree K) :
    Both τ (.pair X .empty) X := by
  constructor
  · exact ⟨.right (flat τ X), trivial, fun _ _ _ => join_right _⟩
  · refine ⟨.unright (flat τ X), trivial, fun C S x => ?_⟩
    exact (Iso.comp_inv_eq _).mpr (join_right _).symm

private theorem Route.over (τ : K → Circuit.Tree B) (X Y : Circuit.Tree K) :
    Route τ (.pair X Y) (.pair Y X) :=
  ⟨.over (flat τ X) (flat τ Y), trivial, fun _ _ _ => join_braid _ _⟩

private def chain : List K → Circuit.Tree K
  | [] => .empty
  | k :: l => .pair (.leaf k) (chain l)

private theorem chain_append (τ : K → Circuit.Tree B) (l r : List K) :
    Both τ (.pair (chain l) (chain r)) (chain (l ++ r)) := by
  induction l with
  | nil => exact Both.left τ (chain r)
  | cons k l ih =>
    exact (Both.assoc τ (.leaf k) (chain l) (chain r)).trans
      ((Both.refl τ (.leaf k)).pair ih)

private theorem normalize (τ : K → Circuit.Tree B) (X : Circuit.Tree K) : Both τ X (chain (leaves X)) := by
  induction X with
  | empty => exact Both.refl τ .empty
  | leaf k => exact ⟨(Both.right τ (.leaf k)).2, (Both.right τ (.leaf k)).1⟩
  | pair X Y h k => exact (h.pair k).trans (chain_append τ (leaves X) (leaves Y))

private theorem chain_perm (τ : K → Circuit.Tree B) {l r : List K} (h : l.Perm r) :
    Route τ (chain l) (chain r) := by
  induction h with
  | nil => exact Route.refl τ .empty
  | cons k _ h => exact (Route.refl τ (.leaf k)).pair h
  | swap i j t =>
    exact (Both.assoc τ (.leaf j) (.leaf i) (chain t)).2.trans
      (((Route.over τ (.leaf j) (.leaf i)).pair (Route.refl τ (chain t))).trans
        (Both.assoc τ (.leaf i) (.leaf j) (chain t)).1)
  | trans _ _ h k => exact h.trans k

/-- Permute vacuum blocks with structural maps and crossings alone. -/
theorem permute_pure (τ : K → Circuit.Tree B) {X Y : Circuit.Tree K} (h : (leaves X).Perm (leaves Y)) :
    ∃ g : Gate (flat τ X) (flat τ Y), g.Pure ∧
      ∀ (C : UMTC.Category) (S : B → Model.Obj C) (x : ∀ k, 𝟙_ (Model.Obj C) ⟶ (τ k).obj S),
        joined τ S x X ≫ g.eval S = joined τ S x Y :=
  (normalize τ X).1.trans ((chain_perm τ h).trans (normalize τ Y).2)

/-- One routing works for every choice of states in all categories. -/
theorem permute (τ : K → Circuit.Tree B) {X Y : Circuit.Tree K} (h : (leaves X).Perm (leaves Y)) :
    ∃ g : Gate (flat τ X) (flat τ Y),
      ∀ (C : UMTC.Category) (S : B → Model.Obj C) (x : ∀ k, 𝟙_ (Model.Obj C) ⟶ (τ k).obj S),
        joined τ S x X ≫ g.eval S = joined τ S x Y := by
  obtain ⟨g, _, hg⟩ := permute_pure τ h
  exact ⟨g, hg⟩

end UMTC.Wiring
