module

public import UMTC.Detection.Lift
import UMTC.Wiring.Rename
import UMTC.Circuit.Naturality
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numbered strands of a named braid

First give every output a distinct name. Lifting the word then records its permutation
by the names at the two ends. Renaming by the components of the closure preserves
both the permutation and the action on the full comb, even when several components
share a name. The color projector may still be chosen independently at every input.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Circuit UMTC.Model UMTC.Wiring

namespace UMTC.Detection

variable {A B : Type} {n : ℕ}

private def next (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) :=
  (Equiv.optionEquivSumPUnit _).symm.trans finSuccEquivLast.symm

private def position : {n : ℕ} → (x : Fin n → A) → (named x).Port ≃ Fin n
  | 0, _ => Equiv.equivOfIsEmpty Empty (Fin 0)
  | m + 1, x => (Equiv.sumCongr (position (Fin.init x)) (Equiv.refl Unit)).trans (next m)

private theorem named_position (x : Fin n → A) (p : (named x).Port) :
    (named x).name p = x (position x p) := by
  induction n with
  | zero => cases p
  | succ m ih =>
    cases p with
    | inl i =>
      change _ = x (next m (Sum.inl (position (Fin.init x) i)))
      exact (ih _ i).trans (congrArg x (finSuccEquivLast_symm_some _).symm)
    | inr j =>
      cases j
      exact congrArg x finSuccEquivLast_symm_none.symm

private theorem position_color (C : UMTC.Category) (x : Fin n → A) (s : Fin n → C.Label) :
    (named x).color C (s ∘ position x) ≫ (iso C x).hom =
      (iso C x).hom ≫ colorMap C n s := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let q := central (generator C) (fun a => Tensor.delta a (s (Fin.last m)))
    have h := congrArg (fun f : (named (Fin.init x)).full C ⟶ Model.comb C m => f ⊗ₘ q)
      (ih (Fin.init x) (Fin.init s))
    rw [← tensorHom_comp_whiskerRight, ← whiskerRight_comp_tensorHom] at h
    have hi : (s ∘ position x) ∘ Sum.inl = Fin.init s ∘ position (Fin.init x) := by
      funext i
      exact congrArg s (finSuccEquivLast_symm_some _)
    have hl : (s ∘ position x) (Sum.inr ()) = s (Fin.last m) :=
      congrArg s finSuccEquivLast_symm_none
    erw [Tree.color, hi, Tree.color, hl]
    exact h

private theorem rename_named (r : B → A) (x : Fin n → B) :
    rename r (named x) = named (r ∘ x) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [named, named, rename, rename, ih]
    rfl

private theorem rename_port (r : B → A) (X : Circuit.Tree B) :
    (rename r X).Port = X.Port := by
  induction X with
  | empty | leaf => rfl
  | pair X Y ih jh => simp only [rename, Circuit.Tree.Port, ih, jh]

private theorem trans_heq {I J K I' J' K' : Type}
    (hi : I = I') (hj : J = J') (hk : K = K')
    {u : I ≃ J} {v : J ≃ K} {u' : I' ≃ J'} {v' : J' ≃ K'}
    (hu : HEq u u') (hv : HEq v v') : HEq (u.trans v) (u'.trans v') := by
  subst I' J' K'
  rw [eq_of_heq hu, eq_of_heq hv]

private theorem sum_heq {I J K L I' J' K' L' : Type}
    (hi : I = I') (hj : J = J') (hk : K = K') (hl : L = L')
    {u : I ≃ J} {v : K ≃ L} {u' : I' ≃ J'} {v' : K' ≃ L'}
    (hu : HEq u u') (hv : HEq v v') :
    HEq (Equiv.sumCongr u v) (Equiv.sumCongr u' v') := by
  subst I' J' K' L'
  rw [eq_of_heq hu, eq_of_heq hv]

private theorem named_port (x : Fin n → A) (y : Fin n → B) :
    (named x).Port = (named y).Port := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [named, Circuit.Tree.Port]
    rw [ih _ (Fin.init y)]

private theorem position_heq (x : Fin n → A) (y : Fin n → B) :
    HEq (position x) (position y) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h := named_port (Fin.init x) (Fin.init y)
    exact trans_heq (congrArg (· ⊕ Unit) h) rfl rfl
      (sum_heq h rfl rfl rfl (ih _ _) (HEq.rfl (a := Equiv.refl Unit)))
      (HEq.rfl (a := next m))

private theorem named_full (C : UMTC.Category) (x : Fin n → A) (y : Fin n → B) :
    (named x).full C = (named y).full C := by
  induction n with
  | zero => rfl
  | succ m ih => exact congrArg (· ⊗ generator C) (ih (Fin.init x) (Fin.init y))

private theorem iso_heq (C : UMTC.Category) (x : Fin n → A) (y : Fin n → B) :
    HEq (iso C x).hom (iso C y).hom := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have congrWhisker {I J : Obj C} (h : I = J) {f : I ⟶ Model.comb C m}
        {g : J ⟶ Model.comb C m} (k : HEq f g) :
        HEq (f ▷ generator C) (g ▷ generator C) := by
      subst J
      rw [eq_of_heq k]
    exact congrWhisker (named_full C (Fin.init x) (Fin.init y)) (ih _ _)

private theorem renamed_perm {X Y : Circuit.Tree B} (r : B → A) (f : Gate X Y) :
    HEq (Wiring.relabel r f).perm f.perm := by
  induction f with
  | @seq X Y Z f g ih jh =>
    exact trans_heq (rename_port r X) (rename_port r Y) (rename_port r Z) ih jh
  | @par X Y U V f g ih jh =>
    exact sum_heq (rename_port r X) (rename_port r Y) (rename_port r U) (rename_port r V) ih jh
  | _ =>
    simp only [Wiring.relabel, Gate.perm, rename, Circuit.Tree.Port]
    repeat rw [rename_port]

private theorem transport_gate (r : B → A) {X Y : Circuit.Tree B}
    (f : Gate X Y) {U V : Circuit.Tree A}
    (hu : rename r X = U) (hv : rename r Y = V) :
    ∃ g : Gate U V, HEq g.perm f.perm ∧ ∀ C : UMTC.Category,
      HEq (g.eval (fun _ => generator C)) (f.eval (fun _ => generator C)) := by
  subst U V
  exact ⟨Wiring.relabel r f, renamed_perm r f, fun C => relabel_eval r f (fun _ => generator C)⟩

private theorem transport_positions {I J U V : Type} (hi : I = U) (hj : J = V)
    {e : I ≃ Fin n} {d : J ≃ Fin n} {e' : U ≃ Fin n} {d' : V ≃ Fin n}
    {u : I ≃ J} {u' : U ≃ V} (he : HEq e e') (hd : HEq d d') (hu : HEq u u')
    (π : Equiv.Perm (Fin n)) (h : ∀ p, d' (u' p) = π (e' p)) :
    ∀ p, d (u p) = π (e p) := by
  subst U V
  rw [eq_of_heq he, eq_of_heq hd, eq_of_heq hu]
  exact h

private theorem transport_eval {C : UMTC.Category} {I J U V W : Obj C}
    (hi : I = U) (hj : J = V)
    {e : I ⟶ W} {d : J ⟶ W} {e' : U ⟶ W} {d' : V ⟶ W} {u : I ⟶ J} {u' : U ⟶ V}
    (he : HEq e e') (hd : HEq d d') (hu : HEq u u')
    (z : W ⟶ W) (h : u' ≫ d' = e' ≫ z) : u ≫ d = e ≫ z := by
  subst U V
  rw [eq_of_heq he, eq_of_heq hd, eq_of_heq hu]
  exact h

/-- A closed lift has the original strand permutation, names, and colored traces.
The colors can be varied independently at every input. -/
theorem liftClosed (w : List (Crossing n)) (x : Crossing.Cycle w → A) :
    let y := x ∘ Crossing.cycle w
    ∃ (g : Circuit.Gate (named y) (named y)) (e : (named y).Port ≃ Fin n),
      (∀ p, e (g.perm p) = Crossing.permutation w (e p)) ∧
      (∀ p, (named y).name p = y (e p)) ∧
      ∀ (C : UMTC.Category) (s : Fin n → C.Label),
        Model.qtrace ((named y).color C (s ∘ e) ≫ g.eval (fun _ => Model.generator C)) =
          Model.closedBraid C w s := by
  intro y
  let π := Crossing.permutation w
  let z := (id : Fin n → Fin n)
  have hy : y ∘ (z ∘ π) = y := by
    funext i
    exact congrArg x (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left)
  obtain ⟨f,hf⟩ := Lift.word w z
  have hy' : rename y (named (z ∘ π)) = named y := (rename_named _ _).trans (congrArg named hy)
  obtain ⟨g,hp,hg⟩ := transport_gate y f hy' (rename_named y z)
  refine ⟨g, position y, ?_, named_position y, ?_⟩
  · refine transport_positions (named_port y (z ∘ π)) (named_port y z)
      (position_heq _ _) (position_heq _ _) hp π (fun p => ?_)
    exact (named_position z (f.perm p)).symm.trans ((f.name_perm p).trans
      (named_position (z ∘ π) p))
  · intro C s
    have h := transport_eval (named_full C y (z ∘ π)) (named_full C y z)
      (iso_heq C y (z ∘ π)) (iso_heq C y z) (hg C) _ (hf C)
    let j := iso C y
    let a := (named y).color C (s ∘ position y) ≫ g.eval (fun _ => generator C)
    let b := colorMap C n s ≫ braidMapWord C w
    have he : a ≫ j.hom = j.hom ≫ b := by
      unfold a b j
      rw [CategoryTheory.Category.assoc, h, ← CategoryTheory.Category.assoc,
        position_color, CategoryTheory.Category.assoc]
    change qtrace a = qtrace b
    calc
      _ = qtrace ((a ≫ j.hom) ≫ j.inv) := by
        rw [CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
      _ = _ := by rw [qtrace_cyclic, he, Iso.inv_hom_id_assoc]

end UMTC.Detection
