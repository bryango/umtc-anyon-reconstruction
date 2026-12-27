module

public import UMTC.Probe.Transport
public import UMTC.Circuit.Color
import UMTC.Circuit.Naturality

/-!
# Evaluating a probe on the colored input summands

Start with a vacuum pair and test each leaf with the selected name.
Every match contributes the square of the normalized cutting coefficient.
A failure annihilates the entire input.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit.Tree

variable {A : Type} {C : UMTC.Category}

private theorem step_natural {X Y Z U V W : Obj C}
    (e : X ⟶ U) (f : Y ⟶ V) (g : Z ⟶ W) :
    ((e ⊗ₘ f) ⊗ₘ g) ≫
      (((α_ U V W).hom ≫ (𝟙 U ⊗ₘ kirbyMap (V ⊗ W))) ≫ (α_ U V W).inv) ≫
      (kirbyMap (U ⊗ V) ⊗ₘ 𝟙 W) =
      ((α_ X Y Z).hom ≫ X ◁ kirbyMap (Y ⊗ Z) ≫ (α_ X Y Z).inv) ≫
      kirbyMap (X ⊗ Y) ▷ Z ≫ ((e ⊗ₘ f) ⊗ₘ g) := by
  rw [Category.assoc, Category.assoc, associator_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, kirbyMap_natural (f ⊗ₘ g),
    ← whiskerLeft_comp_tensorHom, Category.assoc, associator_inv_naturality_assoc,
    tensorHom_comp_tensorHom, Category.comp_id, kirbyMap_natural (e ⊗ₘ f), ← whiskerRight_comp_tensorHom]
  simp only [Category.assoc]

private theorem step_action (u v w : C.Label) {U V W : Obj C}
    (e : simple C u ⟶ U) (f : simple C v ⟶ V) (g : simple C w ⟶ W) :
    ((kirbyMap (simple C u ⊗ simple C v) ≫ (e ⊗ₘ f)) ⊗ₘ g) ≫
      (((α_ U V W).hom ≫ (𝟙 U ⊗ₘ kirbyMap (V ⊗ W))) ≫ (α_ U V W).inv) ≫
      (kirbyMap (U ⊗ V) ⊗ₘ 𝟙 W) =
      (if u = w then (C.D / C.d u)^2 else 0) •
        ((kirbyMap (simple C u ⊗ simple C v) ≫ (e ⊗ₘ f)) ⊗ₘ g) := by
  rw [← whiskerRight_comp_tensorHom, Category.assoc, step_natural]
  simp only [Category.assoc]
  rw [reassoc_of% (kirby_sandwich C u v w), Linear.smul_comp]

theorem eval_walk (X : Tree A) (C : UMTC.Category) (a : A)
    (b : (base a).Port → C.Label) (x : X.Port → C.Label) :
    ((kirbyMap ((base a).tinted C b) ≫ (base a).includeColor C b) ⊗ₘ X.includeColor C x) ≫
      (X.walk a).eval (fun _ => generator C) = X.probeWeight C a (b (.inl ())) x •
        ((kirbyMap ((base a).tinted C b) ≫ (base a).includeColor C b) ⊗ₘ X.includeColor C x) := by
  induction X with
  | empty =>
    have h : (empty (A := A)).probeWeight C a (b (.inl ())) x = 1 := by
      unfold probeWeight
      exact Fintype.prod_empty (fun p : Empty =>
        if empty.name p = a then (if b (.inl ()) = x p then (C.D / C.d (b (.inl ())))^2 else 0) else 1)
    erw [h, one_smul, walk, Gate.eval, Category.comp_id]
  | leaf z =>
    have h : (leaf z).probeWeight C a (b (.inl ())) x =
        if z = a then (if b (.inl ()) = x () then (C.D / C.d (b (.inl ())))^2 else 0) else 1 :=
      Fintype.prod_unique (fun p : Unit =>
        if z = a then (if b (.inl ()) = x p then (C.D / C.d (b (.inl ())))^2 else 0) else 1)
    rw [h, walk]
    split
    · exact step_action (C := C) (b (.inl ())) (b (.inr ())) (x ())
        (incl (generator C) (b (.inl ()))) (incl (generator C) (b (.inr ())))
        (incl (generator C) (x ()))
    · erw [one_smul, Gate.eval, Category.comp_id]
  | pair X Y ih jh =>
    rw [probeWeight_pair]
    exact probe_pair_action _ _ _ _ _ _ _ (ih (x ∘ Sum.inl)) (jh (x ∘ Sum.inr))

theorem eval_probe (X : Tree A) (C : UMTC.Category) (a : A)
    (b : (base a).Port → C.Label) (x : X.Port → C.Label) :
    ((base a).includeColor C b ⊗ₘ X.includeColor C x) ≫
      (X.probe a).eval (fun _ => generator C) = X.probeWeight C a (b (.inl ())) x •
        ((kirbyMap ((base a).tinted C b) ≫ (base a).includeColor C b) ⊗ₘ X.includeColor C x) := by
  change _ ≫ (kirbyMap ((base a).full C) ⊗ₘ 𝟙 (X.full C)) ≫
    (X.walk a).eval (fun _ => generator C) = _
  erw [tensorHom_comp_tensorHom_assoc, kirbyMap_natural, Category.comp_id]
  exact eval_walk X C a b x

end UMTC.Circuit.Tree
