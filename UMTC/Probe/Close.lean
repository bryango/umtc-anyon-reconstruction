module

public import UMTC.Probe.Functional

/-!
# Closing the test pair

The probe acts by one scalar on the input summand. Its two base lines
then close independently from the rest of the braid.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit.Gate

variable {A : Type} {X : Tree A} {C : UMTC.Category}

private theorem close_pair {B B' Y Y' : Obj C}
    (b : B ⟶ B') (y : Y ⟶ Y') (P : B ⟶ B) (g : Y' ⟶ Y') (k : B' ⊗ Y' ⟶ B' ⊗ Y') (r : ℂ)
    (hb : b ≫ dagger b = 𝟙 _) (hk : (b ⊗ₘ y) ≫ k = r • ((P ≫ b) ⊗ₘ y)) :
    qtrace (((dagger b ≫ b) ⊗ₘ (dagger y ≫ y)) ≫ k ≫ (𝟙 B' ⊗ₘ g)) =
      r * (qtrace P * qtrace ((dagger y ≫ y) ≫ g)) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc (b ⊗ₘ y) k, hk,
    Linear.smul_comp, Linear.comp_smul, qtrace_smul,
    tensorHom_comp_tensorHom, Category.comp_id, tensorHom_comp_tensorHom, qtrace_tensor,
    qtrace_cyclic (dagger b), Category.assoc, hb, Category.comp_id, Category.assoc]

/-- Evaluation of the closed test pair before summation over its two colors. -/
theorem withProbe_trace (g : Gate X X) (C : UMTC.Category) (a : A)
    (b : (Tree.base a).Port → C.Label) (x : X.Port → C.Label) :
    qtrace (((Tree.base a).pair X).color C (Sum.elim b x) ≫
      (g.withProbe a).eval (fun _ => generator C)) =
      X.probeWeight C a (b (.inl ())) x *
        ((if b (.inr ()) = C.duality.dual (b (.inl ())) then C.D else 0) *
          qtrace (X.color C x ≫ g.eval (fun _ => generator C))) := by
  have he := close_pair ((Tree.base a).includeColor C b) (X.includeColor C x)
    (kirbyMap ((Tree.base a).tinted C b)) (g.eval (fun _ => generator C))
    ((X.probe a).eval (fun _ => generator C)) _ ((Tree.base a).includeColor_self C b)
    (X.eval_probe C a b x)
  rw [Tree.includeColor_dagger, Tree.includeColor_dagger] at he
  have hp : qtrace (kirbyMap ((Tree.base a).tinted C b)) =
      if b (.inr ()) = C.duality.dual (b (.inl ())) then C.D else 0 :=
    qtrace_kirby_pair C (b (.inl ())) (b (.inr ()))
  rw [hp] at he
  exact he

end UMTC.Circuit.Gate
