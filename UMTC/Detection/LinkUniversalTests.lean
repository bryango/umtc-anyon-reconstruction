module

public import UMTC.Wiring.Tags
import UMTC.Probe.Pair
import UMTC.Probe.Trace
import UMTC.Calculus.Elementary

/-!
# Testing compatibility after assigning the colors

A meridian around a strand and the dual of another tests their equality.
Three such meridians test a whole fusion channel. Taking the tensor product
over the matched channels allows distinct names to have the same color.
-/

public section

open CategoryTheory MonoidalCategory UMTC.Circuit
open scoped Classical

namespace UMTC.Wiring

variable {A : Type} {n : ℕ}

private theorem testLabel (a b : A) :
    ∃ (X : Circuit.Tree (A ⊕ A)) (g : Gate X X),
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        Model.qtrace (g.eval (read C ρ)) = if ρ a = ρ b then C.D else 0 := by
  let X : Circuit.Tree (A ⊕ A) := .pair (.leaf (.inr b)) (.leaf (.inl a))
  refine ⟨X, .meridian X, fun C ρ => ?_⟩
  change Model.qtrace
    (Model.kirbyMap (Model.simple C (C.duality.dual (ρ b)) ⊗ Model.simple C (ρ a))) = _
  rw [Model.qtrace_kirby_pair, C.coherent.ribbon.dual_dual]

private theorem combine {P Q : Prop} [Decidable P] [Decidable Q] (x y : ℂ) :
    (if P then x else 0) * (if Q then y else 0) = if P ∧ Q then x * y else 0 := by
  by_cases h : P <;> simp [h, mul_ite]

private theorem testChannel (a b : Channel A) :
    ∃ (X : Circuit.Tree (A ⊕ A)) (g : Gate X X),
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        Model.qtrace (g.eval (read C ρ)) =
          if Channel.map ρ a = Channel.map ρ b then C.D ^ 3 else 0 := by
  obtain ⟨X, f, hf⟩ := testLabel a.1 b.1
  obtain ⟨Y, g, hg⟩ := testLabel a.2.1 b.2.1
  obtain ⟨Z, k, hk⟩ := testLabel a.2.2 b.2.2
  refine ⟨.pair X (.pair Y Z), f.par (g.par k), fun C ρ => ?_⟩
  erw [Gate.eval, Gate.eval, Model.qtrace_tensor, Model.qtrace_tensor, hf, hg, hk]
  rw [combine C.D C.D, combine C.D (C.D * C.D)]
  simp only [Channel.map, Prod.mk.injEq, pow_succ, pow_zero, one_mul, mul_assoc]

private theorem testSet (w : Fin n → Block.Signed A) (p : Out w ≃ In w) (s : Finset (Out w)) :
    ∃ (X : Circuit.Tree (A ⊕ A)) (g : Gate X X),
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        Model.qtrace (g.eval (read C ρ)) =
          if ∀ i ∈ s, Channel.map ρ (src w i) = Channel.map ρ (tgt w (p i))
          then C.D ^ (3 * s.card) else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.empty, .id .empty, fun C ρ => ?_⟩
    change Model.qtrace (𝟙 (Model.simple C C.unit)) = _
    simp [Model.qtrace_id_simple, C.coherent.modular.unit_dim]
  | @insert i s hi ih =>
    obtain ⟨X, f, hf⟩ := testChannel (src w i) (tgt w (p i))
    obtain ⟨Y, g, hg⟩ := ih
    refine ⟨.pair X Y, f.par g, fun C ρ => ?_⟩
    erw [Gate.eval, Model.qtrace_tensor, hf, hg]
    rw [combine, Finset.card_insert_of_notMem hi, Nat.mul_add, Nat.mul_one, Nat.add_comm,
      pow_add]
    simp only [Finset.forall_mem_insert]

/-- The result is a power of the total dimension when all the assigned
channels match and vanishes otherwise. -/
theorem equalities (w : Fin n → Block.Signed A) (p : Out w ≃ In w) :
    ∃ (X : Circuit.Tree (A ⊕ A)) (g : Gate X X),
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        Model.qtrace (g.eval (read C ρ)) =
          if ∀ i, Channel.map ρ (src w i) = Channel.map ρ (tgt w (p i))
          then C.D ^ (3 * Fintype.card (Out w)) else 0 := by
  simpa only [Finset.mem_univ, forall_const, Finset.card_univ] using testSet w p Finset.univ

end UMTC.Wiring
