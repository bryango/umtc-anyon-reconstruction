module

public import UMTC.Detection.LinkWeights
import UMTC.Detection.LinkLift

/-!
# A partially named braid measures its marked geometric closure

Numbering the ports of a lifted braid identifies its cycles with the
embedded components. For any fixed color on each component, the probes
select exactly the prescribed marks and leave the other colors free.
-/

public section

noncomputable section

open CategoryTheory UMTC.Circuit
open scoped Classical

namespace UMTC.MarkedLink

private theorem same_cycle {I J : Type} [Fintype I] [Fintype J]
    {σ : Equiv.Perm I} {τ : Equiv.Perm J}
    (e : I ≃ J) (h : ∀ p, e (σ p) = τ (e p)) (p q : I) :
    σ.SameCycle p q ↔ τ.SameCycle (e p) (e q) := by
  have step (n : ℕ) : e ((σ ^ n) p) = (τ ^ n) (e p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ' τ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  constructor
  · intro hp
    obtain ⟨n, rfl⟩ := hp.exists_nat_pow_eq
    rw [step]
    exact Equiv.Perm.SameCycle.rfl.pow_right
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    rw [← step] at hn
    rw [← e.injective hn]
    exact Equiv.Perm.SameCycle.rfl.pow_right

variable {A : Type} [Fintype A] (L : MarkedLink A) (t : Test (Option A))
  (e : t.tree.Port ≃ Fin L.braid.strands)

/-- Each cycle corresponds to the actual link component containing its input strand. -/
def componentEquiv (he : ∀ p, e (t.gate.perm p) = Crossing.permutation L.braid.word (e p)) :
    t.gate.Cycle ≃ L.link.Component :=
  Quotient.congr e (same_cycle e he)

private theorem probe_eq
    (hn : ∀ p, t.tree.name p = L.mark (Crossing.cycle L.braid.word (e p)))
    (C : UMTC.Category) (ρ : A → C.Label) (x : L.link.Component → C.Label) :
    t.partialSelect C ρ ((x ∘ Crossing.cycle L.braid.word) ∘ e) =
      ∏ i, test C ρ (L.mark (Crossing.cycle L.braid.word i))
        (x (Crossing.cycle L.braid.word i)) := by
  rw [partialSelect_eq, ← e.prod_comp]
  exact Finset.prod_congr rfl fun p _ => congrArg (fun z => test C ρ z _) (hn p)

private theorem measured
    (hf : ∀ k, L.link.framing k = L.braid.blackboard k)
    (he : ∀ p, e (t.gate.perm p) = Crossing.permutation L.braid.word (e p))
    (hn : ∀ p, t.tree.name p = L.mark (Crossing.cycle L.braid.word (e p)))
    (C : UMTC.Category) (ρ : A → C.Label)
    (ht : ∀ s, Model.qtrace (t.tree.color C (s ∘ e) ≫
      t.gate.eval (fun _ => Model.generator C)) = Model.closedBraid C L.braid.word s) :
    t.partialObserve C ρ = L.observe C ρ := by
  let f := L.componentEquiv t e he
  symm
  unfold observe value Test.partialObserve Gate.functional
  simp only [hf, sub_self, zpow_zero, mul_one, Finset.mul_sum]
  refine Fintype.sum_equiv (f.symm.arrowCongr (Equiv.refl C.Label)) _ _ fun x => ?_
  change _ = (∏ k, C.d (x (f k)) / C.D) *
    (t.partialSelect C ρ ((x ∘ Crossing.cycle L.braid.word) ∘ e) *
      Model.qtrace (t.tree.color C ((x ∘ Crossing.cycle L.braid.word) ∘ e) ≫
        t.gate.eval (fun _ => Model.generator C)))
  rw [ht, L.probe_eq t e hn, f.prod_comp (fun k => C.d (x k) / C.D),
    ← mul_assoc (∏ k, C.d (x k) / C.D), L.test_weights C ρ]
  simp only [mul_assoc]

/-- One named expression gives this marked geometric observation in every category. -/
theorem asTest (hf : ∀ k, L.link.framing k = L.braid.blackboard k) :
    ∃ t : Test (Option A), ∀ (C : UMTC.Category) (ρ : A → C.Label),
      t.partialObserve C ρ = L.observe C ρ := by
  obtain ⟨g,e,he,hn,ht⟩ := Detection.liftClosed L.braid.word L.mark
  exact ⟨⟨_,g⟩, fun C ρ => L.measured ⟨_,g⟩ e hf he hn C ρ (ht C)⟩

end UMTC.MarkedLink
