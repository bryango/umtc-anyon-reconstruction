module

public import UMTC.Slide.Color
public import UMTC.Circuit.Marked
public import UMTC.Circuit.Cycles
import UMTC.Circuit.Naturality

/-!
# One unmarked component

If all unmarked strands belong to a single cycle, each nonzero term in
the marked closure is determined by its color on that cycle. Any additional
weight, in particular a product of framing twists, survives the reduction.
-/

public section

noncomputable section

open CategoryTheory
open scoped Classical
open UMTC.Circuit UMTC.Model

namespace UMTC.Slide

variable {A : Type} {X : Circuit.Tree (Option A)} (g : Gate X X)
    (q : X.Port) (hq : X.name q = none)
    (horbit : ∀ p, X.name p = none → Equiv.Perm.SameCycle g.perm q p)
    (C : UMTC.Category) (ρ : A → C.Label)

include hq horbit

/-- Fix the marked colors and sum over the distinguished Kirby component. -/
theorem marked_eq_weighted (w : (g.Cycle → C.Label) → ℂ) :
    (∑ x : g.Cycle → C.Label, (∏ k, markWeight C ρ (X.name k.out) (x k)) *
      (w x * qtrace (X.color C (x ∘ g.cycle) ≫ g.eval (fun _ => generator C)))) =
    ∑ i, (C.d i / C.D) * (w (fun c => (X.name c.out).elim i ρ) *
      qtrace (g.eval (color (simple C ∘ ρ) (simple C i)))) := by
  let assign (i : C.Label) (c : g.Cycle) := (X.name c.out).elim i ρ
  have hnone : X.name (g.cycle q).out = none :=
    (cycleOut g.perm X.name g.name_perm q).trans hq
  have huniq (c : g.Cycle) (h : X.name c.out = none) : c = g.cycle q :=
    (Quotient.out_eq c).symm.trans (Quotient.sound (horbit c.out h).symm)
  have ha (i : C.Label) : assign i (g.cycle q) = i := by
    unfold assign
    rw [hnone]
    rfl
  have hinj : Function.Injective assign := by
    intro i j hij
    exact (ha i).symm.trans ((congrFun hij (g.cycle q)).trans (ha j))
  symm
  refine Fintype.sum_of_injective assign hinj _ _ ?_ ?_
  · intro x hx
    apply mul_eq_zero_of_left
    by_contra h
    refine hx ⟨x (g.cycle q), ?_⟩
    funext k
    cases hk : X.name k.out with
    | none =>
      rw [huniq k hk]
      exact ha _
    | some a =>
      have he : x k = ρ a := by
        by_contra hne
        apply h
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        rw [hk, markWeight, ite_eq_right hne]
      unfold assign
      rw [hk, he]
      rfl
  · intro i
    have hw : (∏ k, markWeight C ρ (X.name k.out) (assign i k)) = C.d i / C.D := by
      rw [Finset.prod_eq_single_of_mem (g.cycle q) (Finset.mem_univ _)]
      · rw [hnone, ha, markWeight]
      · intro k _ hk
        unfold assign
        cases he : X.name k.out with
        | none => exact (hk (huniq k he)).elim
        | some a => simp [markWeight]
    let τ : Option A → C.Label := fun a => a.elim i ρ
    have hcolor : assign i ∘ g.cycle = τ ∘ X.name := by
      funext p
      exact congrArg τ (cycleOut g.perm X.name g.name_perm p)
    have hobj : color (simple C ∘ ρ) (simple C i) = fun a => simple C (τ a) := by
      funext a
      cases a <;> rfl
    rw [hw, hcolor, g.qtrace_color C τ, hobj]

/-- The only free Kirby color belongs to the distinguished component. -/
theorem marked_eq :
    (∑ x : g.Cycle → C.Label, (∏ k, markWeight C ρ (X.name k.out) (x k)) *
      qtrace (X.color C (x ∘ g.cycle) ≫ g.eval (fun _ => generator C))) =
    ∑ i, (C.d i / C.D) * qtrace (g.eval (color (simple C ∘ ρ) (simple C i))) := by
  simpa only [one_mul] using marked_eq_weighted g q hq horbit C ρ (fun _ => 1)

end UMTC.Slide
