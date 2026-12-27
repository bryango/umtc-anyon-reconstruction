module

public import UMTC.Slide.Marked
public import UMTC.Compiler.Compile
import UMTC.Circuit.Naturality

/-!
# The marked slide as a framed Artin word

The order of the leaves identifies each component with a cycle of
the compiled word. Give one marked cycle an extra integer framing.
Its twist is independent of the color on the Kirby component.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical
open UMTC.Circuit UMTC.Model

namespace UMTC.Slide

variable {A : Type} {X : Circuit.Tree (Option A)}

/-- A word together with its strand permutation and action in every category. -/
structure Compiled (g : Gate X X) where
  word : List (Crossing (X.width 0))
  perm : ∀ p, Crossing.permutation word (X.order p) = X.order (g.perm p)
  eval : ∀ C : UMTC.Category, braidMapWord C word ≫ (X.collapse C).hom =
    (X.collapse C).hom ≫ g.eval (fun _ => generator C)

theorem compile (g : Gate X X) (hg : g.Pure) : Nonempty (Compiled g) := by
  obtain ⟨w, hp, he⟩ := hg.as_word
  exact ⟨⟨w, hp, he⟩⟩

namespace Compiled

variable {g : Gate X X} (W : Compiled g)

/-- Cycles of the circuit and components of its Artin closure. -/
def cycles : g.Cycle ≃ Crossing.Cycle W.word := g.cycleEquiv W.word W.perm

theorem cycles_apply (p : X.Port) :
    W.cycles (g.cycle p) = Crossing.cycle W.word (X.order p) :=
  g.cycleEquiv_apply W.word W.perm p

/-- Retain the strand names on the compiled components. -/
def mark (k : Crossing.Cycle W.word) : Option A :=
  X.name (W.cycles.symm k).out

/-- The unique cycle containing the given port receives the specified twists. -/
def framed (p : X.Port) (t : ℤ) : FramedBraid :=
  ⟨_, W.word, fun k => if W.cycles.symm k = g.cycle p then t else 0⟩

theorem mark_apply (p : X.Port) :
    W.mark (Crossing.cycle W.word (X.order p)) = X.name p := by
  rw [← W.cycles_apply, mark, Equiv.symm_apply_apply]
  exact cycleOut g.perm X.name g.name_perm p

theorem framing_apply (p : X.Port) (t : ℤ) (k : Crossing.Cycle W.word) :
    (W.framed p t).framing k =
      if k = Crossing.cycle W.word (X.order p) then t else 0 := by
  change (if W.cycles.symm k = g.cycle p then t else 0) = _
  simp only [Equiv.symm_apply_eq, W.cycles_apply]

/-- Transport both the markings and an additional twist on a marked component. -/
theorem marked_eq (q : X.Port) (hq : X.name q = none)
    (horbit : ∀ r, X.name r = none → Equiv.Perm.SameCycle g.perm q r)
    (p : X.Port) (a : A) (hp : X.name p = some a) (t : ℤ)
    (C : UMTC.Category) (ρ : A → C.Label) :
    (W.framed p t).marked C W.mark ρ = C.twist (ρ a) ^ t *
      ∑ i, (C.d i / C.D) * qtrace (g.eval (color (simple C ∘ ρ) (simple C i))) := by
  let f (k : g.Cycle) (i : C.Label) :=
    markWeight C ρ (X.name k.out) i * C.twist i ^ (if k = g.cycle p then t else 0)
  calc
    _ = ∑ x : g.Cycle → C.Label, (∏ k, f k (x k)) *
        qtrace (X.color C (x ∘ g.cycle) ≫ g.eval (fun _ => generator C)) :=
      g.weighted_closure W.word W.perm W.eval C f
    _ = ∑ x : g.Cycle → C.Label, (∏ k, markWeight C ρ (X.name k.out) (x k)) *
        (C.twist (x (g.cycle p)) ^ t *
          qtrace (X.color C (x ∘ g.cycle) ≫ g.eval (fun _ => generator C))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [f, Finset.prod_mul_distrib, mul_assoc]
      rw [Finset.prod_eq_single_of_mem (f := fun k =>
        C.twist (x k) ^ (if k = g.cycle p then t else 0)) (g.cycle p) (Finset.mem_univ _)]
      · rw [ite_eq_left rfl]
      · intro k _ hk
        rw [ite_eq_right hk, zpow_zero]
    _ = _ := by
      rw [marked_eq_weighted g q hq horbit C ρ (fun x => C.twist (x (g.cycle p)) ^ t),
        Finset.mul_sum]
      have hname : X.name (g.cycle p).out = some a :=
        (cycleOut g.perm X.name g.name_perm p).trans hp
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hname]
      exact mul_left_comm _ _ _

end Compiled

/-- An ordinary framed braid realizing the marked closure with an extra twist. -/
theorem compile_framed (g : Gate X X) (hg : g.Pure)
    (q : X.Port) (hq : X.name q = none)
    (horbit : ∀ r, X.name r = none → Equiv.Perm.SameCycle g.perm q r)
    (p : X.Port) (a : A) (hp : X.name p = some a) (t : ℤ) :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option A),
      ∀ (C : UMTC.Category) (ρ : A → C.Label), b.marked C m ρ = C.twist (ρ a) ^ t *
        ∑ i, (C.d i / C.D) * qtrace (g.eval (color (simple C ∘ ρ) (simple C i))) := by
  obtain ⟨W⟩ := compile g hg
  exact ⟨W.framed p t, W.mark, W.marked_eq q hq horbit p a hp t⟩

end UMTC.Slide
