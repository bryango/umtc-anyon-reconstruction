module

public import UMTC.Compiler.Shape
import UMTC.Compiler.Color
import UMTC.Calculus.Trace
import UMTC.Braid.Evaluation

/-!
# Closing the compiled braid

The enumeration of the leaves intertwines the permutations and induces
a bijection of components. Transport each coloring along this bijection.
The comparison isomorphism then identifies the traces of the colored words.
-/

public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC.Circuit.Gate

variable {A : Type} {X : Tree A}

private theorem same_cycle {α β : Type} [Finite α] [Finite β]
    {s : Equiv.Perm α} {t : Equiv.Perm β}
    (e : α ≃ β) (h : ∀ i, t (e i) = e (s i)) (i j : α) :
    s.SameCycle i j ↔ t.SameCycle (e i) (e j) := by
  have step (n : ℕ) : (t ^ n) (e i) = e ((s ^ n) i) := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ', pow_succ' s, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn, h]
  constructor
  · intro hij
    obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
    rw [← step]
    exact Equiv.Perm.SameCycle.rfl.pow_right
  · intro hij
    obtain ⟨n, hn⟩ := hij.exists_nat_pow_eq
    rw [step] at hn
    rw [← e.injective hn]
    exact Equiv.Perm.SameCycle.rfl.pow_right

/-- An intertwiner that is invertible identifies the two quantum traces. -/
private theorem trace_eq {C : UMTC.Category} {U V : Model.Obj C}
    (j : U ≅ V) (f : U ⟶ U) (g : V ⟶ V) (h : f ≫ j.hom = j.hom ≫ g) :
    Model.qtrace f = Model.qtrace g := by
  calc
    _ = Model.qtrace ((f ≫ j.hom) ≫ j.inv) := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [Model.qtrace_cyclic, h, Iso.inv_hom_id_assoc]

/-- The normalization of each Kirby color contributes one factor of the total dimension. -/
private theorem normalize {n : ℕ} (w : List (Crossing n)) (C : UMTC.Category) :
    C.toData.braidSum ⟨n, w, fun _ => 0⟩ =
      C.D⁻¹ * ∑ x : Crossing.Cycle w → C.Label, (∏ k, C.d (x k) / C.D) *
        Model.closedBraid C w (x ∘ Crossing.cycle w) := by
  rw [← Model.surgeryBraid_eq, Model.surgeryBraid]
  simp only [zpow_zero, mul_one, Finset.mul_sum, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, pow_succ, mul_inv_rev]
  simp only [div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

variable (g : Gate X X) (w : List (Crossing (X.width 0)))
  (hp : ∀ p : X.Port, Crossing.permutation w (X.order p) = X.order (g.perm p))

/-- Number the components of a compiled braid by the cycles of the original gate. -/
def cycleEquiv : g.Cycle ≃ Crossing.Cycle w :=
  Quotient.congr X.order (same_cycle X.order hp)

/-- The component of a leaf maps to the cycle of its input position. -/
theorem cycleEquiv_apply (p : X.Port) :
    g.cycleEquiv w hp (g.cycle p) = Crossing.cycle w (X.order p) := by exact Eq.refl _

variable (he : ∀ C : UMTC.Category, Model.braidMapWord C w ≫ (X.collapse C).hom =
    (X.collapse C).hom ≫ g.eval (fun _ => Model.generator C))

include hp he

/-- Closure commutes with arbitrary weights attached to individual components. -/
theorem weighted_closure (C : UMTC.Category) (f : g.Cycle → C.Label → ℂ) :
    (∑ x : Crossing.Cycle w → C.Label,
        (∏ k, f ((g.cycleEquiv w hp).symm k) (x k)) *
          Model.closedBraid C w (x ∘ Crossing.cycle w)) =
      ∑ y : g.Cycle → C.Label, (∏ k, f k (y k)) *
        Model.qtrace (X.color C (y ∘ g.cycle) ≫ g.eval (fun _ => Model.generator C)) := by
  let e := g.cycleEquiv w hp
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl C.Label)) _ _ fun x => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← e.prod_comp]
    simp only [e, Equiv.symm_apply_apply]
    rfl
  · apply trace_eq (X.collapse C)
    rw [Category.assoc, he, ← Category.assoc, X.collapse_color, Category.assoc]
    rfl

/-- Compiling and closing the braid preserves the entire Kirby sum. -/
theorem raw_eq_braidSum (C : UMTC.Category) :
    C.toData.braidSum ⟨_, w, fun _ => 0⟩ = C.D⁻¹ * g.raw C := by
  rw [normalize, raw]
  exact congrArg (C.D⁻¹ * ·) (g.weighted_closure w hp he C (fun _ i => C.d i / C.D))

end UMTC.Circuit.Gate
