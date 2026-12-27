module

public import UMTC.Probe.Close
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A single conditional sum

Summing the two base colors forces them to be dual. The surviving
component weights combine with the vacuum trace to give d² / D,
and the remaining colors are tested independently at each occurrence.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit

variable {A : Type} {X : Tree A}

private def pairLabels (C : UMTC.Category) (a : A) :
    (C.Label × C.Label) ≃ ((Tree.base a).Port → C.Label) where
  toFun t := Sum.elim (fun _ => t.1) (fun _ => t.2)
  invFun x := (x (.inl ()), x (.inr ()))
  left_inv _ := rfl
  right_inv x := by
    funext p
    rcases p with (_|_) <;> rfl

theorem Tree.sum_dualPair (C : UMTC.Category) (a : A)
    (f : ((Tree.base a).Port → C.Label) → ℂ) :
    (∑ b : (Tree.base a).Port → C.Label, (∏ k, C.d (b k) / C.D) *
      ((if b (.inr ()) = C.duality.dual (b (.inl ())) then C.D else 0) * f b)) =
      ∑ u, (C.d u ^ 2 / C.D) * f (Tree.dualPair C a u) := by
  rw [← (pairLabels C a).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single (C.duality.dual u)]
  · have he : (∏ k, C.d (Tree.dualPair C a u k) / C.D) =
        (C.d u / C.D) * (C.d (C.duality.dual u) / C.D) := by
      change (∏ k : Unit ⊕ Unit, C.d (Tree.dualPair C a u k) / C.D) = _
      rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
      rfl
    change (∏ k, C.d (Tree.dualPair C a u k) / C.D) *
      ((if C.duality.dual u = C.duality.dual u then C.D else 0) * f (Tree.dualPair C a u)) = _
    rw [he, ite_eq_left rfl, C.coherent.ribbon.dual_dim, ← mul_assoc, mul_assoc (C.d u / C.D) (C.d u / C.D) C.D,
      div_mul_cancel₀ _ C.D_ne, div_mul_eq_mul_div, sq]
  · intro v hv
    change _ * ((if v = C.duality.dual u then C.D else 0) * _) = 0
    rw [ite_eq_right hv, zero_mul, mul_zero]

namespace Gate

variable (g : Gate X X) (C : UMTC.Category) (a : A)

private theorem sum_probe_colors (f : ((Tree.base a).Port ⊕ X.Port → C.Label) → ℂ) :
    (∑ x : (g.withProbe a).Cycle → C.Label, (∏ k, C.d (x k) / C.D) *
      f (x ∘ (g.withProbe a).cycle)) =
      ∑ b : (Tree.base a).Port → C.Label, (∏ k, C.d (b k) / C.D) *
        ∑ y : g.Cycle → C.Label, (∏ k, C.d (y k) / C.D) * f (Sum.elim b (y ∘ g.cycle)) := by
  let σ := Equiv.refl (Tree.base a).Port
  let _ : Fintype (Circuit.Cycle σ) := Fintype.ofFinite _
  let w : C.Label → ℂ := fun i => C.d i / C.D
  exact (@sumCycles (Tree.base a).Port X.Port C.Label _ _ σ g.perm (g.withProbe a).perm
    _ g.instFintypeCycle (g.withProbe a).instFintypeCycle _ (g.withProbe_perm a) w f).trans
    (sumCycles_refl σ rfl w (fun b => ∑ y : g.Cycle → C.Label,
      (∏ k, C.d (y k) / C.D) * f (Sum.elim b (y ∘ g.cycle))))

/-- Eliminate one probe pair in a weighted Kirby sum. -/
theorem functional_withProbe (h : (((Tree.base a).pair X).Port → C.Label) → ℂ) :
    (g.withProbe a).functional C h =
      ∑ u, (C.d u ^ 2 / C.D) * g.functional C
        (fun x => h (Sum.elim (Tree.dualPair C a u) x) * X.probeWeight C a u x) := by
  let F := fun (b : (Tree.base a).Port → C.Label) =>
    g.functional C (fun x => h (Sum.elim b x) * X.probeWeight C a (b (.inl ())) x)
  refine (g.sum_probe_colors C a (fun x => h x *
    qtrace (((Tree.base a).pair X).color C x ≫
      (g.withProbe a).eval (fun _ => generator C)))).trans ?_
  refine Eq.trans ?_ (Tree.sum_dualPair C a F)
  refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  unfold F functional
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [g.withProbe_trace C a b (y ∘ g.cycle)]
  dsimp only
  ac_rfl

end Gate

end UMTC.Circuit
