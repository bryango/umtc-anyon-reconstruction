module

public import UMTC.Slide.PropagateNaturality
import UMTC.Circuit.Cycles

/-!
# Transporting an idempotent around a closed component

At a marked strand one may insert a second copy of the idempotent.
Moving it once through the braid and around the closure marks the next
strand in its cycle. A closing coupon need only commute with insertions
away from the initial port.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model UMTC.Circuit
open scoped Classical

namespace UMTC.Slide

variable {C : UMTC.Category} {A : Type} (S : A → Obj C) (b : A) (e : S b ⟶ S b)
  {X : Circuit.Tree A} (g : Gate X X) (q : X.Port) (he : e ≫ e = e)
  (Q : X.obj S ⟶ X.obj S)
  (hQ : ∀ p, X.name p = b → p ≠ q → ins S b e p ≫ Q = Q ≫ ins S b e p)

private def close (P : X.Port → Prop) : ℂ :=
  qtrace (selected S b e X P ≫ g.eval S ≫ Q)

private theorem close_congr (P R : X.Port → Prop) (h : ∀ p, X.name p = b → (P p ↔ R p)) :
    close S b e g Q P = close S b e g Q R := by
  rw [close, selected_congr S b e X P R h, close]

include he hQ in
private theorem step (p : X.Port) (hn : X.name (g.perm p) = b)
    (P : X.Port → Prop) (hq : P q) (hp : P p) :
    close S b e g Q P = close S b e g Q (fun i => i = g.perm p ∨ P i) := by
  by_cases h : g.perm p = q
  · subst q
    apply close_congr
    exact fun i _ => ⟨Or.inr, fun h => h.elim (fun hi => hi.symm ▸ hq) id⟩
  have duplicate : selected S b e X P ≫ ins S b e p = selected S b e X P := by
    rw [ins, selected_comp S b e he]
    apply selected_congr
    exact fun i _ => ⟨fun h => h.elim id (fun hi => hi.symm ▸ hp), Or.inl⟩
  unfold close
  conv_lhs => rw [← duplicate]
  rw [CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc (ins S b e p),
    ins_eval, CategoryTheory.Category.assoc, hQ _ hn h, ← CategoryTheory.Category.assoc _ Q,
    ← CategoryTheory.Category.assoc, qtrace_cyclic, ← CategoryTheory.Category.assoc, ins,
    selected_comp S b e he]

include he hQ in
private theorem along (p : X.Port) (hq : X.name q = b) (h : Equiv.Perm.SameCycle g.perm q p)
    (P : X.Port → Prop) (hp : P q) :
    close S b e g Q P = close S b e g Q (fun i => i = p ∨ P i) := by
  have hn := (cycleInvariant g.perm X.name g.name_perm q p h).symm.trans hq
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n generalizing P with
  | zero =>
    change _ = close S b e g Q (fun i => i = q ∨ P i)
    exact close_congr S b e g Q _ _ fun i _ =>
      ⟨Or.inr, fun h => h.elim (fun hi => hi.symm ▸ hp) id⟩
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply] at hn ⊢
    have hprev := (g.name_perm _).symm.trans hn
    let r := ((g.perm : Equiv.Perm X.Port) ^ n) q
    calc
      _ = close S b e g Q (fun i => i = r ∨ P i) := ih _ hp hprev
      _ = close S b e g Q (fun i => i = g.perm r ∨ i = r ∨ P i) :=
        step S b e g q he Q hQ _ hn _ (.inr hp) (.inl rfl)
      _ = close S b e g Q (fun i => i = r ∨ i = g.perm r ∨ P i) :=
        close_congr S b e g Q _ _ fun _ _ => or_left_comm
      _ = _ := (ih _ (.inr hp) hprev).symm

/-- A single insertion has the same closed value as applying the idempotent
on every strand of the chosen component. -/
theorem propagate (S : A → Obj C) (b : A) (e : S b ⟶ S b) {X : Circuit.Tree A}
    (g : Gate X X) (q : X.Port) (hq : X.name q = b)
    (horbit : ∀ p, X.name p = b → Equiv.Perm.SameCycle g.perm q p) (he : e ≫ e = e)
    (Q : X.obj S ⟶ X.obj S)
    (hQ : ∀ p, X.name p = b → p ≠ q → ins S b e p ≫ Q = Q ≫ ins S b e p) :
    qtrace (ins S b e q ≫ g.eval S ≫ Q) = qtrace (tensorAll S b e X ≫ g.eval S ≫ Q) := by
  have grow (t : Finset X.Port) :
      close S b e g Q (fun i => i = q) = close S b e g Q (fun i => i ∈ t ∨ i = q) := by
    induction t using Finset.induction_on with
    | empty =>
      exact close_congr S b e g Q _ _ fun _ _ => by simp
    | @insert p t _ ih =>
      refine ih.trans ?_
      by_cases hp : X.name p = b
      · refine (along S b e g q he Q hQ p hq (horbit p hp) (fun i => i ∈ t ∨ i = q)
          (.inr rfl)).trans ?_
        exact close_congr S b e g Q _ _ fun _ _ => by simp [or_assoc]
      · apply close_congr
        intro i hi
        have hn : i ≠ p := fun e => hp (e ▸ hi)
        simp [hn]
  refine (grow Finset.univ).trans ?_
  exact close_congr S b e g Q _ (fun _ => True) fun _ _ => by simp

end UMTC.Slide
