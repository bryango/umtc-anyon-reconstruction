module

public import UMTC.Slide.Orbit
public import UMTC.Slide.Names
public import UMTC.Circuit.Cycles

/-!
# Following a strand through a parallel copy

Each original strand survives in the expanded braid. The added strands
form a second copy of the distinguished component, prior to the crossing.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A : Type} (a : A) {X : Circuit.Tree (Option A)}

/-- The strand carrying its original name in a cable. -/
def retained : (b : Option A) → (replacement a b).Port
  | none => .inr ()
  | some _ => ()

theorem retained_name (b : Option A) : (replacement a b).name (retained a b) = b := by
  cases b <;> rfl

theorem replacement_surjective (h : Function.Surjective X.name) :
    Function.Surjective (flat (replacement a) X).name := by
  intro b
  obtain ⟨p,rfl⟩ := h b
  exact ⟨flatPort (replacement a) X ⟨p,retained a (X.name p)⟩,
    (flatPort_name _ _ _ _).trans (retained_name _ _)⟩

private theorem cable_alternative (b : Option A) (u : (replacement a b).Port) :
    b = (replacement a b).name u ∨
      (b = none ∧ (replacement a b).name u = some a) := by
  cases b with
  | some _ => exact .inl rfl
  | none => cases u with
    | inl _ => exact .inr ⟨rfl,rfl⟩
    | inr _ => exact .inl rfl

theorem original_alternative (p : (flat (replacement a) X).Port) :
    X.name (original (replacement a) X p) = (flat (replacement a) X).name p ∨
      (X.name (original (replacement a) X p) = none ∧
        (flat (replacement a) X).name p = some a) := by
  obtain ⟨⟨q,i⟩,rfl⟩ := (flatPort (replacement a) X).surjective p
  rw [original, Equiv.symm_apply_apply, flatPort_name]
  exact cable_alternative a _ i

private theorem replacement_injective (b : Option A) :
    Function.Injective (replacement a b).name := by
  cases b with
  | some _ => intro _ _ _; rfl
  | none =>
    rintro (i|i) (j|j) h <;> first | rfl | cases h

private theorem same_original {p q : (flat (replacement a) X).Port}
    (ho : original (replacement a) X p = original (replacement a) X q)
    (hn : (flat (replacement a) X).name p = (flat (replacement a) X).name q) : p = q := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (flatPort (replacement a) X).surjective p
  obtain ⟨⟨j,v⟩,rfl⟩ := (flatPort (replacement a) X).surjective q
  simp only [original, Equiv.symm_apply_apply] at ho
  subst j
  rw [flatPort_name, flatPort_name] at hn
  rw [replacement_injective a _ hn]

theorem original_constant (g : Gate X X) (p q : (flat (replacement a) X).Port)
    (h : Equiv.Perm.SameCycle (cable (replacement a) g).perm p q) :
    X.name (original (replacement a) X p) = X.name (original (replacement a) X q) :=
  cycleInvariant (cable (replacement a) g).perm
    (fun u => X.name (original (replacement a) X u))
    (fun u => by rw [original_perm, g.name_perm]) p q h

/-- Before exchanging the strands, a component is specified by the pair
of its old and new names. -/
theorem same_cable (g : Gate X X) (h : Names g)
    (p q : (flat (replacement a) X).Port)
    (ho : X.name (original (replacement a) X p) = X.name (original (replacement a) X q))
    (hn : (flat (replacement a) X).name p = (flat (replacement a) X).name q) :
    Equiv.Perm.SameCycle (cable (replacement a) g).perm p q := by
  let τ := replacement a
  let σ : Equiv.Perm X.Port := g.perm
  let φ : Equiv.Perm (flat τ X).Port := (cable τ g).perm
  obtain ⟨n,he⟩ := (h.2 _ _ ho).exists_nat_pow_eq
  have hpow (m : ℕ) : original τ X ((φ ^ m) p) = (σ ^ m) (original τ X p) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      exact (original_perm τ g _).trans (congrArg σ ih)
  have hname := cycleInvariant φ (flat τ X).name (cable τ g).name_perm p ((φ ^ n) p)
    Equiv.Perm.SameCycle.rfl.pow_right
  have hq : (φ ^ n) p = q := same_original a ((hpow n).trans he) (hname.symm.trans hn)
  rw [← hq]
  exact Equiv.Perm.SameCycle.rfl.pow_right

end UMTC.Slide
