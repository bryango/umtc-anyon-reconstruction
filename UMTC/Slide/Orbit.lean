module

public import UMTC.Slide.Cabling
public import UMTC.Circuit.Naturality

/-!
# Components of a cabled braid

The strands of the cable above a port are indexed by the leaves of its
replacement word. A braid carries each such leaf to the same position in
the cable at the other end of the strand.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A B : Type}

section

variable (τ : A → Circuit.Tree B) {X Y : Circuit.Tree A}

/-- Identify each strand by its original port and its position in the cable. -/
def flatPort : (X : Circuit.Tree A) →
    (Σ p : X.Port, (τ (X.name p)).Port) ≃ (flat τ X).Port
  | .empty => ⟨fun u => Empty.elim u.1, fun p => Empty.elim p,
      fun u => Empty.elim u.1, fun p => Empty.elim p⟩
  | .leaf _ => ⟨fun u => u.2, fun p => ⟨(),p⟩, fun _ => rfl, fun _ => rfl⟩
  | .pair X Y =>
    (Equiv.sumSigmaDistrib (fun p : X.Port ⊕ Y.Port =>
      (τ ((X.pair Y).name p)).Port)).trans (Equiv.sumCongr (flatPort X) (flatPort Y))

theorem flatPort_name (X : Circuit.Tree A) (p : X.Port) (u : (τ (X.name p)).Port) :
    (flat τ X).name (flatPort τ X ⟨p,u⟩) = (τ (X.name p)).name u := by
  induction X with
  | empty => cases p
  | leaf => rfl
  | pair X Y ih jh =>
    cases p with
    | inl p => exact ih p u
    | inr p => exact jh p u

theorem cable_perm (g : Gate X Y) (p : X.Port) (u : (τ (X.name p)).Port) :
    (cable τ g).perm (flatPort τ X ⟨p,u⟩) =
      flatPort τ Y ⟨g.perm p, cast (congrArg (fun a => (τ a).Port) (g.name_perm p).symm) u⟩ := by
  induction g with
  | id | meridian => rfl
  | seq f g ih jh =>
    simp only [cable, Gate.perm, Equiv.trans_apply, ih, jh, cast_cast]
  | par f g ih jh =>
    cases p with
    | inl p => exact congrArg Sum.inl (ih p u)
    | inr p => exact congrArg Sum.inr (jh p u)
  | assoc => rcases p with ((i | j) | k) <;> rfl
  | unassoc => rcases p with (i | (j | k)) <;> rfl
  | left => rcases p with (i | j); · cases i
            rfl
  | right => rcases p with (i | j); · rfl
             cases j
  | unleft | unright => rfl
  | over | under => cases p <;> rfl

/-- Project an expanded port to the original strand. -/
def original (X : Circuit.Tree A) (u : (flat τ X).Port) : X.Port :=
  ((flatPort τ X).symm u).1

theorem original_perm (g : Gate X Y) (u : (flat τ X).Port) :
    original τ Y ((cable τ g).perm u) = g.perm (original τ X u) := by
  obtain ⟨⟨p,i⟩,rfl⟩ := (flatPort τ X).surjective u
  rw [cable_perm, original, original, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end

variable (a : A) {X : Circuit.Tree (Option A)}

private theorem unnamed {b : Option A} (i : (replacement a b).Port)
    (h : (replacement a b).name i = none) : b = none := by
  cases b with
  | none => rfl
  | some _ => cases h

theorem original_name (u : (flat (replacement a) X).Port)
    (h : (flat (replacement a) X).name u = none) :
    X.name (original (replacement a) X u) = none := by
  obtain ⟨⟨p,i⟩,rfl⟩ := (flatPort (replacement a) X).surjective u
  rw [original, Equiv.symm_apply_apply]
  rw [flatPort_name] at h
  exact unnamed a i h

private theorem unnamed_unique {b : Option A} (i j : (replacement a b).Port)
    (hi : (replacement a b).name i = none) (hj : (replacement a b).name j = none) :
    i = j := by
  cases unnamed a i hi
  rcases i with (i|i)
  · cases hi
  rcases j with (j|j)
  · cases hj
  rfl

theorem original_injective {u v : (flat (replacement a) X).Port}
    (hu : (flat (replacement a) X).name u = none)
    (hv : (flat (replacement a) X).name v = none)
    (h : original (replacement a) X u = original (replacement a) X v) : u = v := by
  obtain ⟨⟨p,i⟩,rfl⟩ := (flatPort (replacement a) X).surjective u
  obtain ⟨⟨q,j⟩,rfl⟩ := (flatPort (replacement a) X).surjective v
  simp only [original, Equiv.symm_apply_apply] at h
  subst q
  rw [flatPort_name] at hu hv
  rw [unnamed_unique a i j hu hv]

/-- Cabling and subsequent crossings on the marked strands preserve the
single orbit of the unnamed Kirby component. -/
theorem cable_orbit (g : Gate X X) (q : X.Port) (_hq : X.name q = none)
    (horbit : ∀ p, X.name p = none → Equiv.Perm.SameCycle g.perm q p)
    (k : Gate (flat (replacement a) X) (flat (replacement a) X))
    (hk : ∀ p, (flat (replacement a) X).name p = none → k.perm p = p)
    (r : (flat (replacement a) X).Port) (hr : (flat (replacement a) X).name r = none) :
    ∀ p, (flat (replacement a) X).name p = none →
      Equiv.Perm.SameCycle ((cable (replacement a) g).seq k).perm r p := by
  intro p hp
  let τ := replacement a
  let w := (cable τ g).seq k
  let σ : Equiv.Perm X.Port := g.perm
  let φ : Equiv.Perm (flat τ X).Port := w.perm
  have he := (horbit _ (original_name a r hr)).symm.trans
    (horbit _ (original_name a p hp))
  obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
  have hpow (m : ℕ) : (flat τ X).name ((φ ^ m) r) = none ∧
      original τ X ((φ ^ m) r) = (σ ^ m) (original τ X r) := by
    induction m with
    | zero => exact ⟨hr,rfl⟩
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      refine ⟨(w.name_perm _).trans ih.1, ?_⟩
      change original τ X (k.perm ((cable τ g).perm _)) = _
      rw [hk _ (((cable τ g).name_perm _).trans ih.1), original_perm, ih.2]
  have heq : (φ ^ n) r = p :=
    original_injective a (hpow n).1 hp ((hpow n).2.trans hn)
  rw [← heq]
  exact Equiv.Perm.SameCycle.rfl.pow_right

end UMTC.Slide
