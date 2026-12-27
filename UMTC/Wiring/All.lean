module

public import UMTC.Wiring.Framed
import UMTC.Surgery.Support
import UMTC.Probe.Pair

/-!
# A marked framed link for every complete contraction

For a compatible pairing the vacuum channels implement the sums over
multiplicity indices. For an incompatible pairing, select a mismatched
leg and test its two distinct labels with a single meridian. The test
has zero trace for every injective assignment, just like the contraction.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory UMTC.Circuit

namespace UMTC.Wiring

variable {A : Type} {n : ℕ}

private theorem mismatch (w : Fin n → Block.Signed A) (e : Out w ≃ In w)
    (h : ¬Compatible w e) : ∃ a b : A, a ≠ b := by
  obtain ⟨p, hp⟩ := not_forall.mp h
  let u := src w p
  let v := tgt w (e p)
  by_cases ha : u.1 = v.1
  · by_cases hb : u.2.1 = v.2.1
    · exact ⟨u.2.2, v.2.2, fun hc => hp (Prod.ext ha (Prod.ext hb hc))⟩
    · exact ⟨_, _, hb⟩
  · exact ⟨_, _, ha⟩

private theorem zero_link (a b : A) (hab : a ≠ b) :
    ∃ (L : FramedBraid) (m : Crossing.Cycle L.word → Option (A ⊕ A)),
      (∀ k, L.framing k = 0) ∧ ∀ (C : UMTC.Category) (ρ : A → C.Label),
        Function.Injective ρ → L.marked C m (Sum.elim ρ (C.duality.dual ∘ ρ)) = 0 := by
  let X : Circuit.Tree (A ⊕ A) := .pair (.leaf (.inl a)) (.leaf (.inr b))
  obtain ⟨L, m, hf, hL⟩ := (Gate.meridian X).framed
  refine ⟨L, m, hf, fun C ρ hρ => ?_⟩
  rw [hL]
  change Model.qtrace
    (Model.kirbyMap (Model.simple C (ρ a) ⊗ Model.simple C (C.duality.dual (ρ b)))) = 0
  have hdual : Function.Injective C.duality.dual :=
    Function.Involutive.injective C.coherent.ribbon.dual_dual
  rw [Model.qtrace_kirby_pair, ite_eq_right (hdual.ne (hρ.ne hab.symm))]

/-- Each complete contraction is a marked braid closure up to a nonzero
factor determined by the simple dimensions and the total dimension. -/
theorem realize_all (w : Fin n → Block.Signed A) (e : Out w ≃ In w) :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option (A ⊕ A))
        (wgt : ∀ C : UMTC.Category, (A → C.Label) → ℂ),
      (∀ k, b.framing k = 0) ∧
      (∀ C ρ, wgt C ρ ≠ 0) ∧
      (∀ {C B : UMTC.Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → wgt C ρ = wgt B σ) ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label), Function.Injective ρ →
        b.marked C m (Sum.elim ρ (C.duality.dual ∘ ρ)) =
          wgt C ρ * (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w e := by
  by_cases h : Compatible w e
  · let N : Network A := ⟨n, w, e, h⟩
    obtain ⟨b, m, hf, hb⟩ := N.realize_framed_formal
    exact ⟨b, m, N.weight, hf, N.weight_ne, fun hD hd => N.weight_eq hD hd, fun C ρ _ => hb C ρ⟩
  · obtain ⟨a, b, hab⟩ := mismatch w e h
    obtain ⟨L, m, hf, hL⟩ := zero_link a b hab
    refine ⟨L, m, fun _ _ => 1, hf, fun _ _ => one_ne_zero, fun _ _ => rfl, fun C ρ hρ => ?_⟩
    rw [hL C ρ hρ, incompatible_zero _ _ hρ _ _ h, mul_zero]

end UMTC.Wiring
