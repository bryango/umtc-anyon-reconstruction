module

public import UMTC.Detection.LinkMoments
public import UMTC.Detection.LinkCompile
public import UMTC.Detection.LinkClear
public import UMTC.Detection.Recover
import UMTC.Wiring.Empty

/-!
# A common assignment from the marked geometric link moments

A test opens into an ordinary link with all its meridians unmarked.
The new meridian cycles and their input strands contribute no extra
probe factors. The observed family on actual geometric links therefore
contains every test needed to identify the simple colors.
-/

public section

open UMTC.Circuit
open scoped Classical

namespace UMTC

/-- Each test is the observation of one blackboard-framed geometric link.
This representation is independent of the category and of the colors. -/
theorem Circuit.Test.asLink {A : Type} (t : Test A) :
    ∃ L : MarkedLink A, (∀ k, L.link.framing k = L.braid.blackboard k) ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label), L.observe C ρ = t.observe C ρ := by
  rcases isEmpty_or_nonempty A with he | hn
  · obtain ⟨b,m,hb,h⟩ := t.gate.framed_empty
    let L : MarkedLink A := ⟨b,m⟩
    refine ⟨L, fun k => ?_, fun C ρ => ?_⟩
    · change b.link.framing k = b.blackboard k
      erw [b.link_framing, hb, add_zero]
    · let _ : IsEmpty t.tree.Port := ⟨fun p => he.false (t.tree.name p)⟩
      let _ : IsEmpty t.gate.Cycle := ⟨fun c => isEmptyElim c.out⟩
      have hm (k : L.link.Component) : L.mark k = none := by
        cases L.mark k with
        | none => rfl
        | some a => exact isEmptyElim a
      have hc : L.cycleFactor C ρ = 1 := Finset.prod_eq_one fun k _ => by
        rw [hm, MarkedLink.namedWeight]
      have hs : L.strandFactor C ρ = 1 := Finset.prod_eq_one fun i _ => by
        erw [hm, MarkedLink.testWeight]
      rw [MarkedLink.observe, hc, hs, one_mul, one_mul, L.value_eq,
        Test.observe, Test.cycleWeight, Test.probeWeight, Fintype.prod_empty,
        Fintype.prod_empty, one_mul, one_mul]
      exact h C ρ
  · obtain ⟨Y,u,m,hu,hm⟩ := t.gate.clear_augmented t.gate.named
    obtain ⟨L,hL,h⟩ := hu.compile_augmented m
    exact ⟨L,hL,fun C ρ => (h C ρ).trans ((hm C ρ).trans (t.augmented_named C ρ))⟩

namespace MarkedLink

variable {C B : Category}

/-- Pointwise agreement of observed links implies agreement of every test. -/
theorem matching_of_observe {σ : C.Label → B.Label} (hD : C.D = B.D)
    (h : ∀ L : MarkedLink C.Label, (∀ k, L.link.framing k = L.braid.blackboard k) →
      L.observe C id = L.observe B σ) : Test.Matching C B σ := by
  refine ⟨hD, fun t => ?_⟩
  obtain ⟨L,hL,ht⟩ := t.asLink
  exact (ht C id).symm.trans ((h L hL).trans (ht B σ))

/-- The moment bound uses all assignments of the first label set in either category. -/
theorem matching_of_short_moments (hD : C.D = B.D)
    (h : ∀ l : List (MarkedLink C.Label),
      l.length < Fintype.card C.Label ^ Fintype.card C.Label +
        Fintype.card B.Label ^ Fintype.card C.Label →
      (∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) →
      (∑ x : C.Label → C.Label, (C.weight x : ℂ) * (l.map (fun L => L.observe C x)).prod) =
      ∑ y : C.Label → B.Label, (B.weight y : ℂ) * (l.map (fun L => L.observe B y)).prod) :
    ∃ e : C.Label ≃ B.Label, Test.Matching C B e := by
  obtain ⟨σ,hσ⟩ := match_assignment_of_short_moments h id
  have hm := matching_of_observe hD hσ
  exact ⟨Equiv.ofBijective σ hm.bijective, hm⟩

/-- Equal geometric joint moments give one common bijection of colors. -/
theorem matching_of_moments (hD : C.D = B.D)
    (h : ∀ l : List (MarkedLink C.Label), (∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) →
      (∑ x : C.Label → C.Label, (C.weight x : ℂ) * (l.map (fun L => L.observe C x)).prod) =
      ∑ y : C.Label → B.Label, (B.weight y : ℂ) * (l.map (fun L => L.observe B y)).prod) :
    ∃ e : C.Label ≃ B.Label, Test.Matching C B e :=
  matching_of_short_moments hD (fun l _ => h l)

/-- Reconstruction of the simple labels using only joint moments of marked links. -/
theorem matching_of_braidSum (hD : C.D = B.D)
    (h : ∀ b, C.toData.braidSum b = B.toData.braidSum b) :
    ∃ e : C.Label ≃ B.Label, Test.Matching C B e := by
  obtain ⟨σ,hσ⟩ := match_assignment hD h (id : C.Label → C.Label)
  have hm := matching_of_observe hD hσ
  exact ⟨Equiv.ofBijective σ hm.bijective, hm⟩

end MarkedLink

end UMTC
