module

public import UMTC.Detection.LinkObservation
public import UMTC.Detection.LinkFilter
public import UMTC.Detection.LinkParallel
import UMTC.FiniteMoments
import Mathlib.Data.Fintype.BigOperators

/-!
# Joint moments of marked links from unmarked surgery

Place the links in parallel and use the same base probe for all occurrences
of each name, even on different links. The unnamed components of each
link retain their independent normalized Kirby colors.
-/

public section

open UMTC.Circuit
open scoped Classical

namespace UMTC.MarkedLink

variable {A : Type} [Fintype A]

private theorem parallel (l : List (MarkedLink A))
    (h : ∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) :
    ∃ t : Test (Option A), ∀ (C : UMTC.Category) (ρ : A → C.Label),
      t.partialObserve C ρ = (l.map (fun L => L.observe C ρ)).prod := by
  induction l with
  | nil => exact ⟨Test.empty, fun C ρ => Test.partialObserve_empty C ρ⟩
  | cons L l ih =>
    obtain ⟨s,hs⟩ := L.asTest (h L List.mem_cons_self)
    obtain ⟨t,ht⟩ := ih (fun M hm => h M (List.mem_cons_of_mem _ hm))
    refine ⟨s.par t, fun C ρ => ?_⟩
    rw [Test.partialObserve_par, hs, ht, List.map_cons, List.prod_cons]

/-- One unmarked braid realizes this joint moment in every category.
There are no restrictions on repeated marks or on the unnamed components. -/
theorem moment (l : List (MarkedLink A))
    (h : ∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) :
    ∃ b : FramedBraid, ∀ C : UMTC.Category,
      C.toData.braidSum b = C.D⁻¹ *
        ∑ ρ : A → C.Label, (C.weight ρ : ℂ) * (l.map (fun L => L.observe C ρ)).prod := by
  obtain ⟨t,ht⟩ := parallel l h
  obtain ⟨b,hb⟩ := t.partial_moment
  exact ⟨b, fun C => by simp only [hb, ht]⟩

/-- Moments of degree below the combined number of assignments
match all marked links simultaneously. -/
theorem match_assignment_of_short_moments {C B : UMTC.Category}
    (h : ∀ l : List (MarkedLink A),
      l.length < Fintype.card C.Label ^ Fintype.card A + Fintype.card B.Label ^ Fintype.card A →
      (∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) →
      (∑ x : A → C.Label, (C.weight x : ℂ) * (l.map (fun L => L.observe C x)).prod) =
      ∑ y : A → B.Label, (B.weight y : ℂ) * (l.map (fun L => L.observe B y)).prod)
    (ρ : A → C.Label) :
    ∃ σ : A → B.Label, ∀ L : MarkedLink A,
      (∀ k, L.link.framing k = L.braid.blackboard k) → L.observe C ρ = L.observe B σ := by
  let Family := {L : MarkedLink A // ∀ k, L.link.framing k = L.braid.blackboard k}
  have hm (l : List Family)
      (hlen : l.length < Fintype.card (A → C.Label) + Fintype.card (A → B.Label)) :
      (∑ x : A → C.Label, (C.weight x : ℂ) * (l.map (fun L => L.val.observe C x)).prod) =
      ∑ y : A → B.Label, (B.weight y : ℂ) * (l.map (fun L => L.val.observe B y)).prod := by
    rw [Fintype.card_fun, Fintype.card_fun] at hlen
    have he := h (l.map Subtype.val) (by simpa using hlen) (by
      intro L hL
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hL
      exact s.property)
    simpa only [List.map_map, Function.comp_def] using he
  obtain ⟨σ,hσ⟩ := finite_moment_match_of_length C.toData.weight B.toData.weight
    C.toData.weight_pos
    B.toData.weight_pos (fun x (L : Family) => L.val.observe C x)
      (fun y (L : Family) => L.val.observe B y) hm ρ
  exact ⟨σ, fun L hL => hσ ⟨L,hL⟩⟩

/-- All marked links are matched simultaneously at one common assignment of names. -/
theorem match_assignment_of_moments {C B : UMTC.Category}
    (h : ∀ l : List (MarkedLink A), (∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k) →
      (∑ x : A → C.Label, (C.weight x : ℂ) * (l.map (fun L => L.observe C x)).prod) =
      ∑ y : A → B.Label, (B.weight y : ℂ) * (l.map (fun L => L.observe B y)).prod)
    (ρ : A → C.Label) :
    ∃ σ : A → B.Label, ∀ L : MarkedLink A,
      (∀ k, L.link.framing k = L.braid.blackboard k) → L.observe C ρ = L.observe B σ :=
  match_assignment_of_short_moments (fun l _ => h l) ρ

/-- The ordinary unmarked Kirby sums determine a common assignment. -/
theorem match_assignment {C B : UMTC.Category} (hD : C.D = B.D)
    (h : ∀ b, C.toData.braidSum b = B.toData.braidSum b) (ρ : A → C.Label) :
    ∃ σ : A → B.Label, ∀ L : MarkedLink A,
      (∀ k, L.link.framing k = L.braid.blackboard k) → L.observe C ρ = L.observe B σ := by
  refine match_assignment_of_moments (fun l hl => ?_) ρ
  obtain ⟨b,hb⟩ := moment l hl
  have he := h b
  rw [hb, hb, hD] at he
  exact mul_left_cancel₀ (inv_ne_zero B.D_ne) he

end UMTC.MarkedLink
