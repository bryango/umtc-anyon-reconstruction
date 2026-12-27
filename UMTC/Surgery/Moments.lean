module

public import UMTC.Surgery.Cut
import UMTC.FiniteMoments
import UMTC.Presentation.Transport
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Joint observations from closed surgery links

One independent simple label is summed over for each base circle.
Cutting the bands leaves a strictly positive weight for the label
and one normalized observation for each piece attached to the base circles.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

namespace Piece

variable {A : Type} (C : Data) (ρ : A → C.Label)

theorem bands_append (l r : List A) :
    bands C ρ (l ++ r) = bands C ρ l * bands C ρ r := by
  simp [bands]

theorem cut_bands (l : List (Piece A)) :
    (l.map (value C ρ)).prod * bands C ρ (l.flatMap marks) = (l.map (observe C ρ)).prod := by
  induction l with
  | nil => simp [bands]
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, bands_append]
    rw [← ih]
    unfold observe
    ac_rfl

end Piece

namespace Data

variable {A : Type} [Fintype A] (C : Data)

def weight (ρ : A → C.Label) : ℝ :=
  ∏ a, (C.dim (ρ a) / C.total) * C.dim (ρ a)

theorem weight_pos (ρ : A → C.Label) : 0 < C.weight ρ :=
  Finset.prod_pos fun _ _ => mul_pos (div_pos (C.dim_pos _) C.total_pos) (C.dim_pos _)

theorem bandSum_moments (l : List (Piece A)) :
    C.bandSum ⟨A, inferInstance, l⟩ = C.D⁻¹ *
      ∑ ρ : A → C.Label, (C.weight ρ : ℂ) * (l.map (Piece.observe C ρ)).prod := by
  unfold bandSum
  congr 1
  refine Finset.sum_congr (by ext; simp) fun ρ _ => ?_
  rw [Piece.cut_bands]
  simp only [weight, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_div, d, D]

end Data

variable {C B : Data}

/-- The same assignment must work for all pieces, including arbitrarily large networks. -/
theorem match_assignment (hD : C.D = B.D)
    (h : ∀ L : BandLink, C.bandSum L = B.bandSum L)
    {A : Type} [Fintype A] (ρ : A → C.Label) :
    ∃ σ : A → B.Label, ∀ t : Piece A, Piece.observe C ρ t = Piece.observe B σ t := by
  refine finite_moment_match C.weight B.weight C.weight_pos B.weight_pos
    (Piece.observe C) (Piece.observe B) ?_ ρ
  intro l
  have hm := h ⟨A, inferInstance, l⟩
  rw [C.bandSum_moments l, B.bandSum_moments l, hD] at hm
  exact mul_left_cancel₀ (inv_ne_zero B.D_ne) hm

namespace RibbonEquiv

variable (E : RibbonEquiv C B) (hc : C.Modular) (hb : B.Modular)

include hc hb in
theorem tube_eq (i : C.Label) : C.tube i = B.tube (E.label i) := by
  rw [C.tube_eq hc, B.tube_eq hb, E.d_eq, E.D_eq]

include hc hb in
theorem factor_eq {A : Type} (ρ : A → C.Label) (N : Network A) :
    N.factor C ρ = N.factor B (E.label ∘ ρ) := by
  unfold Network.factor
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ => E.d_eq _)
    (Finset.prod_congr rfl fun _ _ => E.tube_eq hc hb _)

include hc hb in
theorem value_eq {A : Type} (ρ : A → C.Label) (p : Piece A) :
    p.value C ρ = p.value B (E.label ∘ ρ) := by
  cases p with
  | vacuum a =>
    rw [Piece.vacuum_value C ρ hc, Piece.vacuum_value B _ hb, E.D_eq, ← E.unit]
    simp
  | cylinder a b =>
    rw [Piece.cylinder_value C ρ hc, Piece.cylinder_value B _ hb, E.D_eq]
    simp
  | pants a b c =>
    rw [Piece.pants_value C ρ hc, Piece.pants_value B _ hb, E.D_eq, E.mult]
    rfl
  | twist a =>
    exact congrArg₂ (· * ·) (E.d_eq _) (E.twist _)
  | network N =>
    rw [Piece.value, Piece.value, N.close_eq, N.close_eq, E.factor_eq hc hb]
    exact congrArg (_ * ·) (E.contractions ρ N.size N.word N.pair)

include hc hb in
theorem observe_eq {A : Type} (ρ : A → C.Label) (p : Piece A) :
    p.observe C ρ = p.observe B (E.label ∘ ρ) := by
  unfold Piece.observe Piece.bands
  rw [E.value_eq hc hb]
  simp only [E.tube_eq hc hb, Function.comp_apply]

include E hc hb in
theorem bandSum_eq (L : BandLink) : C.bandSum L = B.bandSum L := by
  obtain ⟨A, f, l⟩ := L
  let _ := f
  rw [C.bandSum_moments l, B.bandSum_moments l, E.D_eq]
  have ht : C.total = B.total := Complex.ofReal_injective E.D_eq
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl A) E.label) _ _ fun ρ => ?_
  have ho : Piece.observe C ρ = Piece.observe B (E.label ∘ ρ) := funext (E.observe_eq hc hb ρ)
  rw [ho]
  simp only [Data.weight, E.dim, ht]
  rfl

end RibbonEquiv

end UMTC
