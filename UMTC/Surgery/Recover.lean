module

public import UMTC.Surgery.Moments
import UMTC.Surgery.Support
import UMTC.Presentation.Gauge
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Recovering the ribbon category

First choose an assignment containing each simple object exactly once.
The cylinder detects equality of labels, so a matching assignment is injective.
Its diagonal values recover the positive dimensions.
The other pieces now give unnormalized closed contractions in all channels.
-/

public section

namespace UMTC

open scoped Classical

variable {C B : Data}

private theorem matching_injective (hc : C.Modular) (hb : B.Modular)
    {f : C.Label → B.Label} (h : ∀ t : Piece C.Label, t.observe C id = t.observe B f) :
    Function.Injective f := by
  intro a b hab
  by_contra hne
  have hm := h (.cylinder a b)
  unfold Piece.observe at hm
  rw [Piece.cylinder_value C id hc, Piece.cylinder_value B f hb,
    ite_eq_right (show id a ≠ id b from hne), ite_eq_left hab, zero_mul] at hm
  exact (mul_ne_zero B.D_ne (Piece.bands_ne B f hb _)) hm.symm

private theorem matching_equiv (hc : C.Modular) (hb : B.Modular)
    (hD : C.D = B.D) (h : ∀ L : BandLink, C.bandSum L = B.bandSum L) :
    ∃ e : C.Label ≃ B.Label, ∀ t : Piece C.Label, t.observe C id = t.observe B e := by
  obtain ⟨f, hf⟩ := match_assignment hD h (id : C.Label → C.Label)
  obtain ⟨g, hg⟩ := match_assignment hD.symm (fun L => (h L).symm) (id : B.Label → B.Label)
  have inj := matching_injective hc hb hf
  have hcard := le_antisymm (Fintype.card_le_of_injective f inj)
    (Fintype.card_le_of_injective g (matching_injective hb hc hg))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, hcard⟩), hf⟩

private theorem matching_dim (hc : C.Modular) (hb : B.Modular)
    (hD : C.D = B.D) (e : C.Label ≃ B.Label)
    (h : ∀ t : Piece C.Label, t.observe C id = t.observe B e) (a : C.Label) :
    C.dim a = B.dim (e a) := by
  have hm := h (.cylinder a a)
  rw [Piece.cylinder_self C id hc, Piece.cylinder_self B e hb, id_eq, hD] at hm
  have he := mul_left_cancel₀ B.D_ne hm
  rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ (C.d_ne _))
    (pow_ne_zero _ (B.d_ne _))] at he
  have hs : C.d a ^ 2 = B.d (e a) ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero _ B.D_ne) he.symm
  apply (sq_eq_sq₀ (C.dim_pos a).le (B.dim_pos (e a)).le).mp
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow, Data.d] using hs

private theorem index_card (C : Data) :
    Fintype.card C.Index = ∑ t, C.mult t := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv C.channel), Fintype.card_sigma]
  rfl

/-- All closed band diagrams, together with the total dimension,
determine a common unitary identification of all fusion spaces. -/
theorem ribbonEquiv_of_bands (hc : C.Modular) (hb : B.Modular)
    (hD : C.D = B.D) (h : ∀ L : BandLink, C.bandSum L = B.bandSum L) :
    Nonempty (RibbonEquiv C B) := by
  obtain ⟨e, he⟩ := matching_equiv hc hb hD h
  have hd := matching_dim hc hb hD e he
  have hd' (a : C.Label) : C.d a = B.d (e a) := congrArg Complex.ofReal (hd a)
  have htube (a : C.Label) : C.tube a = B.tube (e a) := by
    rw [C.tube_eq hc, B.tube_eq hb, hD, hd']
  have hv (t : Piece C.Label) : t.value C id = t.value B e := by
    have hm := he t
    unfold Piece.observe at hm
    have halign : Piece.bands C id t.marks = Piece.bands B e t.marks := by
      simp only [Piece.bands, id_eq, htube]
    rw [halign] at hm
    exact mul_right_cancel₀ (Piece.bands_ne B e hb _) hm
  have hu : e C.unit = B.unit := by
    have hm := hv (.vacuum C.unit)
    rw [Piece.vacuum_value C id hc, Piece.vacuum_value B e hb, id_eq, ite_eq_left rfl] at hm
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hm
    exact C.D_ne hm
  have ht (a : C.Label) : C.twist a = B.twist (e a) := by
    have hm := hv (.twist a)
    rw [Piece.value, Piece.value, id_eq, hd'] at hm
    exact mul_left_cancel₀ (B.d_ne _) hm
  have hn : Fintype.card C.Index = Fintype.card B.Index := by
    rw [index_card, index_card]
    refine Fintype.sum_equiv (e.prodCongr (e.prodCongr e)) _ _ ?_
    rintro ⟨a, b, c⟩
    have hm := hv (.pants a b c)
    rw [Piece.pants_value C id hc, Piece.pants_value B e hb, hD] at hm
    exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ B.D_ne hm)
  apply ribbonEquiv_of_contracts C B e hu hd ht hn
  apply Wiring.sameContractions_of_networks e
  intro N
  have hm := hv (.network N)
  rw [Piece.value, Piece.value, N.close_eq, N.close_eq] at hm
  have hf : N.factor C id = N.factor B e := by
    simp only [Network.factor, id_eq, hd', htube]
  rw [hf] at hm
  exact mul_left_cancel₀ (N.factor_ne B e hb) hm

end UMTC
