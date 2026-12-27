module

public import UMTC.Foundation.Trees
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Module.BigOperators

/-!
# Matrix coefficients and unitary fusion moves

Resolve the identity on the target of the associator or braiding.
This recovers the full morphism from its matrix coefficients.
Pairing the expansion with another row gives orthogonality.
The corresponding calculation for the inverse gives the column relations.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Fusion.Orthogonal

variable {C : Fusion} (h : C.Orthogonal)

private theorem expand {Y : C.Carrier} {I : Type} [Fintype I]
    (v : I → (C.G ⟶ Y)) (a : I → C.Label) (u : C.G ⟶ Y) (z : I → ℂ)
    (hv : (∑ i, dagger (v i) ≫ v i) = 𝟙 _)
    (hp : ∀ i, C.P (a i) ≫ v i = v i)
    (he : ∀ i, u ≫ dagger (v i) = z i • C.P (a i)) :
    u = ∑ i, z i • v i := by
  calc
    _ = u ≫ (∑ i, dagger (v i) ≫ v i) := by rw [hv, CategoryTheory.Category.comp_id]
    _ = _ := by
      simp only [Preadditive.comp_sum, ← CategoryTheory.Category.assoc, he,
        Linear.smul_comp, hp]

private theorem change_projection {z : ℂ} {a b : C.Label} (hz : z ≠ 0 → a = b) :
    z • C.P a = z • C.P b := by
  by_cases h : z = 0
  · simp [h]
  · rw [hz h]

private theorem row_pairing {X Y : C.Carrier} {I : Type} [Fintype I]
    (e : X ≅ Y) (hd : dagger e.hom = e.inv) (u u' : C.G ⟶ X)
    (v : I → (C.G ⟶ Y)) (a : C.Label) (z z' : I → ℂ)
    (hz : ∀ i, u ≫ e.hom ≫ dagger (v i) = z i • C.P a)
    (hz' : u' ≫ e.hom = ∑ i, z' i • v i) :
    u ≫ dagger u' = (∑ i, z i * star (z' i)) • C.P a := by
  calc
    _ = (u ≫ e.hom) ≫ dagger (u' ≫ e.hom) := by
      rw [dagger_comp, hd, CategoryTheory.Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [hz']
      simp only [dagger_sum, dagger_smul, Preadditive.comp_sum, Linear.comp_smul,
        CategoryTheory.Category.assoc, hz, smul_smul, Finset.sum_smul, mul_comm (star _)]

variable {r : C.RM} {f : C.FM}

include h

/-- The braiding matrix is a complete expansion on the ordered pair of strands. -/
theorem rExpands (hr : C.REntries r) (ht : C.RSupports r) : C.RExpands r := by
  intro i
  refine expand C.V C.c _ _ h.sumV (fun j => by simp [h.PV, Tensor.delta]) ?_
  intro j
  rw [CategoryTheory.Category.assoc, hr i j]
  exact change_projection fun hn => (ht hn).2.2

private theorem inv_braid_entry (hr : C.REntries r) (i j : C.Index) :
    C.V i ≫ (β_ C.G C.G).inv ≫ dagger (C.V j) = star (r j i) • C.P (C.c j) := by
  have he := congrArg dagger (hr j i)
  rwa [dagger_comp, dagger_comp, dagger_dagger,
    Iso.dagger_hom_eq_inv_of_isUnitary _ h.unitary_braid, CategoryTheory.Category.assoc,
    dagger_smul, h.P_dagger] at he

/-- The inverse braiding has the conjugate transpose as its matrix. -/
theorem rInvExpands (hr : C.REntries r) : C.RInvExpands r := by
  intro i
  refine expand C.V C.c _ _ h.sumV (fun j => by simp [h.PV, Tensor.delta]) ?_
  intro j
  rw [CategoryTheory.Category.assoc, h.inv_braid_entry hr]

/-- Orthogonality on both sides of the braiding. -/
theorem braid_unitary (hr : C.REntries r) (ht : C.RSupports r) : Tensor.IsUnitary r := by
  have hd := Iso.dagger_hom_eq_inv_of_isUnitary _ h.unitary_braid
  constructor
  · intro i j
    apply smul_left_injective ℂ (h.P_ne (C.c i))
    exact (row_pairing (β_ C.G C.G) hd (C.V i) (C.V j) C.V (C.c i)
      (r i) (r j) (hr i) (h.rExpands hr ht j)).symm.trans (h.VV i j)
  · intro i j
    have hd' : dagger (β_ C.G C.G).inv = (β_ C.G C.G).hom := by
      rw [← hd, dagger_dagger]
    have hrow := row_pairing (β_ C.G C.G).symm hd' (C.V i) (C.V j) C.V (C.c i)
      (fun k => star (r k i)) (fun k => star (r k j)) (fun k => by
        rw [Iso.symm_hom, h.inv_braid_entry hr]
        exact change_projection fun hn => (ht (star_ne_zero.mp hn)).2.2)
      (h.rInvExpands hr j)
    have he := smul_left_injective ℂ (h.P_ne (C.c i)) (hrow.symm.trans (h.VV i j))
    simpa only [star_sum, star_mul', star_star, Tensor.delta, apply_ite star, star_one, star_zero]
      using congrArg star he

/-- Change the bracketing by expanding in all right fusion trees. -/
theorem fExpands (hf : C.FEntries f) (hs : C.FSupports f) : C.FExpands f := by
  intro i j
  rw [← Fintype.sum_prod_type']
  refine expand (fun p : C.Index × C.Index => C.R p.1 p.2) (fun p => C.c p.2) _ _
    (by rw [Fintype.sum_prod_type]; exact h.sumR) ?_ ?_
  · intro p
    simp [h.PR, Tensor.delta]
  · intro p
    rw [CategoryTheory.Category.assoc, hf i j p.1 p.2]
    exact change_projection fun hn => (hs hn).2.2.2.2.2

private theorem inv_assoc_entry (hf : C.FEntries f) (i j k l : C.Index) :
    C.R i j ≫ (α_ C.G C.G C.G).inv ≫ dagger (C.L k l) =
      star (f k l i j) • C.P (C.c l) := by
  have he := congrArg dagger (hf k l i j)
  rwa [dagger_comp, dagger_comp, dagger_dagger, dagger_associator_hom,
    CategoryTheory.Category.assoc, dagger_smul, h.P_dagger] at he

theorem fInvExpands (hf : C.FEntries f) (i j : C.Index) :
    C.R i j ≫ (α_ C.G C.G C.G).inv = ∑ k, ∑ l, star (f k l i j) • C.L k l := by
  rw [← Fintype.sum_prod_type']
  refine expand (fun p : C.Index × C.Index => C.L p.1 p.2) (fun p => C.c p.2) _ _
    (by rw [Fintype.sum_prod_type]; exact h.sumL) ?_ ?_
  · intro p
    simp [h.PL, Tensor.delta]
  · intro p
    rw [CategoryTheory.Category.assoc, h.inv_assoc_entry hf]

/-- The rows of the associator are orthonormal on composable left trees. -/
theorem assoc_rows (hf : C.FEntries f) (hs : C.FSupports f) (i j k l : C.Index) :
    (∑ p, ∑ q, f i j p q * star (f k l p q)) =
      if C.c i = C.a j then Tensor.delta i k * Tensor.delta j l else 0 := by
  have hr := row_pairing (α_ C.G C.G C.G) (dagger_associator_hom _ _ _)
    (C.L i j) (C.L k l) (fun p : C.Index × C.Index => C.R p.1 p.2) (C.c j)
    (fun p => f i j p.1 p.2) (fun p => f k l p.1 p.2) (fun p => hf i j p.1 p.2)
    (by rw [Fintype.sum_prod_type]; exact h.fExpands hf hs k l)
  rw [Fintype.sum_prod_type] at hr
  exact smul_left_injective ℂ (h.P_ne (C.c j)) (hr.symm.trans (h.LL i j k l))

/-- The columns of the associator are orthonormal on composable right trees. -/
theorem assoc_cols (hf : C.FEntries f) (hs : C.FSupports f) (i j k l : C.Index) :
    (∑ p, ∑ q, f p q i j * star (f p q k l)) =
      if C.c i = C.b j then Tensor.delta i k * Tensor.delta j l else 0 := by
  have hr := row_pairing (α_ C.G C.G C.G).symm (dagger_associator_inv _ _ _)
    (C.R i j) (C.R k l) (fun p : C.Index × C.Index => C.L p.1 p.2) (C.c j)
    (fun p => star (f p.1 p.2 i j)) (fun p => star (f p.1 p.2 k l)) (fun p => by
      rw [Iso.symm_hom, h.inv_assoc_entry hf]
      exact change_projection fun hn => (hs (star_ne_zero.mp hn)).2.2.2.2.2)
    (by rw [Fintype.sum_prod_type]; exact h.fInvExpands hf k l)
  rw [Fintype.sum_prod_type] at hr
  have he := smul_left_injective ℂ (h.P_ne (C.c j)) (hr.symm.trans (h.RR i j k l))
  simpa only [star_sum, star_mul', star_star, Tensor.delta, apply_ite star, star_one, star_zero]
    using congrArg star he

end UMTC.Foundation.Fusion.Orthogonal
