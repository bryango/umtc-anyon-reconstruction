module

public import UMTC.Foundation.Basic
import UMTC.Foundation.Trees
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.BigOperators

/-!
# The two hexagons in fusion bases

Naturality moves a crossing of a strand and a pair past the inner splitting.
The two paths of the categorical hexagon then act by sequences of elementary
moves on the fusion trees. Closing with the adjoint of one target tree
selects the desired matrix entry.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Fusion.Orthogonal

variable {C : Fusion} (h : C.Orthogonal) {f : C.FM} {r : C.RM}
    (hf : C.FExpands f) (hs : C.FSupports f)
    (B : C.G ⊗ C.G ⟶ C.G ⊗ C.G)
    (T : C.G ⊗ (C.G ⊗ C.G) ⟶ (C.G ⊗ C.G) ⊗ C.G)
    (hr : ∀ i, C.V i ≫ B = ∑ j, r i j • C.V j)
    (hrs : C.RSupports r)
    (hn : ∀ p, C.G ◁ C.V p ≫ T = B ≫ C.V p ▷ C.G)

include hr in
private theorem first_crossing (i j : C.Index) :
    C.L i j ≫ B ▷ C.G = ∑ v, r i v • C.L v j := by
  rw [L, CategoryTheory.Category.assoc, ← comp_whiskerRight, hr, sum_whiskerRight]
  simp only [L, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum, Linear.comp_smul]

include hr in
private theorem last_crossing (i j : C.Index) :
    C.R i j ≫ C.G ◁ B = ∑ v, r i v • C.R v j := by
  rw [R, CategoryTheory.Category.assoc, ← whiskerLeft_comp, hr, whiskerLeft_sum]
  simp only [R, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Linear.comp_smul]

include hr hn in
private theorem pair_crossing (p q : C.Index) :
    C.R p q ≫ T = ∑ u, r q u • C.L p u := by
  rw [R, CategoryTheory.Category.assoc, hn, ← CategoryTheory.Category.assoc, hr]
  simp only [L, Preadditive.sum_comp, Linear.smul_comp]

include h in
private theorem read_row (g : C.Index → ℂ) (j k l : C.Index) (hk : C.c k = C.b l) :
    (∑ i, g i • C.R i j) ≫ dagger (C.R k l) =
      if j = l then g k • C.P (C.c l) else 0 := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single k]
  · by_cases hj : j = l
    · subst j
      simp [Linear.smul_comp, h.RR, hk, Tensor.delta]
    · simp [Linear.smul_comp, h.RR, Tensor.delta, hj]
  · intro i _ hi
    simp [Linear.smul_comp, h.RR, Tensor.delta, hi]
  · simp

include h hf in
private theorem read_associator (p u k l : C.Index) (hk : C.c k = C.b l) :
    (C.L p u ≫ (α_ C.G C.G C.G).hom) ≫ dagger (C.R k l) =
      f p u k l • C.P (C.c l) := by
  rw [hf, Finset.sum_comm, Preadditive.sum_comp]
  simp only [h.read_row _ _ _ _ hk, Fintype.sum_ite_eq']

include h hf hr hn in
private theorem long_path (i j k l : C.Index) (hk : C.c k = C.b l) :
    C.L i j ≫ ((α_ C.G C.G C.G).hom ≫ T ≫ (α_ C.G C.G C.G).hom) ≫ dagger (C.R k l) =
      (∑ p, ∑ q, ∑ u, f i j p q * r q u * f p u k l) • C.P (C.c l) := by
  simp only [← CategoryTheory.Category.assoc, hf i j, Preadditive.sum_comp, Linear.smul_comp,
    pair_crossing B T hr hn, h.read_associator hf _ _ _ _ hk, Finset.smul_sum,
    Finset.sum_smul, mul_smul]

include h hr in
private theorem read_last (i j k l : C.Index) (hk : C.c k = C.b l) :
    (C.R i j ≫ C.G ◁ B) ≫ dagger (C.R k l) =
      if j = l then r i k • C.P (C.c l) else 0 := by
  rw [last_crossing B hr, h.read_row _ _ _ _ hk]

include h hf hr in
private theorem short_path (i j k l : C.Index) (hk : C.c k = C.b l) :
    C.L i j ≫ (B ▷ C.G ≫ (α_ C.G C.G C.G).hom ≫ C.G ◁ B) ≫ dagger (C.R k l) =
      (∑ v, ∑ w, r i v * f v j w l * r w k) • C.P (C.c l) := by
  simp only [← CategoryTheory.Category.assoc, first_crossing B hr, Preadditive.sum_comp,
    Linear.smul_comp, hf _ _, h.read_last B hr _ _ _ _ hk, Finset.smul_sum,
    Finset.sum_smul, mul_smul,
    smul_ite, smul_zero, Fintype.sum_ite_eq']

include h hf hs hr hrs hn in
private theorem hexagon_of_crossings
    (hh : (α_ C.G C.G C.G).hom ≫ T ≫ (α_ C.G C.G C.G).hom =
      B ▷ C.G ≫ (α_ C.G C.G C.G).hom ≫ C.G ◁ B) (i j k l : C.Index) :
    (∑ p, ∑ q, ∑ u, f i j p q * r q u * f p u k l) =
      ∑ v, ∑ w, r i v * f v j w l * r w k := by
  by_cases hk : C.c k = C.b l
  · apply smul_left_injective ℂ (h.P_ne (C.c l))
    dsimp only
    rw [← h.long_path hf B T hr hn i j k l hk, hh, h.short_path hf B hr i j k l hk]
  · have hf₀ (p u) : f p u k l = 0 := by_contra fun hn => hk (hs hn).2.1
    have hr₀ (v w) : r i v * f v j w l * r w k = 0 := by
      by_contra he
      have h₁ := (hs (right_ne_zero_of_mul (left_ne_zero_of_mul he))).2.1
      have h₂ := (hrs (right_ne_zero_of_mul he)).2.2
      exact hk (h₂.symm.trans h₁)
    simp [hf₀, hr₀]

include h hf hs in
/-- Move the first strand over the other two. -/
theorem hexagon (hb : C.RExpands r) (hrs : C.RSupports r) (i j k l : C.Index) :
    (∑ p, ∑ q, ∑ u, f i j p q * r q u * f p u k l) =
      ∑ v, ∑ w, r i v * f v j w l * r w k :=
  h.hexagon_of_crossings hf hs (β_ C.G C.G).hom (β_ C.G (C.G ⊗ C.G)).hom hb hrs
    (fun p => braiding_naturality_right C.G (C.V p)) (hexagon_forward C.G C.G C.G) i j k l

include h hf hs in
/-- Move the first strand under the other two. -/
theorem hexagon_inv (hb : C.RInvExpands r) (hrs : C.RSupports r) (i j k l : C.Index) :
    (∑ p, ∑ q, ∑ u, f i j p q * star (r u q) * f p u k l) =
      ∑ v, ∑ w, star (r v i) * f v j w l * star (r k w) := by
  have hs' : C.RSupports (fun i j => star (r j i)) := by
    intro i j he
    obtain ⟨ha, hb, hc⟩ := hrs (show r j i ≠ 0 by simpa using he)
    exact ⟨hb.symm, ha.symm, hc.symm⟩
  exact h.hexagon_of_crossings hf hs (β_ C.G C.G).inv (β_ (C.G ⊗ C.G) C.G).inv hb hs'
    (fun p => braiding_inv_naturality_right C.G (C.V p))
    (hexagon_reverse_inv C.G C.G C.G) i j k l

end UMTC.Foundation.Fusion.Orthogonal
