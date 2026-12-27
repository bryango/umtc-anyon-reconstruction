module

public import UMTC.Foundation.Basic
import UMTC.Foundation.Trees
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Numerical pentagon from the categorical pentagon

Expand the five changes of fusion tree on four copies of the generator.
The projection onto a fixed right-associated tree then reads off the two
coefficients of the categorical pentagon.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalPreadditive MonoidalLinear TauCeti
open scoped Classical

namespace UMTC.Foundation.Fusion

variable (C : Fusion)

namespace Four

/-- The successive bracketings along the path with three moves. -/
private def first (i j k : C.Index) :=
  C.V k ≫ C.L i j ▷ C.G

private def second (i j k : C.Index) :=
  C.V k ≫ C.R i j ▷ C.G

private def third (i j k : C.Index) :=
  C.V k ≫ C.G ◁ C.L i j

private def last (i j k : C.Index) :=
  C.V k ≫ C.G ◁ C.R i j

/-- The intermediate bracketing on the path with two moves. -/
private def pairs (i j k : C.Index) :=
  C.V k ≫ (C.V i ⊗ₘ C.V j)

variable (f : C.FM)
  (hf : ∀ i j, C.L i j ≫ (α_ C.G C.G C.G).hom = ∑ k, ∑ l, f i j k l • C.R k l)

include hf in
private theorem move₁ (i j k : C.Index) :
    first C i j k ≫ (α_ C.G C.G C.G).hom ▷ C.G =
      ∑ p, ∑ q, f i j p q • second C p q k := by
  rw [first, Category.assoc, ← comp_whiskerRight, hf]
  simp only [sum_whiskerRight, smul_whiskerRight, Preadditive.comp_sum, Linear.comp_smul, second]

include hf in
private theorem move₂ (p q k : C.Index) :
    second C p q k ≫ (α_ C.G (C.G ⊗ C.G) C.G).hom =
      ∑ v, ∑ t, f q k v t • third C p v t := by
  have he : second C p q k = C.L q k ≫ (C.G ◁ C.V p) ▷ C.G := by
    rw [second, R, comp_whiskerRight, L, Category.assoc]
  rw [he, Category.assoc, associator_naturality_middle, ← Category.assoc, hf]
  simp only [Preadditive.sum_comp, Linear.smul_comp, third, L, R, whiskerLeft_comp, Category.assoc]

include hf in
private theorem move₃ (p v t : C.Index) :
    third C p v t ≫ C.G ◁ (α_ C.G C.G C.G).hom =
      ∑ r, ∑ s, f p v r s • last C r s t := by
  rw [third, Category.assoc, ← whiskerLeft_comp, hf]
  simp only [whiskerLeft_sum, whiskerLeft_smul, Preadditive.comp_sum, Linear.comp_smul, last]

include hf in
private theorem short₁ (i j k : C.Index) :
    first C i j k ≫ (α_ (C.G ⊗ C.G) C.G C.G).hom =
      ∑ r, ∑ u, f j k r u • pairs C i r u := by
  have he : first C i j k = C.L j k ≫ C.V i ▷ C.G ▷ C.G := by
    rw [first, L, comp_whiskerRight, L, Category.assoc]
  rw [he, Category.assoc, associator_naturality_left, ← Category.assoc, hf]
  simp only [Preadditive.sum_comp, Linear.smul_comp, pairs, R, Category.assoc, tensorHom_def']

include hf in
private theorem short₂ (i r u : C.Index) :
    pairs C i r u ≫ (α_ C.G C.G (C.G ⊗ C.G)).hom =
      ∑ s, ∑ t, f i u s t • last C r s t := by
  have he : pairs C i r u = C.L i u ≫ (C.G ⊗ C.G) ◁ C.V r := by
    rw [pairs, tensorHom_def, L, Category.assoc]
  rw [he, Category.assoc, associator_naturality_right, ← Category.assoc, hf]
  simp only [Preadditive.sum_comp, Linear.smul_comp, last, R, whiskerLeft_comp, Category.assoc]

variable (h : C.Orthogonal)

include h in
private theorem project (r s t : C.Index) (hrs : C.c r = C.b s) (hst : C.c s = C.b t)
    (i j k : C.Index) :
    last C i j k ≫ dagger (last C r s t) =
      if i = r then if j = s then if k = t then C.P (C.c t) else 0 else 0 else 0 := by
  rw [last, last, dagger_comp, dagger_whiskerLeft, Category.assoc,
    ← Category.assoc (C.G ◁ C.R i j), ← whiskerLeft_comp, h.RR,
    whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    ← Category.assoc, h.VP₂, Linear.smul_comp, h.VV]
  by_cases hi : i = r
  · subst i
    by_cases hj : j = s
    · subst j
      by_cases hk : k = t
      · subst k
        simp [Tensor.delta, hrs, hst]
      · simp [Tensor.delta, hk]
    · simp [Tensor.delta, hj]
  · simp [Tensor.delta, hi]

include hf h in
private theorem long_path (i j k r s t : C.Index) (hrs : C.c r = C.b s) (hst : C.c s = C.b t) :
    (first C i j k ≫ ((α_ C.G C.G C.G).hom ▷ C.G ≫
      (α_ C.G (C.G ⊗ C.G) C.G).hom ≫ C.G ◁ (α_ C.G C.G C.G).hom)) ≫
        dagger (last C r s t) =
    (∑ p, ∑ q, ∑ v, f i j p q * f q k v t * f p v r s) • C.P (C.c t) := by
  simp only [← Category.assoc, move₁ C f hf, Preadditive.sum_comp, Linear.smul_comp, move₂ C f hf,
    move₃ C f hf, project C h r s t hrs hst, smul_ite, smul_zero,
    ← Finset.ite_sum_zero, Finset.smul_sum, Fintype.sum_ite_eq', Finset.sum_smul, mul_smul]

include hf h in
private theorem short_path (i j k r s t : C.Index) (hrs : C.c r = C.b s) (hst : C.c s = C.b t) :
    (first C i j k ≫ ((α_ (C.G ⊗ C.G) C.G C.G).hom ≫ (α_ C.G C.G (C.G ⊗ C.G)).hom)) ≫
        dagger (last C r s t) =
    (∑ u, f j k r u * f i u s t) • C.P (C.c t) := by
  simp only [← Category.assoc, short₁ C f hf, Preadditive.sum_comp, Linear.smul_comp, short₂ C f hf,
    project C h r s t hrs hst, smul_ite, smul_zero,
    ← Finset.ite_sum_zero, Finset.smul_sum, Fintype.sum_ite_eq', Finset.sum_smul, mul_smul]

end Four

/-- Restrict the categorical pentagon to two specified four-strand fusion trees. -/
theorem pentagon (h : C.Orthogonal) (f : C.FM) (hf : C.FExpands f) (hs : C.FSupports f)
    (i j k r s t : C.Index) :
    (∑ u, f j k r u * f i u s t) = ∑ p, ∑ q, ∑ v, f i j p q * f q k v t * f p v r s := by
  by_cases hv : C.c r = C.b s ∧ C.c s = C.b t
  · apply smul_left_injective ℂ (h.P_ne (C.c t))
    dsimp only
    rw [← Four.short_path C f hf h i j k r s t hv.1 hv.2,
      ← Four.long_path C f hf h i j k r s t hv.1 hv.2, MonoidalCategory.pentagon]
  · refine Eq.trans (Finset.sum_eq_zero fun u _ => ?_) (Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun v _ => ?_).symm
    · by_contra hn
      have ha := hs (left_ne_zero_of_mul hn)
      have hb := hs (right_ne_zero_of_mul hn)
      exact hv ⟨ha.2.1.trans hb.2.2.2.2.1, hb.2.1⟩
    · by_contra hn
      have ha := hs (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
      have hb := hs (right_ne_zero_of_mul hn)
      exact hv ⟨hb.2.1, hb.2.2.2.2.2.symm.trans ha.2.1⟩

end UMTC.Foundation.Fusion
