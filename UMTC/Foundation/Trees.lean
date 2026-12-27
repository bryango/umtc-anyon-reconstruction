module

public import UMTC.Foundation.Basic

/-!
# Orthogonal resolutions by three-strand fusion trees

Choose the intermediate simple in either order.
A pair of fusion vertices gives zero unless the intermediate labels match.
The remaining trees are orthogonal partial isometries resolving the identity.
-/

public section

open CategoryTheory MonoidalCategory MonoidalPreadditive TauCeti
open scoped Classical

namespace UMTC.Foundation.Fusion.Orthogonal

variable {C : Fusion} (h : C.Orthogonal)

include h in
@[reassoc] theorem PL (a : C.Label) (i j : C.Index) :
    C.P a ≫ C.L i j = Tensor.delta a (C.c j) • C.L i j := by
  rw [L, ← CategoryTheory.Category.assoc, h.PV, Linear.smul_comp]

include h in
@[reassoc] theorem PR (a : C.Label) (i j : C.Index) :
    C.P a ≫ C.R i j = Tensor.delta a (C.c j) • C.R i j := by
  rw [R, ← CategoryTheory.Category.assoc, h.PV, Linear.smul_comp]

include h in
theorem L_valid (i j : C.Index) (hne : C.L i j ≠ 0) : C.c i = C.a j := by
  by_contra he
  apply hne
  have hs : C.P (C.c i) ≫ C.V i = C.V i := by simp [h.PV, Tensor.delta]
  unfold L
  rw [← hs, comp_whiskerRight, ← CategoryTheory.Category.assoc, h.VP₁]
  simp [Tensor.delta, Ne.symm he]

include h in
theorem R_valid (i j : C.Index) (hne : C.R i j ≠ 0) : C.c i = C.b j := by
  by_contra he
  apply hne
  have hs : C.P (C.c i) ≫ C.V i = C.V i := by simp [h.PV, Tensor.delta]
  unfold R
  rw [← hs, whiskerLeft_comp, ← CategoryTheory.Category.assoc, h.VP₂]
  simp [Tensor.delta, Ne.symm he]

include h in
theorem LL (i j k l : C.Index) :
    C.L i j ≫ dagger (C.L k l) =
      (if C.c i = C.a j then Tensor.delta i k * Tensor.delta j l else 0) • C.P (C.c j) := by
  rw [L, L, dagger_comp, dagger_whiskerRight, CategoryTheory.Category.assoc,
    ← CategoryTheory.Category.assoc (C.V i ▷ C.G), ← comp_whiskerRight, h.VV,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    ← CategoryTheory.Category.assoc, h.VP₁, Linear.smul_comp, h.VV]
  by_cases he : C.c i = C.a j
  · simp [Tensor.delta, he]
  · simp [Tensor.delta, he, Ne.symm he]

include h in
theorem RR (i j k l : C.Index) :
    C.R i j ≫ dagger (C.R k l) =
      (if C.c i = C.b j then Tensor.delta i k * Tensor.delta j l else 0) • C.P (C.c j) := by
  rw [R, R, dagger_comp, dagger_whiskerLeft, CategoryTheory.Category.assoc,
    ← CategoryTheory.Category.assoc (C.G ◁ C.V i), ← whiskerLeft_comp, h.VV,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    ← CategoryTheory.Category.assoc, h.VP₂, Linear.smul_comp, h.VV]
  by_cases he : C.c i = C.b j
  · simp [Tensor.delta, he]
  · simp [Tensor.delta, he, Ne.symm he]

include h in
theorem sumL : (∑ i, ∑ j, dagger (C.L i j) ≫ C.L i j) = 𝟙 _ := by
  simp only [L, dagger_comp, dagger_whiskerRight, CategoryTheory.Category.assoc]
  simp only [← CategoryTheory.Category.assoc (dagger (C.V _)) (C.V _),
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, h.sumV, CategoryTheory.Category.id_comp, ← comp_whiskerRight,
    ← sum_whiskerRight, id_whiskerRight]

include h in
theorem sumR : (∑ i, ∑ j, dagger (C.R i j) ≫ C.R i j) = 𝟙 _ := by
  simp only [R, dagger_comp, dagger_whiskerLeft, CategoryTheory.Category.assoc]
  simp only [← CategoryTheory.Category.assoc (dagger (C.V _)) (C.V _),
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, h.sumV, CategoryTheory.Category.id_comp, ← whiskerLeft_comp,
    ← whiskerLeft_sum, whiskerLeft_id]

end UMTC.Foundation.Fusion.Orthogonal
