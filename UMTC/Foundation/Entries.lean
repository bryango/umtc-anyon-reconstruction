module

public import UMTC.Foundation.Trees

/-!
# Matrix coefficients of associativity and braiding

An entry is a map between two simple summands of the generator, hence is
a scalar on a single summand. Naturality moves each external projection
through a change of tree or a crossing and determines the allowed labels.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Fusion.Orthogonal

variable {C : Fusion} (h : C.Orthogonal)

include h in
theorem LP₁ (i j : C.Index) (a : C.Label) :
    C.L i j ≫ C.P a ▷ C.G ▷ C.G = Tensor.delta (C.a i) a • C.L i j := by
  rw [L, CategoryTheory.Category.assoc, ← comp_whiskerRight, h.VP₁,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

include h in
theorem LP₂ (i j : C.Index) (a : C.Label) :
    C.L i j ≫ (C.G ◁ C.P a) ▷ C.G = Tensor.delta (C.b i) a • C.L i j := by
  rw [L, CategoryTheory.Category.assoc, ← comp_whiskerRight, h.VP₂,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

include h in
theorem LP₃ (i j : C.Index) (a : C.Label) :
    C.L i j ≫ (C.G ⊗ C.G) ◁ C.P a = Tensor.delta (C.b j) a • C.L i j := by
  rw [L, CategoryTheory.Category.assoc, ← whisker_exchange, ← CategoryTheory.Category.assoc,
    h.VP₂, Linear.smul_comp]

include h in
theorem RP₁ (i j : C.Index) (a : C.Label) :
    C.R i j ≫ C.P a ▷ (C.G ⊗ C.G) = Tensor.delta (C.a j) a • C.R i j := by
  rw [R, CategoryTheory.Category.assoc, whisker_exchange, ← CategoryTheory.Category.assoc,
    h.VP₁, Linear.smul_comp]

include h in
theorem RP₂ (i j : C.Index) (a : C.Label) :
    C.R i j ≫ C.G ◁ (C.P a ▷ C.G) = Tensor.delta (C.a i) a • C.R i j := by
  rw [R, CategoryTheory.Category.assoc, ← whiskerLeft_comp, h.VP₁,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

include h in
theorem RP₃ (i j : C.Index) (a : C.Label) :
    C.R i j ≫ C.G ◁ C.G ◁ C.P a = Tensor.delta (C.b i) a • C.R i j := by
  rw [R, CategoryTheory.Category.assoc, ← whiskerLeft_comp, h.VP₂,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

private theorem matching {X Y : C.Carrier} {u : C.G ⟶ X} {v : C.G ⟶ Y} {m : X ⟶ Y}
    {x y : C.Label} {p : X ⟶ X} {q : Y ⟶ Y}
    (hn : u ≫ m ≫ dagger v ≠ 0)
    (e : p ≫ m = m ≫ q)
    (hp : u ≫ p = Tensor.delta x x • u)
    (hq : v ≫ q = Tensor.delta y x • v)
    (hs : dagger q = q) : x = y := by
  by_contra hne
  simp only [Tensor.delta, ite_true, one_smul] at hp
  rw [Tensor.delta, ite_eq_right (Ne.symm hne), zero_smul] at hq
  have hz := congrArg dagger hq
  rw [dagger_comp, hs, dagger_zero] at hz
  apply hn
  rw [← hp, CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc p, e,
    CategoryTheory.Category.assoc m, hz, Limits.comp_zero, Limits.comp_zero]

include h in
private theorem coefficient {X Y : C.Carrier} {a b : C.Label}
    {u : C.G ⟶ X} (hu : C.P a ≫ u = u) (m : X ⟶ Y)
    {v : C.G ⟶ Y} (hv : C.P b ≫ v = v) :
    ∃ z : ℂ, u ≫ m ≫ dagger v = z • C.P a ∧ (z ≠ 0 → a = b) := by
  have hd := congrArg dagger hv
  rw [dagger_comp, h.P_dagger] at hd
  obtain ⟨z, hz, hzb⟩ := h.schur a b (u ≫ m ≫ dagger v)
  rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc (C.P a),
    hu, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, hd] at hz
  exact ⟨z, hz, hzb⟩

include h in
private theorem associator_entry (i j k l : C.Index) :
    ∃ z : ℂ, C.L i j ≫ (α_ C.G C.G C.G).hom ≫ dagger (C.R k l) = z • C.P (C.c j) ∧
      (z ≠ 0 → C.c i = C.a j ∧ C.c k = C.b l ∧ C.a i = C.a l ∧
        C.b i = C.a k ∧ C.b j = C.b k ∧ C.c j = C.c l) := by
  have hl : C.P (C.c j) ≫ C.L i j = C.L i j := by
    rw [h.PL, Tensor.delta, ite_eq_left rfl, one_smul]
  have hr : C.P (C.c l) ≫ C.R k l = C.R k l := by
    rw [h.PR, Tensor.delta, ite_eq_left rfl, one_smul]
  obtain ⟨z, hz, he⟩ := h.coefficient hl (α_ C.G C.G C.G).hom hr
  refine ⟨z, hz, fun hn => ?_⟩
  have hne : C.L i j ≫ (α_ C.G C.G C.G).hom ≫ dagger (C.R k l) ≠ 0 :=
    hz.symm ▸ smul_ne_zero hn (h.P_ne _)
  refine ⟨h.L_valid _ _ ?_, h.R_valid _ _ ?_, ?_, ?_, ?_, he hn⟩
  · intro hzero
    exact hne (by rw [hzero, Limits.zero_comp])
  · intro hzero
    exact hne (by rw [hzero, dagger_zero, Limits.comp_zero, Limits.comp_zero])
  · exact matching hne (associator_naturality_left (C.P (C.a i)) C.G C.G)
      (h.LP₁ i j _) (h.RP₁ k l _) (by rw [dagger_whiskerRight, h.P_dagger])
  · exact matching hne (associator_naturality_middle C.G (C.P (C.b i)) C.G)
      (h.LP₂ i j _) (h.RP₂ k l _)
      (by rw [dagger_whiskerLeft, dagger_whiskerRight, h.P_dagger])
  · exact matching hne (associator_naturality_right C.G C.G (C.P (C.b j)))
      (h.LP₃ i j _) (h.RP₃ k l _)
      (by rw [dagger_whiskerLeft, dagger_whiskerLeft, h.P_dagger])

include h in
private theorem braiding_entry (i j : C.Index) :
    ∃ z : ℂ, C.V i ≫ (β_ C.G C.G).hom ≫ dagger (C.V j) = z • C.P (C.c i) ∧
      (z ≠ 0 → C.a i = C.b j ∧ C.b i = C.a j ∧ C.c i = C.c j) := by
  have hp (k : C.Index) : C.P (C.c k) ≫ C.V k = C.V k := by
    rw [h.PV, Tensor.delta, ite_eq_left rfl, one_smul]
  obtain ⟨z, hz, he⟩ := h.coefficient (hp i) (β_ C.G C.G).hom (hp j)
  refine ⟨z, hz, fun hn => ?_⟩
  have hne : C.V i ≫ (β_ C.G C.G).hom ≫ dagger (C.V j) ≠ 0 :=
    hz.symm ▸ smul_ne_zero hn (h.P_ne _)
  refine ⟨?_, ?_, he hn⟩
  · exact matching hne (braiding_naturality_left (C.P (C.a i)) C.G)
      (h.VP₁ i _) (h.VP₂ j _) (by rw [dagger_whiskerLeft, h.P_dagger])
  · exact matching hne (braiding_naturality_right C.G (C.P (C.b i)))
      (h.VP₂ i _) (h.VP₁ j _) (by rw [dagger_whiskerRight, h.P_dagger])

include h in
/-- Simultaneous supported coefficients for the associator and the braiding. -/
theorem entries :
    ∃ (f : C.FM) (r : C.RM), C.FEntries f ∧ C.REntries r ∧ C.FSupports f ∧ C.RSupports r := by
  choose f hf hfs using h.associator_entry
  choose r hr hrs using h.braiding_entry
  exact ⟨f, r, hf, hr, fun {_ _ _ _} => hfs _ _ _ _, fun {_ _} => hrs _ _⟩

end UMTC.Foundation.Fusion.Orthogonal
