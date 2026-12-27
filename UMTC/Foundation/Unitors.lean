module

public import UMTC.Foundation.Simple

/-!
# Unit channels

The distinguished fusion vertices insert the tensor unit on either side.
They restrict to unitary maps on the corresponding summands, which excludes
any further splitting of either product with the unit.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

variable {A : Raw} (B : A.Basis)

theorem u_iso : B.u ≫ dagger B.u = 𝟙 _ := by
  rw [u, dagger_comp, CategoryTheory.Category.assoc, B.jj_assoc, B.ε_unitary.hom_dagger_id]

theorem left_global (a : A.Label) :
    B.fusion.V (B.left a) = B.fusion.P a ≫ (λ_ B.fusion.G).inv ≫ B.u ▷ B.fusion.G := by
  change B.V (B.left a) = B.P a ≫ (λ_ A.G).inv ≫ B.u ▷ A.G
  unfold V Raw.a Raw.b Raw.c
  rw [B.left_ch]
  rw [B.left_v, tensorHom_def', P, u, comp_whiskerRight,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    leftUnitor_inv_naturality_assoc (B.j a), whisker_exchange_assoc B.ε (B.j a)]

theorem right_global (a : A.Label) :
    B.fusion.V (B.right a) = B.fusion.P a ≫ (ρ_ B.fusion.G).inv ≫ B.fusion.G ◁ B.u := by
  change B.V (B.right a) = B.P a ≫ (ρ_ A.G).inv ≫ A.G ◁ B.u
  unfold V Raw.a Raw.b Raw.c
  rw [B.right_ch]
  rw [B.right_v, tensorHom_def, P, u, whiskerLeft_comp,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    rightUnitor_inv_naturality_assoc (B.j a), whisker_exchange_assoc (B.j a) B.ε]

/-- A unitary splitting realizes all of the product. -/
private theorem unique_channel {x y a : A.Label} {k : A.Index} (hk : A.ch k = (x,y,a))
    (hu : IsUnitary (B.v x y a k)) (b : A.Label) :
    Fintype.card {i : A.Index // A.ch i = (x,y,b)} = if a = b then 1 else 0 := by
  have hn {i : A.Index} (hi : A.ch i = (x,y,b)) :
      B.v x y b i ≫ dagger (B.v x y a k) ≠ 0 := by
    intro hz
    have hv : B.v x y b i = 0 := by
      rw [← CategoryTheory.Category.comp_id (B.v x y b i), ← hu.dagger_hom_id,
        ← CategoryTheory.Category.assoc, hz, Limits.zero_comp]
    have he := B.vv x y b i i
    rw [hv, Limits.zero_comp, ite_eq_left hi, Tensor.delta, ite_eq_left rfl, one_smul] at he
    exact B.id_ne b he.symm
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, Fintype.card_eq_one_iff]
    refine ⟨⟨k, hk⟩, ?_⟩
    rintro ⟨i, hi⟩
    apply Subtype.ext
    change i = k
    by_contra hne
    exact hn hi (by rw [B.vv, ite_eq_left hi, Tensor.delta, ite_eq_right hne, zero_smul])
  · rw [ite_eq_right hab, Fintype.card_eq_zero_iff]
    exact ⟨fun i => hn i.property (B.disjoint (Ne.symm hab) _)⟩

include B in
theorem left_mult (a b : A.Label) :
    Fintype.card {i : A.Index // A.ch i = (A.unit,a,b)} = if a = b then 1 else 0 := by
  refine B.unique_channel (B.left_ch a) ?_ b
  rw [B.left_v]
  exact (isUnitary_leftUnitor_inv _).comp (B.ε_unitary.whiskerRight _)

include B in
theorem right_mult (a b : A.Label) :
    Fintype.card {i : A.Index // A.ch i = (a,A.unit,b)} = if a = b then 1 else 0 := by
  refine B.unique_channel (B.right_ch a) ?_ b
  rw [B.right_v]
  exact (isUnitary_rightUnitor_inv _).comp (B.ε_unitary.whiskerLeft _)

end UMTC.Foundation.Raw.Basis
