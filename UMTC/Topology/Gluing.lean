module

public import UMTC.Filling.Pushout
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Changing coordinates in a gluing

Compatible homeomorphisms of the two pieces and the common boundary
induce a homeomorphism of the glued spaces.
-/

@[expose] public section

namespace UMTC.Filling.Gluing

variable {A X Y B U V : Type}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace U] [TopologicalSpace V]
    (G : Gluing A X Y) (H : Gluing B U V)
    (e : A ≃ₜ B) (f : X ≃ₜ U) (g : Y ≃ₜ V)
    (hl : ∀ a, f (G.left a) = H.left (e a))
    (hr : ∀ a, g (G.right a) = H.right (e a))

/-- Change coordinates compatibly on the two pieces of a topological pushout. -/
def congr : G.Space ≃ₜ H.Space where
  toFun := G.desc (H.inl ∘ f) (H.inr ∘ g) (by
    intro a
    simp only [Function.comp_apply, hl, hr, H.seam])
  invFun := H.desc (G.inl ∘ f.symm) (G.inr ∘ g.symm) (by
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    simp only [Function.comp_apply, ← hl, ← hr, Homeomorph.symm_apply_apply, G.seam])
  left_inv p := by
    rcases G.cases p with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [desc_inl, desc_inr, Function.comp_apply, Homeomorph.symm_apply_apply]
  right_inv p := by
    rcases H.cases p with ⟨u, rfl⟩ | ⟨v, rfl⟩ <;>
      simp only [desc_inl, desc_inr, Function.comp_apply, Homeomorph.apply_symm_apply]
  continuous_toFun := G.continuous_desc _ _ _
    (H.inl_embedding.continuous.comp f.continuous)
    (H.inr_embedding.continuous.comp g.continuous)
  continuous_invFun := H.continuous_desc _ _ _
    (G.inl_embedding.continuous.comp f.symm.continuous)
    (G.inr_embedding.continuous.comp g.symm.continuous)

@[simp] theorem congr_inl (x : X) :
    G.congr H e f g hl hr (G.inl x) = H.inl (f x) := rfl

@[simp] theorem congr_inr (y : Y) :
    G.congr H e f g hl hr (G.inr y) = H.inr (g y) := rfl

@[simp] theorem congr_symm_inl (u : U) :
    (G.congr H e f g hl hr).symm (H.inl u) = G.inl (f.symm u) := rfl

@[simp] theorem congr_symm_inr (v : V) :
    (G.congr H e f g hl hr).symm (H.inr v) = G.inr (g.symm v) := rfl

end UMTC.Filling.Gluing
