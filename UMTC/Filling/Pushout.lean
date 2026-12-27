module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Basic

/-!
# Gluing along a closed common subspace

The two pieces embed as closed subspaces of the quotient.
Their intersection consists of exactly the prescribed pairs of boundary
points. Compactness, Hausdorff separation and second countability
each pass from the two pieces to the result.
-/

@[expose] public section

namespace UMTC.Filling

open Topology TopologicalSpace Set

/-- The two inclusions of a common boundary. -/
structure Gluing (A X Y : Type) [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] where
  left : A → X
  right : A → Y
  left_embedding : IsClosedEmbedding left
  right_embedding : IsClosedEmbedding right

namespace Gluing

variable {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (G : Gluing A X Y)

/-- A boundary point has exactly two representatives, one in each piece. -/
def Rel : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y | .inr y, .inl x => ∃ a, G.left a = x ∧ G.right a = y

def setoid : Setoid (X ⊕ Y) where
  r := G.Rel
  iseqv := by
    constructor
    · rintro (x | y) <;> rfl
    · rintro (x | y) (x' | y') h <;> first | exact h | exact Eq.symm h
    · rintro (x | y) (x' | y') (u | v) h k
      all_goals simp only [Rel] at *
      all_goals try (subst_vars; first | assumption | rfl)
      · obtain ⟨a, rfl, rfl⟩ := h
        obtain ⟨b, rfl, hb⟩ := k
        exact congrArg G.left (G.right_embedding.injective hb.symm)
      · obtain ⟨a, rfl, rfl⟩ := h
        obtain ⟨b, hb, rfl⟩ := k
        exact congrArg G.right (G.left_embedding.injective hb.symm)

/-- The topological pushout of the two boundary maps. -/
def Space := Quotient G.setoid

instance topology : TopologicalSpace G.Space :=
  inferInstanceAs (TopologicalSpace (Quotient G.setoid))

instance compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace G.Space :=
  inferInstanceAs (CompactSpace (Quotient G.setoid))

def inl (x : X) : G.Space := Quotient.mk G.setoid (.inl x)
def inr (y : Y) : G.Space := Quotient.mk G.setoid (.inr y)

theorem inl_injective : Function.Injective G.inl := fun _ _ h => Quotient.exact h
theorem inr_injective : Function.Injective G.inr := fun _ _ h => Quotient.exact h

theorem eq_iff (x : X) (y : Y) :
    G.inl x = G.inr y ↔ ∃ a, G.left a = x ∧ G.right a = y :=
  Quotient.eq (r := G.setoid) (x := .inl x) (y := .inr y)

theorem seam (a : A) : G.inl (G.left a) = G.inr (G.right a) :=
  (G.eq_iff _ _).mpr ⟨a, rfl, rfl⟩

theorem cases (p : G.Space) : (∃ x, G.inl x = p) ∨ (∃ y, G.inr y = p) := by
  obtain ⟨x | y, rfl⟩ := Quotient.exists_rep (s := G.setoid) p
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

theorem isClosed_iff (s : Set G.Space) :
    IsClosed s ↔ IsClosed (G.inl ⁻¹' s) ∧ IsClosed (G.inr ⁻¹' s) :=
  (isQuotientMap_quotient_mk' (s := G.setoid)).isCoinducing.isClosed_preimage.symm.trans
    isClosed_sum_iff

theorem isOpen_iff (s : Set G.Space) :
    IsOpen s ↔ IsOpen (G.inl ⁻¹' s) ∧ IsOpen (G.inr ⁻¹' s) :=
  (isQuotientMap_quotient_mk' (s := G.setoid)).isCoinducing.isOpen_preimage.symm.trans
    isOpen_sum_iff

theorem inr_preimage_inl (s : Set X) :
    G.inr ⁻¹' G.inl '' s = G.right '' (G.left ⁻¹' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨a, rfl, rfl⟩ := (G.eq_iff x y).mp hxy
    exact ⟨a, hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ha, G.seam a⟩

theorem inl_preimage_inr (s : Set Y) :
    G.inl ⁻¹' G.inr '' s = G.left '' (G.right ⁻¹' s) := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨a, rfl, rfl⟩ := (G.eq_iff x y).mp hyx.symm
    exact ⟨a, hy, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ha, (G.seam a).symm⟩

theorem inl_embedding : IsClosedEmbedding G.inl := by
  refine .of_continuous_injective_isClosedMap
    (continuous_quotient_mk'.comp continuous_inl) G.inl_injective ?_
  intro s hs
  rw [G.isClosed_iff, preimage_image_eq s G.inl_injective, G.inr_preimage_inl]
  exact ⟨hs, G.right_embedding.isClosedMap _ (hs.preimage G.left_embedding.continuous)⟩

theorem inr_embedding : IsClosedEmbedding G.inr := by
  refine .of_continuous_injective_isClosedMap
    (continuous_quotient_mk'.comp continuous_inr) G.inr_injective ?_
  intro s hs
  rw [G.isClosed_iff, preimage_image_eq s G.inr_injective, G.inl_preimage_inr]
  exact ⟨G.left_embedding.isClosedMap _ (hs.preimage G.right_embedding.continuous), hs⟩

theorem isOpenMap_inl (s : Set X) (hs : IsOpen s) (h : Disjoint s (range G.left)) :
    IsOpen (G.inl '' s) := by
  have he : G.left ⁻¹' s = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun a ha => disjoint_left.mp h ha (mem_range_self a)
  rw [G.isOpen_iff, preimage_image_eq s G.inl_injective, G.inr_preimage_inl, he, image_empty]
  exact ⟨hs, isOpen_empty⟩

theorem isOpenMap_inr (s : Set Y) (hs : IsOpen s) (h : Disjoint s (range G.right)) :
    IsOpen (G.inr '' s) := by
  have he : G.right ⁻¹' s = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun a ha => disjoint_left.mp h ha (mem_range_self a)
  rw [G.isOpen_iff, preimage_image_eq s G.inr_injective, G.inl_preimage_inr, he, image_empty]
  exact ⟨isOpen_empty, hs⟩

/-- Attach any family of pieces to a connected space, provided every
point on the right belongs to a connected subset meeting the seam. -/
theorem connectedSpace [ConnectedSpace X]
    (h : ∀ y : Y, ∃ a s, IsPreconnected s ∧ y ∈ s ∧ G.right a ∈ s) :
    ConnectedSpace G.Space := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx := (isPreconnected_range G.inl_embedding.continuous).subset_connectedComponent
    (mem_range_self x)
  refine connectedSpace_iff_connectedComponent.mpr ⟨G.inl x, eq_univ_of_forall ?_⟩
  intro p
  rcases G.cases p with ⟨u, rfl⟩ | ⟨y, rfl⟩
  · exact hx (mem_range_self u)
  · obtain ⟨a, s, hs, hy, ha⟩ := h y
    rw [connectedComponent_eq (hx (mem_range_self (G.left a))), G.seam]
    exact (hs.image _ G.inr_embedding.continuous.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ ha) (mem_image_of_mem _ hy)

instance t2Space [T2Space X] [T2Space Y] : T2Space G.Space := by
  rw [t2_iff_isClosed_diagonal]
  have he : diagonal G.Space = Prod.map G.inl G.inl '' diagonal X ∪
      Prod.map G.inr G.inr '' diagonal Y := by
    ext ⟨p, q⟩
    constructor
    · rintro (rfl : p = q)
      rcases G.cases p with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨(x,x), rfl, rfl⟩
      · exact Or.inr ⟨(y,y), rfl, rfl⟩
    · rintro (⟨⟨x, x'⟩, (rfl : x = x'), he⟩ | ⟨⟨y, y'⟩, (rfl : y = y'), he⟩)
      all_goals rw [← he]; rfl
  rw [he]
  exact ((G.inl_embedding.prodMap G.inl_embedding).isClosedMap _ isClosed_diagonal).union
    ((G.inr_embedding.prodMap G.inr_embedding).isClosedMap _ isClosed_diagonal)

private theorem basic_open {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    {s : Set Z} (hs : s ∈ insert ∅ (countableBasis Z)) : IsOpen s := by
  rcases hs with rfl | h
  · exact isOpen_empty
  · exact (isBasis_countableBasis Z).isOpen h

private theorem basic_near {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    [SecondCountableTopology Z] {f : Z → W} (hf : IsClosedEmbedding f)
    {p : W} {s : Set W} (hp : p ∈ s) (hs : IsOpen s) :
    ∃ u ∈ insert ∅ (countableBasis Z), p ∉ f '' uᶜ ∧ u ⊆ f ⁻¹' s := by
  by_cases h : p ∈ range f
  · obtain ⟨z, rfl⟩ := h
    obtain ⟨u, hu, hzu, hus⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open
      (show z ∈ f ⁻¹' s from hp) (hs.preimage hf.continuous)
    refine ⟨u, Or.inr hu, ?_, hus⟩
    rintro ⟨z', hz', he⟩
    exact hz' (hf.injective he ▸ hzu)
  · exact ⟨∅, Or.inl rfl, fun he => h (image_subset_range _ _ he), empty_subset _⟩

/-- A basic neighborhood removes the closed complements of two basic
open sets, one chosen in each piece containing the given point. -/
instance secondCountableTopology [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology G.Space := by
  let patch (u : Set X) (v : Set Y) := (G.inl '' uᶜ ∪ G.inr '' vᶜ)ᶜ
  have hc := ((countable_countableBasis X).insert ∅).image2
    ((countable_countableBasis Y).insert ∅) patch
  refine IsTopologicalBasis.secondCountableTopology ?_ hc
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ((G.inl_embedding.isClosedMap _ (basic_open hu).isClosed_compl).union
      (G.inr_embedding.isClosedMap _ (basic_open hv).isClosed_compl)).isOpen_compl
  · intro p s hp hs
    obtain ⟨u, hu, hpu, hus⟩ := basic_near G.inl_embedding hp hs
    obtain ⟨v, hv, hpv, hvs⟩ := basic_near G.inr_embedding hp hs
    refine ⟨patch u v, mem_image2_of_mem hu hv, fun h => h.elim hpu hpv, ?_⟩
    intro q hq
    rcases G.cases q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hus (show x ∈ u from by_contra fun h => hq (.inl ⟨x, h, rfl⟩))
    · exact hvs (show y ∈ v from by_contra fun h => hq (.inr ⟨y, h, rfl⟩))

section Descent

variable {Z : Type*} (f : X → Z) (g : Y → Z) (h : ∀ a, f (G.left a) = g (G.right a))

/-- Glue maps which agree along the common subspace. -/
def desc : G.Space → Z :=
  Quotient.lift (s := G.setoid) (Sum.elim f g) (by
    rintro (x | y) (x' | y') he
    · exact congrArg f he
    · obtain ⟨a, rfl, rfl⟩ := he
      exact h a
    · obtain ⟨a, rfl, rfl⟩ := he
      exact (h a).symm
    · exact congrArg g he)

@[simp] theorem desc_inl (x : X) : G.desc f g h (G.inl x) = f x := rfl
@[simp] theorem desc_inr (y : Y) : G.desc f g h (G.inr y) = g y := rfl

theorem desc_unique (k : G.Space → Z) (hf : ∀ x, k (G.inl x) = f x)
    (hg : ∀ y, k (G.inr y) = g y) : k = G.desc f g h := by
  funext p
  rcases G.cases p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hf x
  · exact hg y

variable [TopologicalSpace Z]

theorem continuous_iff (k : G.Space → Z) :
    Continuous k ↔ Continuous (k ∘ G.inl) ∧ Continuous (k ∘ G.inr) :=
  (isQuotientMap_quotient_mk' (s := G.setoid)).continuous_iff.trans continuous_sum_dom

theorem continuous_desc (hf : Continuous f) (hg : Continuous g) :
    Continuous (G.desc f g h) := (G.continuous_iff _).mpr ⟨hf, hg⟩

end Descent

end Gluing

end UMTC.Filling
