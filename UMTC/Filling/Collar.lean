module

public import UMTC.Filling.Pushout
public import UMTC.Filling.Local

/-!
# Charts across the gluing torus

The depth parameters of the two collars become a single signed
coordinate. Their zero sections agree in the quotient, and the
two closed images together contain a neighborhood of the seam.
-/

@[expose] public section

noncomputable section

namespace UMTC.Filling

open Set Topology UMTC.Embedding

variable {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedding transfers local charts wherever its image contains a
neighborhood of the given point. -/
theorem Local3.iff_of_embedding {x : X} {f : X → Y} (hf : IsEmbedding f)
    (hx : f x ∈ interior (range f)) : Local3 x ↔ Local3 (f x) := by
  let U := f ⁻¹' interior (range f)
  let u : U := ⟨x, hx⟩
  have e : IsOpenEmbedding (Subtype.val : U → X) :=
    (isOpen_interior.preimage hf.continuous).isOpenEmbedding_subtypeVal
  have d : IsOpenEmbedding (U.domRestrict f) := by
    refine ⟨hf.comp IsEmbedding.subtypeVal, ?_⟩
    rw [range_domRestrict, image_preimage_eq_of_subset interior_subset]
    exact isOpen_interior
  constructor
  · intro h
    exact (Local3.of_map (x := u) e h).map d
  · intro h
    exact (Local3.of_map (x := u) d h).map e

namespace Gluing

abbrev SignedTime := ↥(Icc (-1 : ℝ) 1)

def middle : SignedTime := ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩

def depth (t : SignedTime) : Time :=
  ⟨|t.val|, abs_nonneg _, abs_le.mpr t.property⟩

theorem depth_continuous : Continuous depth :=
  continuous_subtypeVal.abs.subtype_mk _

private theorem middle_local (hA : ∀ p : A × ℝ, Local3 p) (a : A) :
    Local3 (a, middle) := by
  let f : A × SignedTime → A × ℝ := fun p => (p.1, p.2.val)
  have hf : IsEmbedding f := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  refine (Local3.iff_of_embedding hf ?_).mpr (hA _)
  refine mem_interior.mpr ⟨univ ×ˢ Ioo (-1 : ℝ) 1, ?_, isOpen_univ.prod isOpen_Ioo, ?_⟩
  · rintro ⟨b, t⟩ ⟨_, ht⟩
    exact ⟨(b, ⟨t, ht.1.le, ht.2.le⟩), rfl⟩
  · exact ⟨mem_univ _, neg_lt_zero.mpr zero_lt_one, zero_lt_one⟩

variable (G : Gluing A X Y) (l : A × Time → X) (r : A × Time → Y)
    (el : IsClosedEmbedding l) (er : IsClosedEmbedding r)
    (hl : ∀ a, l (a, 0) = G.left a) (hr : ∀ a, r (a, 0) = G.right a)

/-- Negative depths lie on the left, positive depths on the right. -/
def collar (p : A × SignedTime) : G.Space :=
  if p.2.val ≤ 0 then G.inl (l (p.1, depth p.2)) else G.inr (r (p.1, depth p.2))

include hl in
theorem collar_middle (a : A) : G.collar l r (a, middle) = G.inl (G.left a) := by
  have hd : depth middle = 0 := Subtype.ext (abs_zero (α := ℝ))
  rw [collar, ite_eq_left (show middle.val ≤ 0 from le_refl _), hd, hl]

include el er hl hr in
theorem collar_continuous : Continuous (G.collar l r) := by
  have hc : Continuous (fun p : A × SignedTime => (p.1, depth p.2)) :=
    continuous_fst.prodMk (depth_continuous.comp continuous_snd)
  apply Continuous.if_le
    (G.inl_embedding.continuous.comp (el.continuous.comp hc))
    (G.inr_embedding.continuous.comp (er.continuous.comp hc))
    (continuous_subtypeVal.comp continuous_snd) continuous_const
  intro p hp
  have hd : depth p.2 = 0 := Subtype.ext (by
    change |p.2.val| = 0
    rw [show p.2.val = 0 from hp, abs_zero])
  change G.inl (l (p.1, depth p.2)) = G.inr (r (p.1, depth p.2))
  rw [hd, hl, hr, G.seam]

private theorem collar_cross (x y : A × SignedTime)
    (h : G.inl (l (x.1, depth x.2)) = G.inr (r (y.1, depth y.2)))
    (el : IsClosedEmbedding l) (er : IsClosedEmbedding r)
    (hl : ∀ a, l (a, 0) = G.left a) (hr : ∀ a, r (a, 0) = G.right a) : x = y := by
  obtain ⟨a, ha, hb⟩ := (G.eq_iff _ _).mp h
  obtain ⟨hx, ht⟩ := Prod.mk.inj (el.injective ((hl a).trans ha))
  obtain ⟨hy, hu⟩ := Prod.mk.inj (er.injective ((hr a).trans hb))
  have ht' : x.2.val = 0 := abs_eq_zero.mp (congrArg Subtype.val ht.symm)
  have hu' : y.2.val = 0 := abs_eq_zero.mp (congrArg Subtype.val hu.symm)
  exact Prod.ext (hx.symm.trans hy) (Subtype.ext (ht'.trans hu'.symm))

include el er hl hr in
theorem collar_injective : Function.Injective (G.collar l r) := by
  intro x y h
  unfold collar at h
  split at h <;> split at h
  · rename_i hx hy
    obtain ⟨ha, ht⟩ := Prod.mk.inj (el.injective (G.inl_injective h))
    have he : |x.2.val| = |y.2.val| := congrArg Subtype.val ht
    rw [abs_of_nonpos hx, abs_of_nonpos hy] at he
    exact Prod.ext ha (Subtype.ext (neg_injective he))
  · exact G.collar_cross l r x y h el er hl hr
  · exact (G.collar_cross l r y x h.symm el er hl hr).symm
  · rename_i hx hy
    obtain ⟨ha, ht⟩ := Prod.mk.inj (er.injective (G.inr_injective h))
    have he : |x.2.val| = |y.2.val| := congrArg Subtype.val ht
    rw [abs_of_pos (not_le.mp hx), abs_of_pos (not_le.mp hy)] at he
    exact Prod.ext ha (Subtype.ext he)

include el er hl hr in
theorem collar_embedding [CompactSpace A] [T2Space X] [T2Space Y] :
    IsClosedEmbedding (G.collar l r) :=
  (G.collar_continuous l r el er hl hr).isClosedEmbedding
    (G.collar_injective l r el er hl hr)

theorem collar_left (a : A) (t : Time) :
    G.inl (l (a,t)) ∈ range (G.collar l r) := by
  let u : SignedTime :=
    ⟨-t.val, neg_le_neg t.property.2, (neg_nonpos.mpr t.property.1).trans zero_le_one⟩
  have hd : depth u = t := Subtype.ext ((abs_neg _).trans (abs_of_nonneg t.property.1))
  refine ⟨(a,u), ?_⟩
  rw [collar, ite_eq_left (neg_nonpos.mpr t.property.1), hd]

include hl hr in
theorem collar_right (a : A) (t : Time) :
    G.inr (r (a,t)) ∈ range (G.collar l r) := by
  let u : SignedTime :=
    ⟨t.val, (neg_nonpos.mpr zero_le_one).trans t.property.1, t.property.2⟩
  have hd : depth u = t := Subtype.ext (abs_of_nonneg t.property.1)
  refine ⟨(a,u), ?_⟩
  rw [collar, hd]
  split
  · rename_i ht
    have ht' : t = 0 := Subtype.ext (le_antisymm ht t.property.1)
    rw [ht', hl, hr, G.seam]
  · rfl

variable (hlo : ∀ a, G.left a ∈ interior (range l))
    (hro : ∀ a, G.right a ∈ interior (range r))

include hl hr hlo hro in
theorem collar_interior (a : A) : G.inl (G.left a) ∈ interior (range (G.collar l r)) := by
  let U := (G.inl '' (interior (range l))ᶜ ∪ G.inr '' (interior (range r))ᶜ)ᶜ
  have ho : IsOpen U :=
    ((G.inl_embedding.isClosedMap _ isOpen_interior.isClosed_compl).union
      (G.inr_embedding.isClosedMap _ isOpen_interior.isClosed_compl)).isOpen_compl
  refine mem_interior.mpr ⟨U, ?_, ho, ?_⟩
  · intro p hp
    rcases G.cases p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : x ∈ interior (range l) := by_contra fun h => hp (.inl ⟨x,h,rfl⟩)
      obtain ⟨⟨b,t⟩,rfl⟩ := interior_subset hx
      exact G.collar_left l r b t
    · have hy : y ∈ interior (range r) := by_contra fun h => hp (.inr ⟨y,h,rfl⟩)
      obtain ⟨⟨b,t⟩,rfl⟩ := interior_subset hy
      exact G.collar_right l r hl hr b t
  · rintro (⟨x,hx,he⟩ | ⟨y,hy,he⟩)
    · exact hx (G.inl_injective he ▸ hlo a)
    · exact hy (G.inr_injective (he.trans (G.seam a)) ▸ hro a)

include el er hl hr hlo hro in
theorem seam_local [CompactSpace A] [T2Space X] [T2Space Y]
    (hA : ∀ p : A × ℝ, Local3 p) (a : A) : Local3 (G.inl (G.left a)) := by
  have h := G.collar_interior l r hl hr hlo hro a
  rw [← G.collar_middle l r hl a] at h ⊢
  exact (Local3.iff_of_embedding
    (G.collar_embedding l r el er hl hr).toIsEmbedding h).mp (middle_local hA a)

end Gluing

end UMTC.Filling
