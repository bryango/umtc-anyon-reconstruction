module

public import UMTC.Smoothing.Seam
public import UMTC.Smoothing.Atlas

/-!
# Overlaps on the incoming side of surgery

Each point in a plug or a collar determines its component.
The signed radial coordinate restricts to the plug's own radius at
positive depths. Consequently these charts agree throughout their overlap.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding UMTC.Filling.Gluing
open Set

variable {L : OrientedLink} (T : L.Tubes)

private theorem plug_component {c d : L.Component} {x y : Loop × RoundDisk}
    (h : T.plug 0 c x = T.plug 0 d y) : c = d :=
  (Sigma.mk.inj ((T.filling 0).inr_injective h)).1

theorem plug_compatible (c d : L.Component) : Compatible (plugChart T c) (plugChart T d) := by
  intro x hx
  have hcd : c = d := by
    rw [plugChart_source, plugChart_source] at hx
    obtain ⟨⟨u,_,hu⟩,⟨v,_,hv⟩⟩ := hx
    exact plug_component T (hu.trans hv.symm)
  subst d
  exact Compatible.refl _ x hx

/-- The interior of a plug misses the entire exterior, including its boundary. -/
theorem plug_exterior_disjoint (c : L.Component) (x : T.Exterior) :
    T.includeExterior 0 x ∉ (plugChart T c).source := by
  rw [plugChart_source]
  rintro ⟨p,hp,he⟩
  obtain ⟨u,_,hu⟩ := (T.include_eq_plug_iff 0 x c p).mp he.symm
  exact (show ‖p.2.val‖ < 1 from hp).ne ((mem_range_rim p).mp ⟨u,hu⟩)

/-- The open part of the exterior meets a collar only at negative depth. -/
theorem seam_exterior_depth (c : L.Component) (p : (Loop × Loop) × SignedTime)
    (x : T.Exterior) (hx : x ∉ range (T.attach 0)) (he : seamMap T c p = T.includeExterior 0 x) :
    p.2.val < 0 := by
  rcases lt_trichotomy p.2.val 0 with h | h | h
  · exact h
  · have hp : p = (p.1,middle) := Prod.ext rfl (Subtype.ext h)
    rw [hp, seamMap_middle] at he
    exact (hx ⟨_,(T.includeExterior_embedding 0).injective he⟩).elim
  · rw [seamMap, collar, ite_eq_right (not_le.mpr h)] at he
    obtain ⟨b,hb,_⟩ := ((T.filling 0).eq_iff _ _).mp he.symm
    exact (hx ⟨b,hb⟩).elim

variable (a : L.Component → ℝ) (ha : ∀ c, T.radius c < a c)

theorem seam_compatible (c d : L.Component) :
    Compatible (seamChart T a ha c) (seamChart T a ha d) := by
  intro x hx
  have hcd : c = d := by
    rw [seamChart_source, seamChart_source] at hx
    obtain ⟨⟨u,_,hu⟩,⟨v,_,hv⟩⟩ := hx
    have he := (T.filling 0).collar_injective _ _ (T.outerCollar_embedding 0)
      L.innerCollar_embedding (T.outerCollar_zero 0) L.innerCollar_zero (hu.trans hv.symm)
    exact (Sigma.mk.inj (Prod.mk.inj he).1).1
  subst d
  exact Compatible.refl _ x hx

theorem seam_plug_compatible (c d : L.Component) :
    Compatible (seamChart T a ha c) (plugChart T d) := by
  apply Compatible.of_eqOn
  rintro _ ⟨hs,hp⟩
  rw [seamChart_source] at hs
  obtain ⟨p,hp',rfl⟩ := hs
  have h : 0 < p.2.val := by
    by_contra! hn
    rw [seamMap, collar, ite_eq_left hn] at hp
    exact plug_exterior_disjoint T d _ hp
  have he : seamMap T c p =
      T.plug 0 c (p.1.1,OrientedLink.innerDisk (p.1.2,depth p.2)) := by
    rw [seamMap, collar, ite_eq_right (not_le.mpr h)]
    rfl
  rw [plugChart_source] at hp
  obtain ⟨q,_,hq⟩ := hp
  obtain rfl := plug_component T (he.symm.trans hq.symm)
  have hd : ‖(OrientedLink.innerDisk (p.1.2,depth p.2)).val‖ < 1 := by
    rw [OrientedLink.innerDisk_norm, OrientedLink.innerRadius]
    exact sub_lt_self _ (half_pos (abs_pos.mpr h.ne'))
  rw [seamChart_apply T a ha c p hp', he, plugChart_apply T c _ hd]
  simp only [signedPoint, OrientedLink.innerDisk, OrientedLink.innerRadius, depth, abs_of_pos h]

end UMTC.Smoothing
