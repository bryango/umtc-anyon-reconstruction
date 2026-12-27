module

public import UMTC.Filling.Dehn

/-!
# A collar of the exterior boundary

The annulus between the removed disk and the original boundary of each
tube lies in the exterior. Its radial parameter runs from zero on the
attaching torus to one on the original tube boundary. The longitude and
meridian are parametrized on the incoming side of the attaching map.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.OrientedLink.Tubes

open Geometry Filling

variable {L : OrientedLink} (T : L.Tubes)

/-- The part of the original tube retained by the exterior. -/
theorem coord_exterior_iff (c : L.Component) (x : Loop × RoundDisk) :
    OnePoint.some (T.coord c x) ∈ T.exteriorSet ↔ T.radius c ≤ ‖x.2.val‖ := by
  constructor
  · intro hp
    exact le_of_not_gt fun h =>
      hp (Set.mem_iUnion.mpr ⟨c, T.coord c x, ⟨x, h, rfl⟩, rfl⟩)
  · intro hx hp
    obtain ⟨d, y, hy, he⟩ := Set.mem_iUnion.mp hp
    obtain rfl := OnePoint.coe_injective he
    by_cases hdc : d = c
    · subst d
      obtain ⟨z, hz, he⟩ := hy
      obtain rfl := (T.embedding c).injective he
      exact hx.not_gt hz
    · exact Set.disjoint_left.mp (T.disjoint hdc) (T.inside_subset d hy) (Set.mem_range_self x)

/-- Linear interpolation from the attaching radius to the original radius. -/
def outerRadius (c : L.Component) (t : Time) : ℝ :=
  T.radius c + (1 - T.radius c) * t.val

theorem outerRadius_bounds (c : L.Component) (t : Time) :
    T.radius c ≤ T.outerRadius c t ∧ T.outerRadius c t ≤ 1 := by
  have hp := sub_nonneg.mpr (T.radius_lt_one c).le
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hp t.property.1)
  · exact (add_le_add_right (mul_le_of_le_one_right hp t.property.2) _).trans_eq
      (add_sub_cancel _ _)

theorem outerRadius_pos (c : L.Component) (t : Time) : 0 < T.outerRadius c t :=
  (T.radius_pos c).trans_le (T.outerRadius_bounds c t).1

theorem outerRadius_injective (c : L.Component) : Function.Injective (T.outerRadius c) := by
  intro t u h
  exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr (T.radius_lt_one c)).ne' (add_left_cancel h))

theorem outerRadius_continuous (c : L.Component) : Continuous (T.outerRadius c) :=
  continuous_const.add (continuous_const.mul continuous_subtypeVal)

/-- Polar coordinates on the closed annulus in a transverse disk. -/
def outerDisk (c : L.Component) (x : Loop × Time) : RoundDisk :=
  ⟨T.outerRadius c x.2 • (↑(loopHomeomorphCircle x.1) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (T.outerRadius_pos c x.2).le]
    exact (T.outerRadius_bounds c x.2).2⟩

theorem outerDisk_zero (c : L.Component) (φ : Loop) :
    T.outerDisk c (φ, 0) = T.meridian c φ := by
  apply Subtype.ext
  simp [outerDisk, outerRadius, meridian]

theorem outerDisk_norm (c : L.Component) (x : Loop × Time) :
    ‖(T.outerDisk c x).val‖ = T.outerRadius c x.2 := by
  simp only [outerDisk, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (T.outerRadius_pos c x.2).le]

theorem outerDisk_injective (c : L.Component) : Function.Injective (T.outerDisk c) := by
  rintro ⟨φ, t⟩ ⟨ψ, u⟩ h
  have ht := congrArg (fun z : RoundDisk => ‖z.val‖) h
  rw [T.outerDisk_norm, T.outerDisk_norm] at ht
  obtain rfl : t = u := T.outerRadius_injective c ht
  exact Prod.ext (loopHomeomorphCircle.injective (Circle.ext
    ((smul_right_inj (T.outerRadius_pos c t).ne').mp (congrArg Subtype.val h)))) rfl

theorem outerDisk_continuous (c : L.Component) : Continuous (T.outerDisk c) := by
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  exact (((T.outerRadius_continuous c).comp continuous_snd).smul
    (hc.comp (loopHomeomorphCircle.continuous.comp continuous_fst))).subtype_mk _

theorem outerDisk_range (c : L.Component) :
    Set.range (T.outerDisk c) = {z : RoundDisk | T.radius c ≤ ‖z.val‖} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, T.outerDisk_norm]
    exact (T.outerRadius_bounds c x.2).1
  · intro hz
    change T.radius c ≤ ‖z.val‖ at hz
    have hn := (T.radius_pos c).trans_le hz
    have hd := sub_pos.mpr (T.radius_lt_one c)
    have hz' : ‖z.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    let t : Time := ⟨(‖z.val‖ - T.radius c) / (1 - T.radius c),
      unitInterval.div_mem (sub_nonneg.mpr hz) hd.le (sub_le_sub_right hz' _)⟩
    have ht : T.outerRadius c t = ‖z.val‖ := by
      simp only [outerRadius, t, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    let a : Circle := ⟨‖z.val‖⁻¹ • z.val, by
      change ‖z.val‖⁻¹ • z.val ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']⟩
    refine ⟨(loopHomeomorphCircle.symm a, t), Subtype.ext ?_⟩
    simp only [outerDisk, Homeomorph.apply_symm_apply, ht]
    exact smul_inv_smul₀ hn.ne' z.val

variable (k : L.Component → ℤ)

/-- The exterior collar in the attaching coordinates of the incoming solid tori. -/
def outerCollar (p : L.Tori × Time) : T.Exterior :=
  let c := p.1.1
  let x := slope (k c) p.1.2
  let z := T.outerDisk c (x.2, p.2)
  ⟨OnePoint.some (T.coord c (x.1, z)), (T.coord_exterior_iff c (x.1, z)).mpr (by
    change T.radius c ≤ ‖(T.outerDisk c (x.2, p.2)).val‖
    rw [T.outerDisk_norm]
    exact (T.outerRadius_bounds c p.2).1)⟩

theorem outerCollar_zero (a : L.Tori) : T.outerCollar k (a, 0) = T.attach k a := by
  apply Subtype.ext
  simp only [outerCollar, T.outerDisk_zero, attach, site, boundary]

theorem outerCollar_continuous : Continuous (T.outerCollar k) := by
  let f : (Σ _ : L.Component, (Loop × Loop) × Time) → T.Exterior :=
    fun p => T.outerCollar k (⟨p.1, p.2.1⟩, p.2.2)
  have hf : Continuous f := by
    refine continuous_sigma_iff.mpr fun c => ?_
    have hs : Continuous (fun q : (Loop × Loop) × Time => slope (k c) q.1) :=
      (slope (k c)).continuous.comp continuous_fst
    have hz := (T.outerDisk_continuous c).comp (hs.snd.prodMk continuous_snd)
    exact (OnePoint.continuous_coe.comp
      ((T.embedding c).continuous.comp (hs.fst.prodMk hz))).subtype_mk _
  exact hf.comp Homeomorph.sigmaProdDistrib.continuous

theorem outerCollar_embedding : Topology.IsClosedEmbedding (T.outerCollar k) := by
  apply (T.outerCollar_continuous k).isClosedEmbedding
  rintro ⟨⟨c, x⟩, t⟩ ⟨⟨d, y⟩, u⟩ h
  have he : T.coord c ((slope (k c) x).1, T.outerDisk c ((slope (k c) x).2, t)) =
      T.coord d ((slope (k d) y).1, T.outerDisk d ((slope (k d) y).2, u)) :=
    OnePoint.coe_injective (congrArg Subtype.val h)
  have hcd : c = d := by
    by_contra hne
    exact Set.disjoint_left.mp (T.disjoint hne) ⟨_, he⟩ (Set.mem_range_self _)
  subst d
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((T.embedding c).injective he)
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj (T.outerDisk_injective c h₂)
  exact Prod.ext (congrArg (Sigma.mk c) ((slope (k c)).injective (Prod.ext h₁ h₃))) h₄

/-- The collar covers precisely the part of the original tubes in the exterior. -/
theorem outerCollar_range :
    Set.range (T.outerCollar k) =
      ⋃ c, (Subtype.val : T.Exterior → Sphere3) ⁻¹' (OnePoint.some '' Set.range (T.coord c)) := by
  ext p
  constructor
  · rintro ⟨⟨⟨c, x⟩, t⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨c, _, ⟨((slope (k c) x).1,
      T.outerDisk c ((slope (k c) x).2, t)), rfl⟩, rfl⟩
  · intro h
    obtain ⟨c, _, ⟨⟨θ, z⟩, rfl⟩, hp⟩ := Set.mem_iUnion.mp h
    have hz : z ∈ Set.range (T.outerDisk c) := by
      rw [T.outerDisk_range]
      apply (T.coord_exterior_iff c (θ, z)).mp
      rw [hp]
      exact p.property
    obtain ⟨⟨φ, t⟩, rfl⟩ := hz
    refine ⟨(⟨c, (slope (k c)).symm (θ, φ)⟩, t), Subtype.ext ?_⟩
    simpa only [outerCollar, Homeomorph.apply_symm_apply] using hp

theorem outerCollar_thick (a : L.Tori) :
    T.attach k a ∈ interior (Set.range (T.outerCollar k)) := by
  obtain ⟨c, x⟩ := a
  have ho := OnePoint.isOpenMap_coe _ (isOpen_interior (s := Set.range (T.coord c)))
  refine interior_maximal ?_ (ho.preimage (continuous_subtypeVal (p := (· ∈ T.exteriorSet)))) ?_
  · rw [T.outerCollar_range]
    rintro p ⟨q, hq, hp⟩
    exact Set.mem_iUnion.mpr ⟨c, q, interior_subset hq, hp⟩
  · let y := slope (k c) x
    exact ⟨_, T.coord_mem_interior c (y.1, T.meridian c y.2) (T.meridian_norm c y.2).le, rfl⟩

end UMTC.Embedding.OrientedLink.Tubes
