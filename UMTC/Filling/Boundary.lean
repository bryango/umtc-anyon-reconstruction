module

public import UMTC.Embedding.Framing
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Boundary tori of the link exterior

Compactness of a core circle gives a uniform radius for a smaller solid torus
contained in the interior of the chosen tube. We remove its open interior.
The first boundary coordinate follows the oriented core and the second
traces the meridian in its framed transverse disk.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.OrientedLink.Tubes

open Geometry

variable {L : OrientedLink} (T : L.Tubes)

theorem exists_radius (c : L.Component) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x : Loop × RoundDisk, ‖x.2.val‖ ≤ r →
      T.coord c x ∈ interior (Set.range (T.coord c)) := by
  have ho : IsOpen (T.coord c ⁻¹' interior (Set.range (T.coord c))) :=
    isOpen_interior.preimage (T.embedding c).continuous
  have hs : (Set.univ : Set Loop) ×ˢ {roundOrigin} ⊆
      T.coord c ⁻¹' interior (Set.range (T.coord c)) := by
    rintro ⟨θ, z⟩ ⟨_, hz⟩
    obtain rfl : z = roundOrigin := hz
    exact T.thick c ⟨θ, (T.core c θ).symm⟩
  obtain ⟨U, V, _, hV, hu, hv, hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton ho hs
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp hV roundOrigin (hv rfl)
  have hp : 0 < min δ 1 := lt_min hδ one_pos
  have hr := half_lt_self hp
  refine ⟨min δ 1 / 2, half_pos hp, hr.trans_le (min_le_right _ _), fun x hx => ?_⟩
  refine hsub ⟨hu (Set.mem_univ _), hd ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, show roundOrigin.val = 0 from rfl, dist_zero_right]
  exact hx.trans_lt (hr.trans_le (min_le_left _ _))

/-- A transverse radius which works simultaneously at every point on the core. -/
def radius (c : L.Component) : ℝ := (T.exists_radius c).choose

theorem radius_pos (c : L.Component) : 0 < T.radius c :=
  (T.exists_radius c).choose_spec.1

theorem radius_lt_one (c : L.Component) : T.radius c < 1 :=
  (T.exists_radius c).choose_spec.2.1

theorem coord_mem_interior (c : L.Component) (x : Loop × RoundDisk)
    (hx : ‖x.2.val‖ ≤ T.radius c) :
    T.coord c x ∈ interior (Set.range (T.coord c)) :=
  (T.exists_radius c).choose_spec.2.2 x hx

/-- The open solid torus removed from the ambient space. -/
def inside (c : L.Component) : Set Point :=
  T.coord c '' {x | ‖x.2.val‖ < T.radius c}

theorem inside_open (c : L.Component) : IsOpen (T.inside c) := by
  let V := {x : Loop × RoundDisk | ‖x.2.val‖ < T.radius c}
  have hV : IsOpen V := isOpen_lt (continuous_subtypeVal.comp continuous_snd).norm continuous_const
  have he : T.inside c = interior (Set.range (T.coord c)) \ T.coord c '' Vᶜ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T.coord_mem_interior c x (le_of_lt hx), ?_⟩
      rintro ⟨y, hy, he⟩
      exact hy ((T.embedding c).injective he ▸ hx)
    · rintro ⟨hp, hn⟩
      obtain ⟨x, rfl⟩ := interior_subset hp
      exact ⟨x, by_contra fun hx => hn ⟨x, hx, rfl⟩, rfl⟩
  rw [he]
  exact isOpen_interior.sdiff ((T.embedding c).isClosedMap _ hV.isClosed_compl)

theorem core_inside (c : L.Component) : Set.range (L.circle c) ⊆ T.inside c := by
  rintro _ ⟨θ, rfl⟩
  refine ⟨(θ, roundOrigin), ?_, T.core c θ⟩
  simpa only [Set.mem_ofPred_eq, roundOrigin, norm_zero] using T.radius_pos c

theorem inside_subset (c : L.Component) : T.inside c ⊆ Set.range (T.coord c) :=
  Set.image_subset_range _ _

/-- A meridian of the smaller tube in the original disk coordinates. -/
def meridian (c : L.Component) (φ : Loop) : RoundDisk :=
  ⟨T.radius c • (↑(loopHomeomorphCircle φ) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (T.radius_pos c).le]
    exact (T.radius_lt_one c).le⟩

theorem meridian_norm (c : L.Component) (φ : Loop) :
    ‖(T.meridian c φ).val‖ = T.radius c := by
  simp only [meridian, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (T.radius_pos c).le]

theorem meridian_continuous (c : L.Component) : Continuous (T.meridian c) := by
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  exact ((hc.comp loopHomeomorphCircle.continuous).const_smul (T.radius c)).subtype_mk _

theorem meridian_injective (c : L.Component) : Function.Injective (T.meridian c) := by
  intro φ ψ h
  exact loopHomeomorphCircle.injective (Circle.ext
    ((smul_right_inj (T.radius_pos c).ne').mp (congrArg Subtype.val h)))

theorem meridian_range (c : L.Component) :
    Set.range (T.meridian c) = {z : RoundDisk | ‖z.val‖ = T.radius c} := by
  ext z
  constructor
  · rintro ⟨φ, rfl⟩
    exact T.meridian_norm c φ
  · intro hz
    change ‖z.val‖ = T.radius c at hz
    let a : Circle := ⟨(T.radius c)⁻¹ • z.val, by
      change (T.radius c)⁻¹ • z.val ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg (T.radius_pos c).le, hz, inv_mul_cancel₀ (T.radius_pos c).ne']⟩
    refine ⟨loopHomeomorphCircle.symm a, Subtype.ext ?_⟩
    simp only [meridian, Homeomorph.apply_symm_apply]
    exact smul_inv_smul₀ (T.radius_pos c).ne' z.val

/-- The longitude and meridian parametrization of the boundary torus. -/
def boundary (c : L.Component) (x : Loop × Loop) : Point :=
  T.coord c (x.1, T.meridian c x.2)

theorem boundary_embedding (c : L.Component) : Topology.IsClosedEmbedding (T.boundary c) := by
  have hc : Continuous (T.boundary c) := (T.embedding c).continuous.comp
    (continuous_fst.prodMk ((T.meridian_continuous c).comp continuous_snd))
  apply hc.isClosedEmbedding
  intro x y h
  obtain ⟨hx, hy⟩ := Prod.mk.inj ((T.embedding c).injective h)
  exact Prod.ext hx (T.meridian_injective c hy)

theorem boundary_subset (c : L.Component) : Set.range (T.boundary c) ⊆ Set.range (T.coord c) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x.1, T.meridian c x.2), rfl⟩

theorem closure_inside (c : L.Component) :
    closure (T.inside c) = T.coord c '' {x | ‖x.2.val‖ ≤ T.radius c} := by
  have he : {x : Loop × RoundDisk | ‖x.2.val‖ < T.radius c} =
      (Set.univ : Set Loop) ×ˢ ((Subtype.val : RoundDisk → ℂ) ⁻¹' Metric.ball 0 (T.radius c)) := by
    ext x
    simp [Metric.mem_ball]
  have hb : Metric.ball (0 : ℂ) (T.radius c) ⊆ Metric.closedBall 0 1 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (T.radius_lt_one c).le)
  rw [inside, (T.embedding c).closure_image_eq, he, closure_prod_eq, closure_univ,
    Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hb,
    closure_ball 0 (T.radius_pos c).ne']
  congr 1
  ext x
  simp [Metric.mem_closedBall]

theorem boundary_range (c : L.Component) :
    Set.range (T.boundary c) = frontier (T.inside c) := by
  rw [frontier, (T.inside_open c).interior_eq, T.closure_inside, inside,
    ← Set.image_sdiff (T.embedding c).injective]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have h := T.meridian_norm c x.2
    exact ⟨(x.1, T.meridian c x.2), ⟨h.le, not_lt.mpr h.ge⟩, rfl⟩
  · rintro ⟨⟨θ, z⟩, ⟨hle, hn⟩, rfl⟩
    have hz : z ∈ Set.range (T.meridian c) := by
      rw [T.meridian_range]
      exact le_antisymm hle (le_of_not_gt hn)
    obtain ⟨φ, rfl⟩ := hz
    exact ⟨(θ, φ), rfl⟩

end UMTC.Embedding.OrientedLink.Tubes
