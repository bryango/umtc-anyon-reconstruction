module

public import UMTC.Topology.BasicInputs

/-!
# Reframing a braid closure

A twist rotates each transverse disk about its center. It preserves the
distance to that center, hence also the set of admissible radii for the
smaller solid torus. The identity map on the exterior is a shear in the
boundary coordinates.
-/

public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding

private theorem equal_choices {P Q : ℝ → Prop} (p : ∃ x, P x) (q : ∃ x, Q x)
    (h : ∀ x, P x ↔ Q x) : p.choose = q.choose := by
  have he : P = Q := funext fun x => propext (h x)
  subst Q
  rfl

/-- A change of tube coordinates that preserves the admissible radii
also preserves the chosen radius of the smaller solid torus. -/
theorem radius_eq {L K : OrientedLink} (T : L.Tubes) (S : K.Tubes)
    (c : L.Component) (d : K.Component)
    (h : ∀ r : ℝ, (∀ x : Loop × RoundDisk, ‖x.2.val‖ ≤ r →
      T.coord c x ∈ interior (Set.range (T.coord c))) ↔
      (∀ x : Loop × RoundDisk, ‖x.2.val‖ ≤ r →
      S.coord d x ∈ interior (Set.range (S.coord d)))) :
    T.radius c = S.radius d := by
  apply equal_choices (T.exists_radius c) (S.exists_radius d)
  exact fun r => and_congr_right fun _ => and_congr_right fun _ => h r

/-- The identity between equal exterior sets preserves a prescribed
change of boundary coordinates computed in three-space. -/
theorem exterior_of_boundary {L : OrientedLink} (T S : L.Tubes)
    (u : L.Component → Torus → Torus) (he : T.exteriorSet = S.exteriorSet)
    (hb : ∀ d x, T.boundary d x = S.boundary d (u d x)) :
    ∃ f : T.Exterior ≃ₜ S.Exterior, FixedNearInfinity T S f ∧
      ∀ d x, f (T.site d x) = S.site d (u d x) := by
  refine ⟨Homeomorph.setCongr he, ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩, ?_⟩
  intro d x
  exact Subtype.ext (congrArg OnePoint.some (hb d x))

end UMTC.Topology

namespace UMTC.Embedding.Braid

open Geometry

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (q r : Cycles.Component σ → ℤ) (c : Cycles.Component σ)

private theorem change_disk (x : Loop × RoundDisk) :
    ∃ y : Loop × RoundDisk, (B.neighborhood r).coord c y = (B.neighborhood q).coord c x ∧
      ‖y.2.val‖ = ‖x.2.val‖ := by
  obtain ⟨θ,z⟩ := x
  let a := loopHomeomorphCircle θ ^ q c
  let b := loopHomeomorphCircle θ ^ r c
  let v : ℂ := a * z.val / b
  have hv : ‖v‖ = ‖z.val‖ := by
    simp only [v, norm_div, norm_mul, Circle.norm_coe, one_mul, div_one]
  let w : RoundDisk := ⟨v, by
    simpa only [Metric.mem_closedBall, dist_zero_right, hv] using z.property⟩
  refine ⟨(θ,w), ?_, hv⟩
  have h : rotateDisk (r c) θ w = rotateDisk (q c) θ z := by
    apply Subtype.ext
    change (((b : ℂ) * v).re, ((b : ℂ) * v).im) =
      (((a : ℂ) * z.val).re, ((a : ℂ) * z.val).im)
    rw [show (b : ℂ) * v = a * z.val from mul_div_cancel₀ _ b.coe_ne_zero]
  exact congrArg (fun u => B.solid c (θ, pageDisk u)) h

theorem coord_range_eq :
    Set.range ((B.neighborhood q).coord c) = Set.range ((B.neighborhood r).coord c) := by
  have sub (u v : Cycles.Component σ → ℤ) :
      Set.range ((B.neighborhood u).coord c) ⊆ Set.range ((B.neighborhood v).coord c) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,h,_⟩ := B.change_disk u v c x
    exact ⟨y,h⟩
  exact Set.Subset.antisymm (sub q r) (sub r q)

/-- The uniform radius used for excision is independent of the framing. -/
theorem neighborhood_radius_eq :
    (B.neighborhood q).radius c = (B.neighborhood r).radius c := by
  apply UMTC.Topology.radius_eq
  intro t
  constructor
  · intro h x hx
    obtain ⟨y,hy,hn⟩ := B.change_disk r q c x
    rw [← hy, B.coord_range_eq r q c]
    exact h y (hn.trans_le hx)
  · intro h x hx
    obtain ⟨y,hy,hn⟩ := B.change_disk q r c x
    rw [← hy, B.coord_range_eq q r c]
    exact h y (hn.trans_le hx)

theorem neighborhood_inside_eq :
    (B.neighborhood q).inside c = (B.neighborhood r).inside c := by
  have sub (u v : Cycles.Component σ → ℤ) :
      (B.neighborhood u).inside c ⊆ (B.neighborhood v).inside c := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hn⟩ := B.change_disk u v c x
    refine ⟨y,?_,hy⟩
    change ‖y.2.val‖ < (B.neighborhood v).radius c
    rw [hn, B.neighborhood_radius_eq v u c]
    exact hx
  exact Set.Subset.antisymm (sub q r) (sub r q)

theorem neighborhood_exterior_eq :
    (B.neighborhood q).exteriorSet = (B.neighborhood r).exteriorSet := by
  exact congrArg (fun U : Cycles.Component σ → Set Point => (⋃ c, OnePoint.some '' U c)ᶜ)
    (funext (B.neighborhood_inside_eq q r))

/-- Relative to the page framing, a point on the boundary turns an extra
`q c` times in the meridional direction as it travels once along the core. -/
theorem boundary_reframe (x : Loop × Loop) :
    (B.neighborhood q).boundary c x =
      (B.neighborhood 0).boundary c (x.1, x.2 + q c • x.1) := by
  have h := B.boundary_slope q c 0 (-x.2, x.1)
  simp only [Filling.slope_zero, neg_neg, Prod.mk.eta, add_zero, sub_neg_eq_add] at h
  have hm (t : Loop) :
      (B.neighborhood q).meridian c t = (B.neighborhood 0).meridian c t := by
    apply Subtype.ext
    exact congrArg (fun s : ℝ => s • (loopHomeomorphCircle t : ℂ))
      (B.neighborhood_radius_eq q 0 c)
  rw [h, hm, add_comm]
  rfl

/-- The identity on the common exterior, with both boundary charts expressed
in terms of a single geometric braid. -/
theorem exterior_reframe :
    ∃ f : (B.neighborhood q).Exterior ≃ₜ (B.neighborhood 0).Exterior,
      UMTC.Topology.FixedNearInfinity (B.neighborhood q) (B.neighborhood 0) f ∧
      ∀ (d : Cycles.Component σ) (x : Loop × Loop),
        f ((B.neighborhood q).site d x) =
          (B.neighborhood 0).site d (x.1, x.2 + q d • x.1) :=
  UMTC.Topology.exterior_of_boundary (B.neighborhood q) (B.neighborhood 0)
    (fun d x => (x.1, x.2 + q d • x.1)) (B.neighborhood_exterior_eq q 0)
    (B.boundary_reframe q)

end UMTC.Embedding.Braid

namespace UMTC.Topology

/-- Reframing leaves the exterior fixed and changes the boundary coordinates
by an integral shear on each torus. -/
theorem braid_reframe {n : ℕ} (w : List (Crossing n)) (q : Crossing.Cycle w → ℤ) :
    let b := FramedBraid.mk n w q
    let b₀ := FramedBraid.mk n w 0
    ∃ f : b.tubes.Exterior ≃ₜ b₀.tubes.Exterior, FixedNearInfinity b.tubes b₀.tubes f ∧
      ∀ c (x : Torus), f (b.tubes.site c x) = b₀.tubes.site c (x.1,x.2 + q c • x.1) :=
  (FramedBraid.mk n w 0).braid.exterior_reframe q

end UMTC.Topology
