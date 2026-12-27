module

public import UMTC.Smoothing.Correction
public import UMTC.Smoothing.Probe
public import UMTC.Smoothing.Window
public import UMTC.Smoothing.Sphere

/-!
# Corrected Cartesian coordinates on the exterior collar

Negative signed depth in the seam chart places a point strictly inside
the exterior. The window keeps its transverse radius within the region
where the change of center is exactly a translation. The resulting
Cartesian coordinates therefore agree with the smooth exterior formula.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding UMTC.Filling.Gluing

private theorem negative_collar {L : OrientedLink} (T : L.Tubes)
    (c : L.Component) (p : (Loop × Loop) × SignedTime) (hp : p.2.val < 0) :
    ∃ y : T.Exterior, seamMap T c p = T.includeExterior 0 y ∧
      y ∉ Set.range (T.attach 0) ∧
      y.val = OnePoint.some (T.coord c (p.1.2,T.outerDisk c (-p.1.1,depth p.2))) := by
  refine ⟨T.outerCollar 0 (⟨c,p.1⟩,depth p.2),?_,?_,?_⟩
  · rw [seamMap,collar,ite_eq_left hp.le]
    rfl
  · rintro ⟨a,he⟩
    have h := (T.outerCollar_embedding 0).injective ((T.outerCollar_zero 0 a).trans he)
    have h0 : 0 = |p.2.val| := congrArg Subtype.val (Prod.mk.inj h).2
    exact (abs_pos.mpr hp.ne).ne h0
  · change OnePoint.some (T.coord c ((slope 0 p.1).1,
      T.outerDisk c ((slope 0 p.1).2,depth p.2))) = _
    rw [slope_zero]

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (k : Cycles.Component σ → ℤ) (H : Sphere3 ≃ₜ Sphere3)
    (a : Cycles.Component σ → ℝ) (g : Cycles.Component σ → Loop → Plane)

local notation "T" => B.neighborhood k

/-- A point on the exterior side of the seam, in the corrected chart. -/
theorem corrected_probe
    (hH : ∀ c (θ : Loop) (z : RoundDisk), ‖z.val‖ ≤ a c →
      H (OnePoint.some ((T).coord c (θ,z))) =
        OnePoint.some (torus (((cycleIndex σ).length c) • θ)
          (g c θ + B.radius • page (rotateDisk (k c) θ z).val)))
    (c : Cycles.Component σ) (x : Model3) (hx : x 2 ∈ Set.Ioo (-1 : ℝ) 0)
    (hw : liftAngles x ∈ window T a c) :
    ∃ y : (T).Exterior, seamMap T c (liftAngles x) = (T).includeExterior 0 y ∧
      y ∉ Set.range ((T).attach 0) ∧ H y.val ∈ finiteChart.source ∧
      finiteChart (H y.val) =
        exteriorProbe ((cycleIndex σ).length c) (k c) ((T).radius c) B.radius
          (fun t : ℝ => g c (t : Loop)) x := by
  let p := liftAngles x
  have hp : p.2.val < 0 := (liftAngles_depth x ⟨hx.1,hx.2.trans zero_lt_one⟩).trans_lt hx.2
  obtain ⟨y,hy,hn,he⟩ := negative_collar T c p hp
  have hz : ‖((T).outerDisk c (-p.1.1,depth p.2)).val‖ ≤ a c := by
    rw [(T).outerDisk_norm c (-p.1.1,depth p.2)]
    simp only [OrientedLink.Tubes.outerRadius, depth, abs_of_neg hp, mul_neg, ← sub_eq_add_neg]
    exact hw.2.1.le
  refine ⟨y,hy,hn,?_⟩
  rw [he,hH c p.1.2 _ hz,finiteChart_source,finiteChart_apply]
  exact ⟨Set.mem_range_self _,liftAngles_exterior T c _ _ _ _ x hx⟩

end UMTC.Smoothing
