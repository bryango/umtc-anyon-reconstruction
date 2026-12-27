module

public import UMTC.Blowup.Geometry
public import UMTC.Embedding.Twist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# A spanning disk in the complement of the old surgery link

The planar disk bounded by the new circle can meet the braid. Lift
the interior of the disk to the graph of the paraboloid of height
`R (1 - |z|²)`, with `R = exp(n)`. Its distance from the origin is
at least `√3 R / 2`, beyond the separating sphere.
-/

@[expose] public section

noncomputable section

namespace UMTC

open UMTC.Embedding UMTC.Geometry

namespace Blowup

/-- Positive parametrization of the boundary of the round unit disk. -/
def diskBoundary (θ : Loop) : RoundDisk :=
  ⟨(loopHomeomorphCircle θ : ℂ), Metric.sphere_subset_closedBall (loopHomeomorphCircle θ).property⟩

theorem diskBoundary_range :
    Set.range diskBoundary = {z : RoundDisk | ‖z.val‖ = 1} := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    exact Circle.norm_coe _
  · intro hz
    let u : Circle := ⟨z.val, by
      change z.val ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      exact hz⟩
    obtain ⟨θ, hθ⟩ := loopHomeomorphCircle.surjective u
    exact ⟨θ, Subtype.ext (congrArg (fun v : Circle => (v : ℂ)) hθ)⟩

/-- An embedded cap on the outer side of the separating sphere. -/
def spanningDisk (n : ℕ) (z : RoundDisk) : Point :=
  let w := Real.exp n • z.val
  ![w.re, w.im, Real.exp n * (1 - ‖z.val‖ ^ 2)]

theorem spanningDisk_boundary (n : ℕ) (θ : Loop) :
    spanningDisk n (diskBoundary θ) = roundCircle n θ := by
  simp [spanningDisk, diskBoundary, roundCircle, torus]

theorem spanningDisk_embedding (n : ℕ) :
    Topology.IsClosedEmbedding (spanningDisk n) := by
  have h : Continuous (spanningDisk n) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [spanningDisk] <;> fun_prop
  refine h.isClosedEmbedding fun z w hzw => Subtype.ext ?_
  apply smul_right_injective ℂ (Real.exp_pos (n : ℝ)).ne'
  exact Complex.ext (congrArg (fun p : Point => p 0) hzw) (congrArg (fun p : Point => p 1) hzw)

theorem spanningDisk_radius (n : ℕ) (z : RoundDisk) :
    3 * Real.exp n ^ 2 / 4 ≤ radiusSq (spanningDisk n z) := by
  let w := Real.exp n • z.val
  change _ ≤ w.re ^ 2 + w.im ^ 2 + (Real.exp n * (1 - ‖z.val‖ ^ 2)) ^ 2
  rw [sq w.re, sq w.im, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
    show ‖w‖ = Real.exp n * ‖z.val‖ by
      unfold w
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
  nlinarith [sq_nonneg (Real.exp n * (‖z.val‖ ^ 2 - 1 / 2))]

end Blowup

open Blowup

/-- The additional component is the oriented boundary of an embedded
disk disjoint from all the other components. -/
theorem FramedBraid.addUnknot_spanningDisk (b : FramedBraid) (p : ℤ) :
    ∃ d : RoundDisk → Point, Topology.IsClosedEmbedding d ∧
      (∀ θ, d (diskBoundary θ) =
        (b.addUnknot p).link.circle ((components b.word).symm (.inr ())) θ) ∧
      (∀ c : Crossing.Cycle b.word, Disjoint (Set.range d)
        (Set.range ((b.addUnknot p).link.circle ((components b.word).symm (.inl c))))) := by
  refine ⟨spanningDisk b.strands, spanningDisk_embedding _, ?_, ?_⟩
  · intro θ
    rw [b.addUnknot_circle_new p, spanningDisk_boundary]
  · intro c
    rw [b.addUnknot_circle_old p c]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨θ, h⟩
    have ht := b.link_inside c θ
    rw [h] at ht
    nlinarith [spanningDisk_radius b.strands z, sq_nonneg (Real.exp b.strands)]

end UMTC
