module

public import UMTC.Embedding.Braid
public import UMTC.Geometry.Thin
import Mathlib.Order.Filter.Finite

/-!
# Disjoint transverse disks along a braid

For a given pair of strands the distance attains a positive minimum.
Finiteness gives a common lower bound over all pairs, so the same
transverse disk can be translated along every strand.
-/

public section

open Filter UMTC.Geometry
open scoped Topology

namespace UMTC.Embedding.Braid

variable {ι : Type} {σ : Equiv.Perm ι} (B : Braid σ)

/-- A uniform bound valid also for braids with fewer than two strands. -/
theorem uniform_separation [Fintype ι] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : ι, i ≠ j → ∀ t, δ < dist (B.strand i t) (B.strand j t) := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : ι, i ≠ j →
      ∀ t, δ < dist (B.strand i t) (B.strand j t) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((B.continuous i).dist (B.continuous j)).continuousOn
    have hp : 0 < dist (B.strand i t) (B.strand j t) :=
      dist_pos.mpr ((B.injective t).ne hij)
    exact ((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds).mono fun _ hδ _ s =>
      hδ.trans_le (ht (Set.mem_univ s))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem offset_bound (p : Plane) {ε : ℝ} (hε : 0 < ε) (z : Disk) :
    dist (p + ε • z.val) p ≤ ε := by
  have hz : ‖z.val‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp z.property
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_le_of_le_one_right hε.le hz

/-- Each time slice contains a disjoint family of embedded closed disks. -/
theorem clearance [Fintype ι] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : Time) (i j : ι) (z w : Disk),
      B.strand i t + ε • z.val = B.strand j t + ε • w.val → i = j ∧ z = w := by
  obtain ⟨δ, hδ, hsep⟩ := B.uniform_separation
  have hε := half_pos hδ
  refine ⟨δ / 2, hε, fun t i j z w h => ?_⟩
  have hij : i = j := by
    by_contra hne
    apply (hsep i j hne t).not_ge
    calc
      _ ≤ dist (B.strand i t) (B.strand i t + (δ / 2) • z.val) +
          dist (B.strand i t + (δ / 2) • z.val) (B.strand j t) := dist_triangle _ _ _
      _ ≤ δ / 2 + δ / 2 := by
        apply add_le_add
        · rw [dist_comm]
          exact offset_bound _ hε z
        · rw [h]
          exact offset_bound _ hε w
      _ = δ := add_halves _
  subst j
  exact ⟨rfl, Subtype.ext (smul_right_injective Plane hε.ne' (add_left_cancel h))⟩

end UMTC.Embedding.Braid
