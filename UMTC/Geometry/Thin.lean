module

public import UMTC.Geometry.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Rescaling a transverse disk

The unit ball of the product norm is a closed square.
Its linear image gives a compact cross-section with two independent coordinates.
A common positive scale makes the whole cross-section fit a prescribed radius.
-/

@[expose] public section

noncomputable section

namespace UMTC.Geometry

abbrev Disk := ↥(Metric.closedBall (0 : ℝ × ℝ) 1)

theorem disk_compact : CompactSpace Disk := inferInstance

def offset (u v : Point) (c : ℝ) (z : Disk) : Point :=
  c • (z.val.1 • u + z.val.2 • v)

theorem offset_continuous (u v : Point) (c : ℝ) : Continuous (offset u v c) := by
  unfold offset
  fun_prop

theorem thin_offset (u v : Point) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Disk, ‖offset u v c z‖ ≤ r := by
  let f (z : Disk) := z.val.1 • u + z.val.2 • v
  have hf : Continuous f := by unfold f; fun_prop
  have hne : (Set.univ : Set Disk).Nonempty :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨z₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hf.norm.continuousOn
  have hpos : 0 < ‖f z₀‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hscale := div_pos hr hpos
  refine ⟨_, hscale, fun z => ?_⟩
  change ‖(r / (‖f z₀‖ + 1)) • f z‖ ≤ r
  rw [norm_smul, Real.norm_of_nonneg hscale.le]
  calc
    _ ≤ r / (‖f z₀‖ + 1) * (‖f z₀‖ + 1) :=
      mul_le_mul_of_nonneg_left ((hmax (Set.mem_univ z)).trans
        (le_add_of_nonneg_right zero_le_one)) hscale.le
    _ = r := div_mul_cancel₀ _ hpos.ne'

end UMTC.Geometry
