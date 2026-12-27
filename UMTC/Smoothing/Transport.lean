module

public import UMTC.Filling.Atlas
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moving a core inside a solid torus

A radial cutoff extends a small translation in each transverse disk by
the identity near the boundary. To recover the preimage of a point,
subtract the displacement at the unknown preimage. This is a contraction
of the complex plane. The resulting bijection of the compact solid torus
has continuous inverse.
-/

public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Embedding
open scoped NNReal

private def cutoff (a b : ℝ) (z : ℂ) : ℝ :=
  min 1 (max 0 ((b - ‖z‖) / (b - a)))

private theorem cutoff_continuous (a b : ℝ) : Continuous (cutoff a b) :=
  continuous_const.min (continuous_const.max
    ((continuous_const.sub continuous_id.norm).div_const _))

private theorem cutoff_inner {a b : ℝ} (hab : a < b) {z : ℂ} (hz : ‖z‖ ≤ a) :
    cutoff a b z = 1 :=
  min_eq_left ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_left hz b) |>.trans
    (le_max_right _ _))

private theorem cutoff_outer {a b : ℝ} (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖) :
    cutoff a b z = 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hab.le)
  rw [cutoff, max_eq_left h, min_eq_right zero_le_one]

private theorem cutoff_bound {a b : ℝ} (hab : a < b) (x z : ℂ) :
    |cutoff a b x - cutoff a b z| ≤ dist x z / (b - a) := by
  let K := ((b - a)⁻¹).toNNReal
  have hp := sub_pos.mpr hab
  have h : LipschitzWith K (fun y : ℂ => (b - ‖y‖) / (b - a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y w
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp, sub_sub_sub_cancel_left,
      abs_sub_comm, dist_eq_norm]
    rw [show (K : ℝ) = (b - a)⁻¹ from Real.coe_toNNReal _ (inv_nonneg.mpr hp.le),
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hp.le
  have hc : LipschitzWith K (cutoff a b) := (h.const_max 0).const_min 1
  simpa only [Real.dist_eq, K, Real.coe_toNNReal _ (inv_nonneg.mpr hp.le),
    div_eq_inv_mul] using hc.dist_le_mul x z

private def translate (a b : ℝ) (v x : ℂ) : ℂ := x + cutoff a b x • v

private theorem translate_bijective {a b : ℝ} (hab : a < b) {v : ℂ}
    (hv : ‖v‖ < (b - a) / 2) : Function.Bijective (translate a b v) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  let f := fun x : ℂ => y - cutoff a b x • v
  have hp := sub_pos.mpr hab
  let K : ℝ≥0 := ⟨‖v‖ / (b - a), div_nonneg (norm_nonneg _) hp.le⟩
  have hf : ContractingWith K f := by
    refine ⟨(div_lt_one hp).mpr (hv.trans (half_lt_self hp)), LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    unfold f
    rw [dist_sub_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ dist x z / (b - a) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (cutoff_bound hab x z) (norm_nonneg _)
      _ = ↑K * dist x z := by
        change _ = ‖v‖ / (b - a) * dist x z
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  have hiff (x : ℂ) : translate a b v x = y ↔ Function.IsFixedPt f x := by
    change x + cutoff a b x • v = y ↔ y - cutoff a b x • v = x
    rw [sub_eq_iff_eq_add, eq_comm]
  exact ⟨_, (hiff _).mpr hf.fixedPoint_isFixedPt, fun x hx => hf.fixedPoint_unique ((hiff x).mp hx)⟩

private theorem translate_outer {a b : ℝ} (hab : a < b) (v : ℂ) {x : ℂ} (hx : b ≤ ‖x‖) :
    translate a b v x = x := by
  rw [translate, cutoff_outer hab hx, zero_smul, add_zero]

private def diskEquiv {a b : ℝ} (hab : a < b) (hb : b < 1) {v : ℂ}
    (hv : ‖v‖ < (b - a) / 2) : RoundDisk ≃ RoundDisk := by
  have h := translate_bijective hab hv
  refine (Equiv.ofBijective (translate a b v) h).subtypeEquiv ?_
  intro z
  have fix (w : ℂ) (hw : w ∉ Metric.closedBall (0 : ℂ) 1) : translate a b v w = w := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    exact translate_outer hab v (hb.trans hw).le
  change z ∈ Metric.closedBall (0 : ℂ) 1 ↔ translate a b v z ∈ Metric.closedBall (0 : ℂ) 1
  constructor
  · intro hz
    by_contra hm
    exact hm ((h.injective (fix _ hm)).symm ▸ hz)
  · intro hm
    by_contra hz
    exact hz (fix z hz ▸ hm)

/-- Translate each core disk by the prescribed displacement, fixing the
outer annulus pointwise. The map preserves the longitude of each point. -/
theorem transport_with_core (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (v : Loop → ℂ) (hc : Continuous v) (hv : ∀ θ, ‖v θ‖ < (b - a) / 2) :
    ∃ F : Loop × RoundDisk ≃ₜ Loop × RoundDisk,
      (∀ x, (F x).1 = x.1) ∧ (∀ θ, (F (θ, roundOrigin)).2.val = v θ) ∧
      (∀ x, ‖x.2.val‖ ≤ a → (F x).1 = x.1 ∧ (F x).2.val = x.2.val + v x.1) ∧
      ∀ x, b ≤ ‖x.2.val‖ → F x = x := by
  let e := (Equiv.refl Loop).prodShear fun θ => diskEquiv hab hb (hv θ)
  have hcont : Continuous e := by
    have hz : Continuous (fun x : Loop × RoundDisk => x.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    have hv' := ((cutoff_continuous a b).comp hz).smul (hc.comp continuous_fst)
    exact continuous_fst.prodMk ((hz.add hv').subtype_mk _)
  refine ⟨e.toHomeomorphOfContinuousClosed hcont hcont.isClosedMap, fun _ => rfl, ?_, ?_, ?_⟩
  · intro θ
    change translate a b (v θ) 0 = _
    have hz : ‖(0 : ℂ)‖ ≤ a := by simpa only [norm_zero] using ha.le
    rw [translate, cutoff_inner hab hz, one_smul, zero_add]
  · intro x hx
    refine ⟨rfl, ?_⟩
    change translate a b (v x.1) x.2.val = _
    rw [translate, cutoff_inner hab hx, one_smul]
  · intro x hx
    exact Prod.ext rfl (Subtype.ext (translate_outer hab (v x.1) hx))

/-- Extend the translations of the inner disk relative to the outer annulus. -/
theorem transport (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (v : Loop → ℂ) (hc : Continuous v) (hv : ∀ θ, ‖v θ‖ < (b - a) / 2) :
    ∃ F : Loop × RoundDisk ≃ₜ Loop × RoundDisk,
      (∀ x, ‖x.2.val‖ ≤ a → (F x).1 = x.1 ∧ (F x).2.val = x.2.val + v x.1) ∧
      ∀ x, b ≤ ‖x.2.val‖ → F x = x := by
  obtain ⟨F, _, _, h⟩ := transport_with_core a b ha hab hb v hc hv
  exact ⟨F, h⟩

end UMTC.Smoothing
