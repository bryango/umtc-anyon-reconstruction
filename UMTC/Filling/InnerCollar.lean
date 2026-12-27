module

public import UMTC.Filling.Dehn
import Mathlib.Tactic.Linarith

/-!
# A collar inside the incoming solid tori

At time zero the collar agrees with the attaching torus. At time one
it reaches the concentric torus of radius one half. The radial coordinate
is independent of the longitude and the component.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.OrientedLink

open Filling

def innerRadius (t : Time) : ℝ := 1 - t.val / 2

theorem innerRadius_bounds (t : Time) : 1 / 2 ≤ innerRadius t ∧ innerRadius t ≤ 1 := by
  unfold innerRadius
  constructor <;> linarith [t.property.1, t.property.2]

theorem innerRadius_pos (t : Time) : 0 < innerRadius t :=
  lt_of_lt_of_le (by norm_num) (innerRadius_bounds t).1

def innerDisk (p : Loop × Time) : RoundDisk :=
  ⟨innerRadius p.2 • (↑(loopHomeomorphCircle p.1) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (innerRadius_pos p.2).le]
    exact (innerRadius_bounds p.2).2⟩

theorem innerDisk_norm (p : Loop × Time) : ‖(innerDisk p).val‖ = innerRadius p.2 := by
  simp only [innerDisk, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (innerRadius_pos p.2).le]

theorem innerDisk_continuous : Continuous innerDisk := by
  have hr : Continuous innerRadius := continuous_const.sub (continuous_subtypeVal.div_const 2)
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  exact ((hr.comp continuous_snd).smul
    (hc.comp (loopHomeomorphCircle.continuous.comp continuous_fst))).subtype_mk _

theorem innerDisk_injective : Function.Injective innerDisk := by
  rintro ⟨φ, t⟩ ⟨ψ, u⟩ h
  have ht := congrArg (fun z : RoundDisk => ‖z.val‖) h
  simp only [innerDisk_norm, innerRadius] at ht
  obtain rfl : t = u := Subtype.ext (by linarith)
  exact Prod.ext (loopHomeomorphCircle.injective (Circle.ext
    ((smul_right_inj (innerRadius_pos t).ne').mp (congrArg Subtype.val h)))) rfl

theorem innerDisk_range :
    Set.range innerDisk = {z : RoundDisk | 1 / 2 ≤ ‖z.val‖} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, innerDisk_norm]
    exact (innerRadius_bounds x.2).1
  · intro hz
    change 1 / 2 ≤ ‖z.val‖ at hz
    have hn : 0 < ‖z.val‖ := by linarith
    have hu : ‖z.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    let t : Time := ⟨2 * (1 - ‖z.val‖), by constructor <;> linarith⟩
    have ht : innerRadius t = ‖z.val‖ := by
      simp only [innerRadius, t]
      linarith
    let a : Circle := ⟨‖z.val‖⁻¹ • z.val, by
      change ‖z.val‖⁻¹ • z.val ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']⟩
    refine ⟨(loopHomeomorphCircle.symm a, t), Subtype.ext ?_⟩
    simp only [innerDisk, Homeomorph.apply_symm_apply, ht]
    exact smul_inv_smul₀ hn.ne' z.val

variable (L : OrientedLink)

/-- The inward collar on every incoming torus. -/
def innerCollar (p : L.Tori × Time) : L.Plugs :=
  ⟨p.1.1, p.1.2.1, innerDisk (p.1.2.2, p.2)⟩

theorem innerCollar_zero (a : L.Tori) : L.innerCollar (a, 0) = L.rimMap a := by
  apply congrArg (Sigma.mk a.1)
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [innerDisk, innerRadius, rim]

theorem innerCollar_continuous : Continuous L.innerCollar := by
  let f : (Σ _ : L.Component, (Loop × Loop) × Time) → L.Plugs :=
    fun p => L.innerCollar (⟨p.1, p.2.1⟩, p.2.2)
  have hf : Continuous f := by
    refine continuous_sigma_iff.mpr fun c => ?_
    exact continuous_sigmaMk.comp (continuous_fst.fst.prodMk
      (innerDisk_continuous.comp (continuous_fst.snd.prodMk continuous_snd)))
  exact hf.comp Homeomorph.sigmaProdDistrib.continuous

theorem innerCollar_embedding : Topology.IsClosedEmbedding L.innerCollar := by
  apply L.innerCollar_continuous.isClosedEmbedding
  rintro ⟨⟨c, θ, φ⟩, t⟩ ⟨⟨d, θ', φ'⟩, u⟩ h
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj h
  have he : (θ, innerDisk (φ, t)) = (θ', innerDisk (φ', u)) := eq_of_heq hp
  obtain ⟨rfl, hd⟩ := Prod.mk.inj he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (innerDisk_injective hd)
  rfl

theorem innerCollar_range :
    Set.range L.innerCollar = {p : L.Plugs | 1 / 2 ≤ ‖p.2.2.val‖} := by
  ext p
  constructor
  · rintro ⟨⟨⟨c, θ, φ⟩, t⟩, rfl⟩
    change 1 / 2 ≤ ‖(innerDisk (φ, t)).val‖
    rw [innerDisk_norm]
    exact (innerRadius_bounds t).1
  · obtain ⟨c, θ, z⟩ := p
    intro h
    obtain ⟨⟨φ, t⟩, rfl⟩ := (show z ∈ Set.range innerDisk by rw [innerDisk_range]; exact h)
    exact ⟨(⟨c, θ, φ⟩, t), rfl⟩

theorem innerCollar_thick (a : L.Tori) :
    L.rimMap a ∈ interior (Set.range L.innerCollar) := by
  have hc : Continuous (fun p : L.Plugs => ‖p.2.2.val‖) := by
    exact continuous_sigma_iff.mpr fun _ => (continuous_subtypeVal.comp continuous_snd).norm
  have ho : IsOpen {p : L.Plugs | 1 / 2 < ‖p.2.2.val‖} := isOpen_lt continuous_const hc
  rw [L.innerCollar_range]
  refine interior_maximal ?_ ho ?_
  · intro p hp
    exact (show 1 / 2 < ‖p.2.2.val‖ from hp).le
  change 1 / 2 < ‖(rim a.2).2.val‖
  rw [(mem_range_rim _).mp (Set.mem_range_self _)]
  norm_num

end UMTC.Embedding.OrientedLink
