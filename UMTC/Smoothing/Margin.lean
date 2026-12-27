module

public import UMTC.Filling.Atlas
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Tactic.Linarith

/-!
# Space for a change of braid center

The whole cutting torus lies in the interior of the original tube. Compactness
gives an annular margin in which a correction can taper to zero.
The change of center is expressed in the rotating normal frame of the braid.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

namespace OrientedLink.Tubes

/-- A slightly larger solid torus still fits inside the original tube. -/
theorem radius_margin {L : OrientedLink} (T : L.Tubes) (c : L.Component) :
    ∃ b : ℝ, T.radius c < b ∧ b < 1 ∧ ∀ x : Loop × RoundDisk, ‖x.2.val‖ ≤ b →
      T.coord c x ∈ interior (Set.range (T.coord c)) := by
  let bad := (T.coord c ⁻¹' interior (Set.range (T.coord c)))ᶜ
  have hb : IsClosed bad := (isOpen_interior.preimage (T.embedding c).continuous).isClosed_compl
  by_cases h : bad.Nonempty
  · have hc : Continuous (fun p : Loop × RoundDisk => ‖p.2.val‖) :=
      (continuous_subtypeVal.comp continuous_snd).norm
    obtain ⟨p,hp,hmin⟩ := hb.isCompact.exists_isMinOn h hc.continuousOn
    have hlt : T.radius c < ‖p.2.val‖ := lt_of_not_ge fun hle =>
      hp (T.coord_mem_interior c p hle)
    obtain ⟨b,hr,hu⟩ := exists_between (lt_min (T.radius_lt_one c) hlt)
    refine ⟨b,hr,lt_of_lt_of_le hu (min_le_left _ _),fun x hx => ?_⟩
    by_contra hx'
    exact (lt_of_lt_of_le hu (min_le_right _ _)).not_ge ((hmin (show x ∈ bad from hx')).trans hx)
  · obtain ⟨b,hr,hu⟩ := exists_between (T.radius_lt_one c)
    exact ⟨b,hr,hu,fun x _ => by_contra (fun hn => h ⟨x,hn⟩)⟩

end OrientedLink.Tubes

/-- A displacement in page coordinates, converted to the normal disk
by undoing the scale and the rotation of its positive frame. -/
def diskShift (r : ℝ) (k : ℤ) (θ : Loop) (p : Plane) : ℂ :=
  (r⁻¹ • (⟨p.1, -p.2⟩ : ℂ)) / (loopHomeomorphCircle θ ^ k : Circle)

theorem diskShift_continuous (r : ℝ) (k : ℤ) {p : Loop → Plane} (hp : Continuous p) :
    Continuous (fun θ => diskShift r k θ (p θ)) := by
  have hnum : Continuous (fun θ => (⟨(p θ).1, -(p θ).2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hp.fst.prodMk hp.snd.neg)
  have hcoe : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  have hpow : Continuous (fun θ : Loop => loopHomeomorphCircle θ ^ k) :=
    (continuous_zpow k).comp loopHomeomorphCircle.continuous
  have hden : Continuous (fun θ => (↑(loopHomeomorphCircle θ ^ k) : ℂ)) :=
    hcoe.comp hpow
  exact (hnum.const_smul r⁻¹).div hden (fun _ => Circle.coe_ne_zero _)

theorem diskShift_small {r d : ℝ} (hr : 0 < r) (k : ℤ) (θ : Loop) (p : Plane)
    (hp : ‖p‖ < r * d / 2) : ‖diskShift r k θ p‖ < d := by
  rw [diskShift, norm_div, Circle.norm_coe, div_one, norm_smul, norm_inv,
    Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have he := norm_prod_le_iff.mp (le_refl ‖p‖)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  change |p.1| + |-p.2| < _
  rw [abs_neg]
  linarith [he.1, he.2]

theorem diskShift_apply {r : ℝ} (hr : 0 < r) (k : ℤ) (θ : Loop) (p q : Plane)
    (z w : RoundDisk) (hw : w.val = z.val + diskShift r k θ (q - p)) :
    p + r • page (rotateDisk k θ w).val = q + r • page (rotateDisk k θ z).val := by
  have h : (↑(loopHomeomorphCircle θ ^ k) : ℂ) * w.val =
      (↑(loopHomeomorphCircle θ ^ k) : ℂ) * z.val + r⁻¹ • (⟨q.1 - p.1, -(q.2 - p.2)⟩ : ℂ) := by
    rw [hw, diskShift, mul_add, mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
    rfl
  apply Prod.ext
  · simp only [page, rotateDisk, h, Prod.fst_add, Prod.smul_fst, Complex.add_re,
      Complex.smul_re, smul_eq_mul, mul_add, mul_inv_cancel_left₀ hr.ne']
    abel
  · simp only [page, rotateDisk, h, Prod.snd_add, Prod.smul_snd, Complex.add_im,
      Complex.smul_im, smul_eq_mul, mul_neg, mul_add, mul_inv_cancel_left₀ hr.ne']
    abel

end UMTC.Embedding
