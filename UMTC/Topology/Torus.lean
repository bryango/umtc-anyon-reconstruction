module

public import UMTC.Topology.TorusCoordinates
public import UMTC.Topology.TorusNull
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Abel

/-!
# The homotopy class of a longitude-preserving torus homeomorphism

The inverse image of a meridian has zero longitudinal winding.
Its meridional winding times that of the original map is one.
The remaining integer records the change of longitude.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding

private theorem meridian_unit (h : Torus ≃ₜ Torus)
    (hp : TorusHomotopy (fun x => (h x).1) Prod.fst)
    (m n : ℤ) (r : Torus → ℝ) (hr : Continuous r)
    (he : ∀ x, (h x).2 = m • x.1 + n • x.2 + (r x : Loop)) : n * n = 1 := by
  obtain ⟨p,hp',hp₁⟩ := torus_difference hp
  obtain ⟨_,n',s,hs,hs₂⟩ := torus_coordinate (fun x => (h.symm x).2) h.symm.continuous.snd
  let y (t : Loop) := h.symm (0,t)
  have hy : Continuous y := h.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have inv (t) : h (y t) = (0,t) := h.apply_symm_apply _
  have y₁ (t) : ((-p (y t) : ℝ) : Loop) = (y t).1 := by
    have h₁ := hp₁ (y t)
    rw [inv] at h₁
    rw [AddCircle.coe_neg]
    exact (eq_neg_of_add_eq_zero_left h₁.symm).symm
  have y₂ (t) : (y t).2 = n' • t + (s (0,t) : Loop) := by
    simpa only [smul_zero, zero_add] using hs₂ (0,t)
  let g (t : Loop) := m • (-p (y t)) + n • s (0,t) + r (y t)
  have hg : Continuous g :=
    (((continuous_zsmul m).comp (hp'.comp hy).neg).add
      ((continuous_zsmul n).comp (hs.comp (continuous_const.prodMk continuous_id)))).add
        (hr.comp hy)
  have hz : 1 - n * n' = 0 := by
    apply multiple_lift_zero _ g hg
    intro t
    have ht := he (y t)
    rw [inv, y₂, smul_add] at ht
    dsimp only [g]
    rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_zsmul,
      y₁, sub_smul, one_smul, mul_smul, eq_sub_iff_add_eq]
    exact Eq.trans (by abel) ht.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.mp hz).symm with h | h <;> simp [h]

/-- A homeomorphism whose longitude projection is homotopic to the original
projection is homotopic to an integral shear with either meridian sign. -/
theorem shear_homotopy (h : Torus ≃ₜ Torus)
    (hp : TorusHomotopy (fun x => (h x).1) Prod.fst) :
    ∃ (m ε : ℤ) (hε : ε * ε = 1), TorusHomotopy h (shear m ε hε) := by
  obtain ⟨m,n,r,hr,he⟩ := torus_coordinate (fun x => (h x).2) h.continuous.snd
  have hn := meridian_unit h hp m n r hr he
  have hc : Continuous (fun x : Torus => m • x.1 + n • x.2) :=
    ((continuous_zsmul m).comp continuous_fst).add ((continuous_zsmul n).comp continuous_snd)
  obtain ⟨K,hK,hK₀,hK₁⟩ := torus_contract (f := fun x => (h x).2) hc r hr he
  obtain ⟨H,hH,hH₀,hH₁⟩ := hp
  exact ⟨m,n,hn,fun x => (H x,K x),hH.prodMk hK,
    fun x => Prod.ext (hH₀ x) (hK₀ x), fun x => Prod.ext (hH₁ x) (hK₁ x)⟩

end UMTC.Topology
