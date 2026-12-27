module

public import UMTC.Topology.TorusLift
public import UMTC.Topology.TorusDescent
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Tactic.Ring

/-!
# Circle coordinates on the torus

A circle coordinate splits into its winding numbers and a continuous
real-valued remainder. The latter can be contracted to zero. More
generally, a homotopy of coordinates lifts their difference to the reals.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding

/-- Remove the lattice increments of a lift before passing back to the torus. -/
theorem torus_coordinate (f : Torus → Loop) (hf : Continuous f) :
    ∃ (m n : ℤ) (r : Torus → ℝ), Continuous r ∧
      ∀ x : Torus, f x = m • x.1 + n • x.2 + (r x : Loop) := by
  obtain ⟨F,m,n,hF,he,hx,hy⟩ := torus_lift f hf
  let G (z : ℝ × ℝ) := F z - (m • z.1 + n • z.2)
  have hG : Continuous G := hF.sub (((continuous_zsmul m).comp continuous_fst).add
    ((continuous_zsmul n).comp continuous_snd))
  have gx (z) : G (z + (1,0)) = G z := by
    simp only [G, hx, Prod.fst_add, Prod.snd_add, zsmul_eq_mul]
    ring
  have gy (z) : G (z + (0,1)) = G z := by
    simp only [G, hy, Prod.fst_add, Prod.snd_add, zsmul_eq_mul]
    ring
  obtain ⟨r,hr,hr'⟩ := torus_descent G hG gx gy
  refine ⟨m,n,r,hr,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨s,rfl⟩ := wrap_surjective x
  obtain ⟨t,rfl⟩ := wrap_surjective y
  have hu := congrArg (fun u : ℝ => (u : Loop)) (hr' (s.val,t.val))
  simp only [G, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_zsmul, he] at hu
  exact (add_sub_cancel _ _).symm.trans (congrArg (_ + ·) hu.symm)

/-- A homotopy of circle coordinates produces a real lift of their difference. -/
theorem torus_difference {f g : Torus → Loop} (h : TorusHomotopy f g) :
    ∃ r : Torus → ℝ, Continuous r ∧ ∀ x, f x = g x + (r x : Loop) := by
  obtain ⟨H,hH,h₀,h₁⟩ := h
  let D : C(Time × Torus, Loop) := ⟨fun p => H (0,p.2) - H p,
    (hH.comp (continuous_const.prodMk continuous_snd)).sub hH⟩
  let Z := ContinuousMap.const Torus (0 : ℝ)
  have hZ (x) : D (0,x) = (Z x : Loop) := sub_self _
  have hc := AddCircle.isCoveringMap_coe (1 : ℝ)
  let G := hc.liftHomotopy D Z hZ
  refine ⟨fun x => G (1,x), G.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro x
  have hr : (G (1,x) : Loop) = H (0,x) - H (1,x) :=
    congrFun (hc.liftHomotopy_lifts D Z hZ) (1,x)
  rw [hr, h₀, h₁, add_sub_cancel]

/-- Contract the real remainder of a circle coordinate. -/
theorem torus_contract {f g : Torus → Loop} (hg : Continuous g) (r : Torus → ℝ)
    (hr : Continuous r) (h : ∀ x, f x = g x + (r x : Loop)) : TorusHomotopy f g := by
  refine ⟨fun p => g p.2 + (((1 - p.1.val) * r p.2 : ℝ) : Loop), ?_, ?_, ?_⟩
  · exact (hg.comp continuous_snd).add ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        (hr.comp continuous_snd)))
  · intro x
    simp [h x]
  · intro x
    simp

end UMTC.Topology
