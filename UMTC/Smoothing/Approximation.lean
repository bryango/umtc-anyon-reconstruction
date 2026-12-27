module

public import UMTC.Filling.Atlas
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth approximation of closed braid centers

Each component follows the braid axis once per strand of its permutation
cycle. The transverse center is a continuous function on the entire
parameter circle. Smoothing on the circle makes all derivatives of the
periodic lift agree at every joint.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Braid

open UMTC.Filling
open scoped Manifold ContDiff

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ) (c : Cycles.Component σ)

def centerPieces : C(Fin ((cycleIndex σ).length c) × Time, Plane) :=
  ⟨fun p => B.strand ((cycleIndex σ).edge ⟨c,p.1⟩) p.2,
    continuous_prod_of_discrete_left.mpr fun i => B.continuous ((cycleIndex σ).edge ⟨c,i⟩)⟩

theorem centerPieces_factor :
    Function.FactorsThrough (B.centerPieces c) ((cycleIndex σ).param c) := by
  intro p q h
  have he : (wrap p.2, B.centerPieces c p) = (wrap q.2, B.centerPieces c q) :=
    torus_injective (B.diagram.pieces_factor (cycleIndex σ) c h)
  exact (Prod.mk.inj he).2

/-- Transverse position along a full turn of the oriented component. -/
def center : Loop → Plane :=
  ((cycleIndex σ).param_quotient c).lift (B.centerPieces c) (B.centerPieces_factor c)

theorem center_continuous : Continuous (B.center c) :=
  (((cycleIndex σ).param_quotient c).lift (B.centerPieces c) (B.centerPieces_factor c)).continuous

theorem center_edge (i : Fin ((cycleIndex σ).length c)) (t : Time) :
    B.center c (wrap (slot i t)) = B.strand ((cycleIndex σ).edge ⟨c,i⟩) t :=
  DFunLike.congr_fun (((cycleIndex σ).param_quotient c).lift_comp
    (B.centerPieces c) (B.centerPieces_factor c)) (i,t)

/-- The angular phase in the solid torus forgets which edge is being traversed. -/
theorem nsmul_wrap_slot {n : ℕ} (i : Fin n) (t : Time) :
    n • wrap (slot i t) = wrap t := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hi : ((i.val : ℝ) : Loop) = 0 := by
    calc
      _ = ((i.val • (1 : ℝ) : ℝ) : Loop) := by rw [nsmul_eq_mul, mul_one]
      _ = 0 := by rw [AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
  change n • ((((i.val : ℝ) + t.val) / n : ℝ) : Loop) = (t.val : Loop)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn, AddCircle.coe_add, hi, zero_add]

theorem solid_center (θ : Loop) (z : Geometry.Disk) :
    B.solid c (θ,z) = torus (((cycleIndex σ).length c) • θ)
      (B.center c θ + B.radius • z.val) := by
  obtain ⟨i,t,rfl⟩ := (cycleIndex σ).param_surjective c θ
  rw [B.solid_edge, B.center_edge, nsmul_wrap_slot]

/-- Smooth the transverse position within any prescribed uniform tolerance. -/
theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Loop → Plane, Continuous g ∧
      ContDiff ℝ ∞ (fun x : ℝ => g (x : Loop)) ∧ ∀ θ, dist (g θ) (B.center c θ) < ε := by
  have h := (B.center_continuous c).comp loopHomeomorphCircle.symm.continuous
  obtain ⟨g, hg, _⟩ := h.exists_contMDiff_approx (𝓡 1) ⊤
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨g ∘ loopHomeomorphCircle, g.contMDiff.continuous.comp loopHomeomorphCircle.continuous,
    ?_, ?_⟩
  · have hp : ContDiff ℝ ∞ (fun x : ℝ => 2 * Real.pi * x) :=
      contDiff_const.mul contDiff_id
    simp only [Function.comp_apply, loopHomeomorphCircle, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one]
    exact (g.contMDiff.comp (contMDiff_circleExp.comp hp.contMDiff)).contDiff
  · intro θ
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using hg (loopHomeomorphCircle θ)

end UMTC.Embedding.Braid
