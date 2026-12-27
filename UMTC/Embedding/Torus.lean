module

public import UMTC.Embedding.Circle
public import UMTC.Geometry.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic.FinCases

/-!
# A solid torus for closing braids

The angle follows the oriented circle. The two transverse coordinates
are the logarithm of the radius and the height. These coordinates give
an open embedding in three-space whose image misses the vertical axis.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

open Geometry

def torus (θ : Loop) (p : Plane) : Point :=
  let z := Real.exp p.1 • (loopHomeomorphCircle θ : ℂ)
  ![z.re, z.im, p.2]

private def cartesian : ℂ × ℝ ≃ₜ Point where
  toFun x := ![x.1.re, x.1.im, x.2]
  invFun p := (⟨p 0, p 1⟩, p 2)
  left_inv _ := rfl
  right_inv p := by
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    have h : Continuous (fun x : Point => (x 0, x 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    exact (Complex.equivRealProdCLM.symm.continuous.comp h).prodMk (continuous_apply 2)

private def polar : Loop × ℝ ≃ₜ ({0}ᶜ : Set ℂ) :=
  (loopHomeomorphCircle.prodCongr Real.expOrderIso.toHomeomorph).trans
    (homeomorphUnitSphereProd ℂ).symm

theorem torus_isOpenEmbedding :
    Topology.IsOpenEmbedding (fun x : Loop × Plane => torus x.1 x.2) := by
  have hz : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hp := hz.isOpenEmbedding_subtypeVal.comp polar.isOpenEmbedding
  exact cartesian.isOpenEmbedding.comp
    ((hp.prodMap (Homeomorph.refl ℝ).isOpenEmbedding).comp
      (Homeomorph.prodAssoc Loop ℝ ℝ).symm.isOpenEmbedding)

theorem torus_continuous : Continuous (fun x : Loop × Plane => torus x.1 x.2) :=
  torus_isOpenEmbedding.continuous

theorem torus_injective : Function.Injective (fun x : Loop × Plane => torus x.1 x.2) :=
  torus_isOpenEmbedding.injective

/-- The braid axis is the omitted vertical line. -/
theorem torus_range : Set.range (fun x : Loop × Plane => torus x.1 x.2) =
    {x : Point | (⟨x 0, x 1⟩ : ℂ) ≠ 0} := by
  ext x
  constructor
  · rintro ⟨⟨θ, r, z⟩, rfl⟩
    exact (polar (θ, r)).property
  · intro hx
    obtain ⟨⟨θ, r⟩, hr⟩ := polar.surjective ⟨⟨x 0, x 1⟩, hx⟩
    refine ⟨(θ, r, x 2), ?_⟩
    change cartesian ((polar (θ, r)).val, x 2) = x
    rw [hr]
    exact cartesian.apply_symm_apply x

end UMTC.Embedding
