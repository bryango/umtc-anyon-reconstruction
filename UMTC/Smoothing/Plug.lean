module

public import UMTC.Filling.Atlas
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic.Linarith

/-!
# Coordinates on the incoming solid torus

The transverse complex coordinate uses the positive frame of a braid page.
On the collar the modulus is one minus half the signed depth.
This is the radial parameter of the incoming collar at positive depths.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Embedding UMTC.Filling UMTC.Geometry UMTC.Embedding.OrientedLink.Tubes
open Set Topology

def tubePoint (a : Loop) (z : ℂ) : Model3 :=
  cartesian (torus a (page (z.re, z.im)))

theorem tubePoint_open :
    IsOpenEmbedding (fun x : Loop × ℂ => tubePoint x.1 x.2) := by
  let e : Plane ≃ₜ Plane :=
    { toFun := page
      invFun := page
      left_inv := page_involutive
      right_inv := page_involutive
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
  have h := (Complex.equivRealProdCLM.toHomeomorph.trans e).isOpenEmbedding
  exact cartesian.isOpenEmbedding.comp
    (torus_isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap h))

def signedPoint (x : (Loop × Loop) × ℝ) : Model3 :=
  tubePoint x.1.1 ((1 - x.2 / 2) • (loopHomeomorphCircle x.1.2 : ℂ))

private def radial : ℝ ≃ₜ ℝ where
  toFun t := 1 - t / 2
  invFun r := 2 * (1 - r)
  left_inv t := by linarith
  right_inv r := by linarith
  continuous_toFun := continuous_const.sub (continuous_id.div_const _)
  continuous_invFun := continuous_const.mul (continuous_const.sub continuous_id)

private def annularRadius (t : Ioo (-1 : ℝ) 1) : Ioi (0 : ℝ) :=
  ⟨radial t.val, by
    change 0 < 1 - t.val / 2
    linarith [t.property.2]⟩

private theorem annularRadius_open : IsOpenEmbedding annularRadius :=
  IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
    (radial.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)

theorem signedPoint_open :
    IsOpenEmbedding (fun x : (Loop × Loop) × ↥(Ioo (-1 : ℝ) 1) => signedPoint (x.1, x.2.val)) := by
  have hz : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hp := hz.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
      (loopHomeomorphCircle.isOpenEmbedding.prodMap annularRadius_open))
  exact tubePoint_open.comp ((IsOpenEmbedding.id.prodMap hp).comp
    (Homeomorph.prodAssoc Loop Loop _).isOpenEmbedding)

/-- The incoming solid torus with its boundary removed. -/
def plugDomain : Set (Loop × RoundDisk) := {x | ‖x.2.val‖ < 1}

instance plugDomain_nonempty : Nonempty plugDomain :=
  ⟨⟨(0, roundOrigin), by
    change ‖(0 : ℂ)‖ < 1
    rw [norm_zero]
    exact zero_lt_one⟩⟩

theorem plugDomain_open : IsOpen plugDomain :=
  isOpen_lt (continuous_subtypeVal.comp continuous_snd).norm continuous_const

theorem plugModel_open :
    IsOpenEmbedding (fun x : plugDomain => tubePoint x.val.1 x.val.2.val) := by
  let f : plugDomain → Loop × ℂ := fun x => (x.val.1, x.val.2.val)
  have hf : IsEmbedding f :=
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  have he : range f = univ ×ˢ Metric.ball (0 : ℂ) 1 := by
    ext ⟨a, z⟩
    constructor
    · rintro ⟨⟨p, hp⟩, he⟩
      rw [← he]
      refine ⟨mem_univ _, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hp
    · rintro ⟨_, hz⟩
      refine ⟨⟨(a, ⟨z, Metric.ball_subset_closedBall hz⟩), ?_⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz
  have ho : IsOpenEmbedding f := ⟨hf, by rw [he]; exact isOpen_univ.prod Metric.isOpen_ball⟩
  exact tubePoint_open.comp ho

variable {L : OrientedLink} (T : L.Tubes) (c : L.Component)

theorem plugDomain_embedding :
    IsOpenEmbedding (plugDomain.domRestrict (T.plug 0 c)) := by
  refine ⟨(T.plug_embedding 0 c).toIsEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [range_domRestrict]
  change IsOpen (((T.filling 0).inr ∘ Sigma.mk c) '' plugDomain)
  rw [image_comp]
  have he : IsOpenEmbedding (fun x : Loop × RoundDisk => (⟨c, x⟩ : L.Plugs)) :=
    IsOpenEmbedding.sigmaMk (σ := fun _ : L.Component => Loop × RoundDisk)
  refine (T.filling 0).isOpenMap_inr _ (he.isOpenMap _ plugDomain_open) ?_
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨⟨d, a⟩, h⟩
  obtain ⟨rfl, hy⟩ := Sigma.mk.inj h
  have hr : x ∈ range rim := ⟨a, eq_of_heq hy⟩
  exact (show ‖x.2.val‖ < 1 from hx).ne ((mem_range_rim x).mp hr)

/-- The chart on the interior of a single incoming torus. -/
def plugChart : OpenPartialHomeomorph (T.Filled 0) Model3 :=
  ((plugDomain_embedding T c).toOpenPartialHomeomorph _).symm.trans
    (plugModel_open.toOpenPartialHomeomorph _)

theorem plugChart_source :
    (plugChart T c).source = T.plug 0 c '' {p | ‖p.2.val‖ < 1} := by
  simp only [plugChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, range_domRestrict]
  rfl

theorem plugChart_apply (x : Loop × RoundDisk) (h : ‖x.2.val‖ < 1) :
    plugChart T c (T.plug 0 c x) = tubePoint x.1 x.2.val := by
  let p : plugDomain := ⟨x, h⟩
  have he := (plugDomain_embedding T c).toOpenPartialHomeomorph_left_inv _ (x := p)
  exact congrArg (fun q : plugDomain => tubePoint q.val.1 q.val.2.val) he

end UMTC.Smoothing
