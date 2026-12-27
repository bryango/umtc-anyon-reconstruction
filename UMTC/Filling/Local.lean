module

public import UMTC.Filling.Exterior
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Three-dimensional charts for Dehn filling

We transport charts along open embeddings in either direction.
The exterior inherits charts from the three-sphere away from its boundary.
The interior of each attached solid torus and the collars of the gluing
tori have explicit models in three-space.
-/

@[expose] public section

noncomputable section

namespace UMTC.Filling

open UMTC.Embedding

abbrev Model3 := EuclideanSpace ℝ (Fin 3)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A chart about a single point, with no boundary in the model space. -/
def Local3 (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X Model3, x ∈ e.source

theorem Local3.map {x : X} (h : Local3 x) {f : X → Y} (hf : Topology.IsOpenEmbedding f) :
    Local3 (f x) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.liftOpenEmbedding hf, Set.mem_image_of_mem f he⟩

theorem Local3.of_map {x : X} {f : X → Y} (hf : Topology.IsOpenEmbedding f)
    (h : Local3 (f x)) : Local3 x := by
  let : Nonempty X := ⟨x⟩
  obtain ⟨e, he⟩ := h
  exact ⟨(hf.toOpenPartialHomeomorph f).trans e, Set.mem_univ _, he⟩

/-- The full topological atlas, with a chosen chart at each point. -/
@[instance_reducible] def atlasOfLocal (h : ∀ x : X, Local3 x) : ChartedSpace Model3 X where
  atlas := Set.univ
  chartAt x := (h x).choose
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas _ := Set.mem_univ _

theorem sphere_local (x : Sphere3) : Local3 x := by
  refine Local3.of_map sphereHomeomorph.isOpenEmbedding ?_
  exact ⟨chartAt Model3 (sphereHomeomorph x), mem_chart_source _ _⟩

theorem point_local (x : Geometry.Point) : Local3 x := by
  let e : Geometry.Point ≃ₜ Model3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph
  exact ⟨e.toOpenPartialHomeomorph, Set.mem_univ _⟩

theorem solid_local (x : Loop × ℂ) : Local3 x := by
  let e := (Homeomorph.refl Loop).prodCongr Complex.equivRealProdCLM.toHomeomorph
  exact Local3.of_map (torus_isOpenEmbedding.comp e.isOpenEmbedding) (point_local _)

/-- A collar of a circle is an open annulus in the transverse plane. -/
private def annulus : Loop × ℝ ≃ₜ ({0}ᶜ : Set ℂ) :=
  (loopHomeomorphCircle.prodCongr Real.expOrderIso.toHomeomorph).trans
    (homeomorphUnitSphereProd ℂ).symm

theorem collar_local (x : (Loop × Loop) × ℝ) : Local3 x := by
  have hz : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have h := hz.isOpenEmbedding_subtypeVal.comp annulus.isOpenEmbedding
  have he := ((Homeomorph.refl Loop).isOpenEmbedding.prodMap h).comp
    (Homeomorph.prodAssoc Loop Loop ℝ).isOpenEmbedding
  exact Local3.of_map he (solid_local _)

end UMTC.Filling
