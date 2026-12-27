module

public import UMTC.Topology.Statement
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Unframed links, regular neighborhoods and the torus

The Alexander input concerns only the oriented core circles.
The regular neighborhood input compares open neighborhoods as subsets
of three-space. A third input concerns homeomorphisms of a single torus.
-/

@[expose] public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Geometry

/-- A compactly supported ambient change of coordinates. -/
def CompactMotion (f : Point ≃ₜ Point) : Prop :=
  ∃ B : Set Point, IsCompact B ∧ ∀ x ∉ B, f x = x

/-- The Alexander theorem for oriented smooth links, with the
parametrizations of the oriented circles aligned by the ambient motion. -/
def Alexander : Prop :=
  ∀ (L : OrientedLink) (T : L.Tubes), SmoothPositive T →
    ∃ (n : ℕ) (w : List (Crossing n)) (e : Crossing.Cycle w ≃ L.Component)
      (f : Point ≃ₜ Point), CompactMotion f ∧
      ∀ c t, f ((FramedBraid.mk n w 0).link.circle c t) = L.circle (e c) t

/-- Uniqueness of regular neighborhoods of a fixed locally flat link,
relative to the core. Only the open subsets of three-space are compared. -/
def TubularUniqueness : Prop :=
  ∀ (L : OrientedLink) (T S : L.Tubes), ∃ g : Point ≃ₜ Point,
    CompactMotion g ∧ (∀ c t, g (L.circle c t) = L.circle c t) ∧
    ∀ c, g '' T.inside c = S.inside c

abbrev Torus := Loop × Loop

/-- A free homotopy with source the boundary torus. -/
def TorusHomotopy {Y : Type} [TopologicalSpace Y] (f g : Torus → Y) : Prop :=
  ∃ H : Time × Torus → Y, Continuous H ∧
    (∀ x, H (0,x) = f x) ∧ ∀ x, H (1,x) = g x

/-- An isotopy through homeomorphisms of the torus. -/
def Isotopic (f g : Torus ≃ₜ Torus) : Prop :=
  ∃ F : Time → Torus ≃ₜ Torus, Continuous (fun p : Time × Torus => F p.1 p.2) ∧
    F 0 = f ∧ F 1 = g

/-- The homotopy-to-isotopy theorem on a torus. -/
def TorusIsotopy : Prop :=
  ∀ f g : Torus ≃ₜ Torus, TorusHomotopy f g → Isotopic f g

/-- A change of meridional coordinate preserving the longitude projection.
The sign allows either choice of normal disk orientation. -/
def shear (m ε : ℤ) (hε : ε * ε = 1) : Torus ≃ₜ Torus where
  toFun x := (x.1, m • x.1 + ε • x.2)
  invFun x := (x.1, ε • (x.2 - m • x.1))
  left_inv x := by simp [← mul_smul, hε]
  right_inv x := by simp [← mul_smul, hε]
  continuous_toFun := continuous_fst.prodMk
    (((continuous_zsmul m).comp continuous_fst).add ((continuous_zsmul ε).comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_zsmul ε).comp (continuous_snd.sub ((continuous_zsmul m).comp continuous_fst)))

theorem shear_apply (m ε : ℤ) (hε : ε * ε = 1) (x : Torus) :
    shear m ε hε x = (x.1, m • x.1 + ε • x.2) := rfl

end UMTC.Topology
