module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Basic.Real.Basic

/-!
# Polygonal routing in three dimensions

The endpoints of the prescribed bands are joined by two straight segments.
An auxiliary point off the finitely many forbidden planes suffices.
-/

@[expose] public section

noncomputable section

namespace UMTC.Geometry

abbrev Point := Fin 3 → ℝ
abbrev Edge := Point × Point

def plane (a b c : Point) : AffineSubspace ℝ Point :=
  affineSpan ℝ ({a,b,c} : Set Point)

def arc (e : Edge) (w : Point) : Set Point :=
  segment ℝ e.1 w ∪ segment ℝ e.2 w

end UMTC.Geometry
